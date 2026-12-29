import IntermediateMachine.A3.Term.Watchers
/-! The loop of a row: one tick, then the reading of the input. -/
namespace A3.Term
open A3 (Tm State HaltsWithin read)

/-- At least one step. -/
def Fut1 (A : St) (P : St → Prop) : Prop := ∃ n, P (run (n + 1) A)
theorem Fut1.of {A C P} (h : Fut A (· = C)) (k : Fut (step C) P) : Fut1 A P := by
  obtain ⟨m, rfl⟩ := h; obtain ⟨n, k⟩ := k
  exact ⟨m + n, by rw [show m + n + 1 = m + (n + 1) by omega, run_add]; exact k⟩
theorem Fut.halts {A B} (h : Fut A (· = B)) (k : Halts B) : Halts A := by
  obtain ⟨m, rfl⟩ := h; obtain ⟨n, k⟩ := k; exact ⟨m + n, by rwa [run_add]⟩
/-- If `A` halts in `n` steps and passes through `B`, then `B` halts too. -/
theorem final_sub {A : St} {n m : ℕ} (h : Final (run n A)) : Final (run (n - m) (run m A)) := by
  rw [← run_add]
  by_cases hm : m ≤ n
  · rwa [show m + (n - m) = n by omega]
  · rw [show m + (n - m) = n + (m - n) by omega, run_add, run_final h]; exact h
theorem Fut.halts_iff {A B} (h : Fut A (· = B)) : Halts A ↔ Halts B :=
  ⟨fun ⟨n, k⟩ => by obtain ⟨m, rfl⟩ := h; exact ⟨n - m, final_sub k⟩, h.halts⟩
theorem no_halt {P : St → Prop} (h1 : ∀ A, P A → ¬ Final A) (h2 : ∀ A, P A → Fut1 A P) : ∀ A, P A → ¬ Halts A := by
  rintro A hA ⟨n, hn⟩
  induction n using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    cases n with
    | zero => exact h1 A hA hn
    | succ n =>
      obtain ⟨m, hm⟩ := h2 A hA
      exact ih (n + 1 - (m + 1)) (by omega) _ hm (final_sub hn)
theorem no_halt_YI (e c s) : ¬ Halts (fixC (.mk p8 e), c :: s) := by
  refine no_halt (P := (· = (fixC (.mk p8 e), c :: s))) ?_ ?_ _ rfl
  · rintro _ rfl ⟨b, e, h⟩; cases h
  · rintro _ rfl; exact ⟨6, rfl⟩

/-- A list of `m` arbitrary bits. -/
def ListRep : ℕ → Cl → Prop
  | 0, r => ∀ x y s, Fut (r, x :: y :: s) (· = (y, s))
  | m + 1, r => ∀ k s, Fut (r, k :: s) fun B => ∃ b r', ListRep m r' ∧ B = (k, b :: r' :: s)
theorem arg_listTerm (l : List Bool) (e) : arg (listTerm l) e = .mk (listTerm l) e := by cases l <;> rfl
theorem listRep_listTerm : ∀ (q : List Bool) (e), ListRep q.length (.mk (listTerm q) e)
  | [], e => fun x y s => by adv; exact fut_now rfl
  | b :: q, e => fun k s => by adv; rw [arg_listTerm]; exact fut_now ⟨_, _, listRep_listTerm q _, rfl⟩

abbrev fixL (e : List Cl) : Cl := fixC (.mk cTick e)
/-- State of the loop: current computation `st`, index `j`, `m` bits left, stream of changes `γ`, program `t0` of the row. -/
def Loop (t0 : Tm) (st : State) (j m : ℕ) (γ : ℕ → Prop) (A : St) : Prop :=
  ∃ l pre a f r w u X a0 a1 a2 a3 a4 a5 a6 a7 a8 e, Simulates st l pre ∧ NumStack j a ∧ ListRep m r ∧ BitStream γ w ∧ TmRep t0 X ∧
    A = (l, pre ++ [.mk cNext (w :: r :: f :: a :: fixL (u :: X :: a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: yC :: e)
      :: u :: X :: a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: yC :: e)])

theorem simulates_start {t0 X j a} (hX : TmRep t0 X) (ha : NumStack j a) (a0 a1 a2 e) :
    Simulates (t0, [.num j]) X [.mk p1 (a0 :: a1 :: a2 :: a :: e)] := by
  refine fun s => fut_now ⟨X, _, hX, ?_, rfl⟩
  intro k s
  adv; refine (ha _ _ _).andThen ?_
  rintro _ ⟨h, h1, rfl⟩
  exact fut_now ⟨_, _, h1, nil_code _, rfl⟩

theorem loop_halts {t0 st j m γ A} (h : Loop t0 st j m γ A) (h0 : HaltsWithin st 0) : Halts A := by
  obtain ⟨l, pre, a, f, r, w, u, X, a0, a1, a2, a3, a4, a5, a6, a7, a8, e, hc, ha, hr, hw, hX, rfl⟩ := h
  rcases simulates_cases l pre _ st le_rfl hc with ⟨_, h1⟩ | ⟨h', _⟩
  · obtain ⟨n, e', h2⟩ := h1 [.mk cNext (w :: r :: f :: a :: fixL (u :: X :: a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: yC :: e)
      :: u :: X :: a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: yC :: e)]
    exact ⟨n + 1, _, _, by rw [run_add, h2]; rfl⟩
  · exact absurd h0 h'

theorem loop_tick {t0 st j m γ A} (h : Loop t0 st j m γ A) (h0 : ¬ HaltsWithin st 0) :
    ∃ st', (∀ t, HaltsWithin st (t + 1) ↔ HaltsWithin st' t) ∧
      (¬ γ 0 → Fut1 A (Loop t0 st' j (m - 1) fun i => γ (i + 1))) ∧
      (γ 0 → 0 < m → Fut1 A (Loop t0 (t0, [.num (j + 1)]) (j + 1) (m - 1) fun i => γ (i + 1))) ∧
      (γ 0 → m = 0 → ¬ Halts A) := by
  obtain ⟨l, pre, a, f, r, w, u, X, a0, a1, a2, a3, a4, a5, a6, a7, a8, e, hc, ha, hr, hw, hX, rfl⟩ := h
  rcases simulates_cases l pre _ st le_rfl hc with ⟨h', _⟩ | ⟨_, st', h1, h2⟩
  · exact absurd h' h0
  refine ⟨st', h1, ?_⟩
  obtain ⟨n, k', v, hn, hv⟩ := h2 (.mk cNext (w :: r :: f :: a :: fixL (u :: X :: a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: yC :: e)
      :: u :: X :: a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: yC :: e)) []
  cases m with
  | zero =>
    refine ⟨fun hg => .of ⟨n, hn⟩ ?_, fun _ h => absurd h (lt_irrefl 0), fun hg _ => ?_⟩
    · adv; refine hw.out.use fun b w' hb hw' => ?_
      adv; refine use_eq (hr _ _ _) ?_
      adv; refine use_eq (hb.1 hg _ _ _) ?_
      adv
      exact fut_now ⟨v, [], a, _, _, w', u, X, a0, a1, a2, a3, a4, a5, a6, a7, a8, e, hv, ha,
        fun x y s => by adv; exact fut_now rfl, hw', hX, rfl⟩
    · have key : Fut (.mk cNext (w :: r :: f :: a :: fixL (u :: X :: a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: yC :: e)
          :: u :: X :: a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: yC :: e), k' :: v :: []) fun B =>
          ∃ e c s, B = (fixC (.mk p8 e), c :: s) := by
        adv; refine hw.out.use fun b w' hb hw' => ?_
        adv; refine use_eq (hr _ _ _) ?_
        adv; refine use_eq (hb.2 hg _ _ _) ?_
        adv until p75
        exact fut_now ⟨_, _, _, rfl⟩
      obtain ⟨i, e1, c1, s1, hi⟩ := key
      rw [Fut.halts_iff ⟨n, hn⟩, Fut.halts_iff ⟨i, hi⟩]
      exact no_halt_YI _ _ _
  | succ m =>
    refine ⟨fun hg => .of ⟨n, hn⟩ ?_, fun hg _ => .of ⟨n, hn⟩ ?_, fun _ h => absurd h (Nat.succ_ne_zero m)⟩
    · adv; refine hw.out.use fun b w' hb hw' => ?_
      adv; refine (hr _ _).andThen ?_
      rintro _ ⟨b', r', hr', rfl⟩
      adv; refine use_eq (hb.1 hg _ _ _) ?_
      adv
      exact fut_now ⟨v, [], a, _, r', w', u, X, a0, a1, a2, a3, a4, a5, a6, a7, a8, e, hv, ha, hr', hw', hX, rfl⟩
    · adv; refine hw.out.use fun b w' hb hw' => ?_
      adv; refine (hr _ _).andThen ?_
      rintro _ ⟨b', r', hr', rfl⟩
      adv; refine use_eq (hb.2 hg _ _ _) ?_
      adv
      exact fut_now ⟨X, [_], _, _, r', w', u, X, a0, a1, a2, a3, a4, a5, a6, a7, a8, e,
        simulates_start hX (numStack_succ ha _ _ _ _ _ _ _ _ _ _ _ _) _ _ _ _, numStack_succ ha _ _ _ _ _ _ _ _ _ _ _ _, hr', hw', hX, rfl⟩

/-! ### Reading the input -/
abbrev dC : Cl := .mk p70 envE
theorem bitStream_dC : BitStream (textStream []) dC := by
  rw [textStream_nil]
  refine ⟨fun β Z => β = (fun _ => False) ∧ (Z = dC ∨ Z = fixC (.mk p69 envE)), ⟨rfl, .inl rfl⟩, ?_⟩
  rintro _ Z ⟨rfl, rfl | rfl⟩ k s
  all_goals
    adv
    refine fut_now ⟨_, _, ⟨fun _ x y s => ?_, False.elim⟩, ⟨rfl, .inr rfl⟩, rfl⟩
    adv; exact fut_now rfl

abbrev envW : List Cl := [dC, eC, consC, yC]
/-- The changes seen by a row with `D n = N`. -/
def changes (N : ℕ) : ℕ → Prop := fun k => ∃ c : List Bool, c.length = N ∧ StopsAt (read (rowNumber c), []) k

theorem stream_changes {N g} (hg : GRep N g) (a0 a1 a2 a3 a5 a8 e) :
    BitStream (changes N) (.mk p31 (a0 :: a1 :: a2 :: a3 :: g :: a5 :: dC :: eC :: a8 :: yC :: e)) := by
  have h := hg _ 0 (.mk (.app (.var 4) p30) (a0 :: a1 :: a2 :: a3 :: g :: a5 :: dC :: eC :: a8 :: yC :: e))
    (vRep_zero a0 a1 a2 a3 g a5 dC a8 e) fun s => ⟨2, rfl⟩
  have := h [] dC _ dC (.mk p31 (a0 :: a1 :: a2 :: a3 :: g :: a5 :: dC :: eC :: a8 :: yC :: e)) bitStream_dC
    (textStream_nil ▸ bitStream_dC) (fun s => ⟨2, rfl⟩)
  unfold changes; simpa using this

theorem read_input (q : List Bool) : ∀ (bs l : List Bool) (g p e), GRep (2 ^ l.length) g → BitStream (textStream l) p →
    Fut (.mk cW envW, fixC (.mk cW envW) :: g :: p :: .mk (listTerm (bs.flatMap (fun b => [true, b]) ++ false :: q)) e :: [])
      (Loop (read (rowNumber (bs.reverse ++ l))) (read (rowNumber (bs.reverse ++ l)), [.num 0]) 0 q.length
        (changes (2 ^ (bs.reverse ++ l).length))) := by
  intro bs
  induction bs with
  | nil =>
    intro l g p e hg hp
    simp only [List.reverse_nil, List.nil_append, List.flatMap_nil]
    adv until cE
    refine (read_program hp).andThen ?_
    rintro _ ⟨X, p', rfl, hX⟩
    adv
    rw [arg_listTerm]
    refine fut_now ⟨X, [_], _, _, _, _, p', X, _, _, _, _, _, _, _, _, _, _, simulates_start hX (numStack_zero _) _ _ _ _, numStack_zero _,
      listRep_listTerm q _, ?_, hX, rfl⟩
    exact stream_changes hg _ _ _ _ _ _ _
  | cons b bs ih =>
    intro l g p e hg hp
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    adv until cW
    rw [arg_listTerm]
    refine ih (b :: l) _ _ _ ?_ ?_
    · rw [List.length_cons, pow_succ, mul_two]; exact genRep_dbl hg _ _ _ _ _ _
    · refine bitStream_cons ?_ hp fun k s => by adv; exact fut_now rfl
      cases b
      · exact ⟨fun _ x y s => by adv; exact fut_now rfl, fun h => by cases h⟩
      · exact ⟨fun h => absurd rfl h, fun _ x y s => by adv; exact fut_now rfl⟩

theorem loop_start (n q : List Bool) : Fut (.mk mainTerm [], [.mk (listTerm (input n q)) []])
    (Loop (read (rowNumber n)) (read (rowNumber n), [.num 0]) 0 q.length (changes (2 ^ n.length))) := by
  unfold input
  adv until cW
  have := read_input q n.reverse [] (.mk cGEN envW) dC [] (genRep_gen _ _ _) bitStream_dC
  simp only [List.reverse_reverse, List.append_nil] at this
  exact this
end A3.Term
