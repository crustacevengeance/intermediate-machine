import IntermediateMachine.H0.Term.Count
import IntermediateMachine.A3.Term.Main
/-! The loop of the row, and the theorem: the term computes the set `D`. -/
namespace H0.Term
open A3.Term
open scoped Classical

/-- `V` runs the remaining `r` attempts; without attempt left, it runs for ever. -/
def RecR (g : List Cl) : ℕ → Cl → Prop
  | 0, V => ∀ M S, ¬ A3.Term.Halts (V, [M, S])
  | r + 1, V => ∀ M S, ∃ V', RecR g r V' ∧ Fut (V, [M, S]) (· = (.mk cTry (envM M V' g), [.mk cTry (envM M V' g), S]))

theorem no_halt_base (e : List Cl) (M S) : ¬ A3.Term.Halts (.mk cBase e, [M, S]) := by
  have h : Fut (.mk cBase e, [M, S]) (· = (.mk p34 (S :: M :: e), [.mk p34 (S :: M :: e)])) := by
    adv until p34; exact fut_now rfl
  rw [Fut.halts_iff h]
  refine no_halt (P := (· = (.mk p34 (S :: M :: e), [.mk p34 (S :: M :: e)]))) ?_ ?_ _ rfl
  · rintro _ rfl ⟨b, e, h⟩; cases h
  · rintro _ rfl; exact ⟨2, rfl⟩

theorem recR_len (g : List Cl) : ∀ r q V, ListRep r q →
    (∀ s, Fut (V, s) (· = (.mk cLen g, .mk cLen g :: q :: .mk cNext (envL g) :: .mk cBase (envL g) :: s))) → RecR g r V := by
  intro r
  induction r with
  | zero =>
    intro q V hq hV M S
    have h : Fut (V, [M, S]) (· = (.mk cBase (envL g), [M, S])) := by
      refine use_eq (hV _) ?_
      adv; exact hq _ _ _
    rw [Fut.halts_iff h]; exact no_halt_base _ _ _
  | succ r ih =>
    intro q V hq hV M S
    have h := hq (.mk p77 (.mk cBase (envL g) :: .mk cNext (envL g) :: q :: .mk cLen g :: g)) (.mk cBase (envL g) :: [M, S])
    have h0 : Fut (V, [M, S]) (· = (q, .mk p77 (.mk cBase (envL g) :: .mk cNext (envL g) :: q :: .mk cLen g :: g) ::
        .mk cBase (envL g) :: [M, S])) := use_eq (hV _) (by adv; exact fut_now rfl)
    obtain ⟨n, b, q', hq', hn⟩ := h
    refine ⟨.mk p76 (.mk cBase (envL g) :: q' :: b :: .mk cBase (envL g) :: .mk cNext (envL g) :: q :: .mk cLen g :: g),
      ih q' _ hq' fun s => by adv until cLen; exact fut_now rfl, use_eq h0 (use_eq ⟨n, hn⟩ ?_)⟩
    adv until cTry
    exact fut_now rfl

/-! ### The loop -/
/-- The state of the loop at stage `t`, for the row `p` and the number `n`. -/
def AtT (p : List Bool) (n t : ℕ) (A : St) : Prop :=
  ∃ r0 mk0 w0 P self M V S, PR p P ∧ ChR (H0.tried p t) M ∧ ChR (t - H0.tried p t) S ∧ H0.tried p t < n ∧
    RecR (envG r0 mk0 w0 P self) (n - H0.tried p t - 1) V ∧
    A = (.mk cTry (envM M V (envG r0 mk0 w0 P self)), [.mk cTry (envM M V (envG r0 mk0 w0 P self)), S])

theorem ch_succ_no {k S} (h : ChR k S) (e) : ChR (k + 1) (.mk p30 (S :: e)) := by
  intro f x
  exact ⟨S, .mk p29 (x :: f :: S :: e), h, fun s => by adv; exact fut_now rfl, fun s => by adv; exact fut_now rfl⟩
theorem ch_succ_yes {k M} (h : ChR k M) (a b e) : ChR (k + 1) (.mk p26 (a :: b :: M :: e)) := by
  intro f x
  exact ⟨M, .mk p25 (x :: f :: a :: b :: M :: e), h, fun s => by adv; exact fut_now rfl, fun s => by adv; exact fut_now rfl⟩

theorem fut_of_red {X Y Z} (h : Fut X (· = Y)) (k : Fut Y (· = Z)) : Fut X (· = Z) := use_eq h k

theorem at_step {p n t A} (h : AtT p n t A) :
    (H0.Chooses p t → A3.Term.Halts A) ∧ (¬ H0.Chooses p t →
      (H0.tried p (t + 1) < n → Fut1 A (AtT p n (t + 1))) ∧ (¬ H0.tried p (t + 1) < n → ¬ A3.Term.Halts A)) := by
  obtain ⟨r0, mk0, w0, P, self, M, V, S, hP, hM, hS, hn, hV, rfl⟩ := h
  have le := H0.tried_le p t
  have hE : Fut (.mk (.app (.app (.app (.var 5) cTape) cYes) cNo) (envS S M V (envG r0 mk0 w0 P self)), [])
      (· = (if H0.E (H0.tape p (H0.tried p t) (t - H0.tried p t)) then .mk cYes (envS S M V (envG r0 mk0 w0 P self))
        else .mk cNo (envS S M V (envG r0 mk0 w0 P self)), [])) := by
    adv until cE
    exact dec_E _ _ _ _ (wrep_tape hP hM hS) _ _ _
  have go : step (step (.mk cTry (envM M V (envG r0 mk0 w0 P self)), [.mk cTry (envM M V (envG r0 mk0 w0 P self)), S])) =
      (.mk (.app (.app (.app (.var 5) cTape) cYes) cNo) (envS S M V (envG r0 mk0 w0 P self)), []) := rfl
  have test := stack_test (V := V) (r0 := r0) (mk0 := mk0) (w0 := w0) (self := self) hP hM hS
  rw [show H0.tried p t + (t - H0.tried p t) = t by omega] at test
  have cheap : H0.Cheap p (H0.tried p t) t ↔ 2 ^ t - 4 ^ p.length * H0.late (H0.tried p t) t ≠ 0 := by
    unfold H0.Cheap; rw [mul_comm]; omega
  have start : Fut (step (.mk cTry (envM M V (envG r0 mk0 w0 P self)), [.mk cTry (envM M V (envG r0 mk0 w0 P self)), S]))
      (· = (.mk (.app (.app (.app (.var 5) cTape) cYes) cNo) (envS S M V (envG r0 mk0 w0 P self)), [])) := ⟨1, rfl⟩
  have start0 : Fut (.mk cTry (envM M V (envG r0 mk0 w0 P self)), [.mk cTry (envM M V (envG r0 mk0 w0 P self)), S])
      (· = (.mk (.app (.app (.app (.var 5) cTape) cYes) cNo) (envS S M V (envG r0 mk0 w0 P self)), [])) := ⟨2, rfl⟩
  have tr : H0.tried p (t + 1) = if H0.E (H0.tape p (H0.tried p t) (t - H0.tried p t)) ∧ ¬ H0.Cheap p (H0.tried p t) t
      then H0.tried p t + 1 else H0.tried p t := rfl
  by_cases e : H0.E (H0.tape p (H0.tried p t) (t - H0.tried p t))
  · rw [ite_eq_left e] at hE
    have yes : Fut (.mk cYes (envS S M V (envG r0 mk0 w0 P self)), [])
        (· = (.mk (.app (.app (.app (.app (.var 2) (.var 6)) cG0) (.var 5)) cStack) (envS S M V (envG r0 mk0 w0 P self)),
          [.mk p27 (envS S M V (envG r0 mk0 w0 P self)), .mk p0 (envS S M V (envG r0 mk0 w0 P self))])) := ⟨2, rfl⟩
    by_cases c : H0.Cheap p (H0.tried p t) t
    · refine ⟨fun _ => ?_, fun h => absurd ⟨e, c⟩ h⟩
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (cheap.1 c)
      rw [hk] at test
      refine Fut.halts (fut_of_red start0 (fut_of_red hE yes)) ?_
      obtain ⟨i, X, _, hi⟩ := test _ _ _
      exact Fut.halts ⟨i, hi⟩ ⟨1, _, _, rfl⟩
    · refine ⟨fun h => absurd h.2 c, fun _ => ?_⟩
      rw [ite_eq_left ⟨e, c⟩] at tr
      have z : 2 ^ t - 4 ^ p.length * H0.late (H0.tried p t) t = 0 := not_not.1 fun h => c (cheap.2 h)
      rw [z] at test
      have next : Fut (.mk (.app (.app (.app (.var 5) cTape) cYes) cNo) (envS S M V (envG r0 mk0 w0 P self)), [])
          (· = (V, [.mk p26 (envS S M V (envG r0 mk0 w0 P self)), S])) := by
        refine fut_of_red hE (fut_of_red yes (use_eq (test _ _ _) ?_))
        adv; exact fut_now rfl
      constructor
      · intro hn'
        rw [tr] at hn'
        obtain ⟨r, hr⟩ : ∃ r, n - H0.tried p t - 1 = r + 1 := ⟨n - H0.tried p t - 2, by omega⟩
        rw [hr] at hV
        obtain ⟨V', h1, h2⟩ := hV (.mk p26 (envS S M V (envG r0 mk0 w0 P self))) S
        refine Fut1.of (fut_now rfl) (use_eq (fut_of_red start (fut_of_red next h2)) (fut_now ?_))
        refine ⟨r0, mk0, w0, P, self, _, V', S, hP, ?_, ?_, by rw [tr]; exact hn', ?_, rfl⟩
        · rw [tr]; exact ch_succ_yes hM _ _ _
        · rw [tr, show t + 1 - (H0.tried p t + 1) = t - H0.tried p t by omega]; exact hS
        · rw [tr, show n - (H0.tried p t + 1) - 1 = r by omega]; exact h1
      · intro hn'
        rw [tr] at hn'
        rw [show n - H0.tried p t - 1 = 0 by omega] at hV
        rw [Fut.halts_iff (fut_of_red start0 next)]
        exact hV _ _
  · refine ⟨fun h => absurd h.1 e, fun _ => ?_⟩
    rw [ite_eq_right e] at hE
    rw [ite_eq_right fun h => e h.1] at tr
    refine ⟨fun _ => ?_, fun h => absurd (by rw [tr]; exact hn) h⟩
    refine Fut1.of (fut_now rfl) (use_eq (fut_of_red start hE) ?_)
    adv until cTry
    refine fut_now ⟨r0, mk0, w0, P, self, M, V, _, hP, ?_, ?_, by rw [tr]; exact hn, ?_, rfl⟩
    · rw [tr]; exact hM
    · rw [tr, show t + 1 - H0.tried p t = t - H0.tried p t + 1 by omega]; exact ch_succ_no hS _
    · rw [tr]; exact hV

theorem at_not_final {p n t A} (h : AtT p n t A) : ¬ Final A := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
  rintro ⟨b, e, h⟩; cases h
theorem chooses_of_halts {p n} : ∀ i t A, AtT p n t A → Final (run i A) → ∃ t', H0.Chooses p t' ∧ H0.tried p t' < n := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro t A h hi
    by_cases c : H0.Chooses p t
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hn, _⟩ := h; exact ⟨t, c, hn⟩
    · have k := (at_step h).2 c
      by_cases hn : H0.tried p (t + 1) < n
      · obtain ⟨j, hj⟩ := k.1 hn
        cases i with
        | zero => exact absurd hi (at_not_final h)
        | succ i => exact ih (i + 1 - (j + 1)) (by omega) _ _ hj (final_sub hi)
      · exact absurd ⟨i, hi⟩ (k.2 hn)
theorem halts_of_chooses {p n} : ∀ d t A, AtT p n t A → H0.Chooses p (t + d) → H0.tried p (t + d) < n → A3.Term.Halts A := by
  intro d
  induction d with
  | zero => intro t A h c _; exact (at_step h).1 c
  | succ d ih =>
    intro t A h c hn
    by_cases c0 : H0.Chooses p t
    · exact (at_step h).1 c0
    · obtain ⟨i, hi⟩ := ((at_step h).2 c0).1 (lt_of_le_of_lt (H0.tried_mono p (by omega)) hn)
      rw [show t + (d + 1) = t + 1 + d by omega] at c hn
      obtain ⟨j, hj⟩ := ih (t + 1) _ hi c hn
      exact ⟨i + 1 + j, by rwa [run_add]⟩

/-! ### Reading the input -/
notation "loopC" => Cl.mk cLoop []
/-- When the whole program has been read: the attempts begin, with the numbers 0 and 0. -/
def Begin (l q : List Bool) (A : St) : Prop :=
  ∃ r0 mk0 w0 P self V Z, PR l P ∧ RecR (envG r0 mk0 w0 P self) q.length V ∧ ChR 0 Z ∧ A = (V, [Z, Z])

theorem pr_cons {b l B P} (hB : BitIs b B) (hP : PR l P) (a0 a1 a2 a3 e) :
    PR (b :: l) (.mk p79 (B :: a0 :: a1 :: a2 :: a3 :: P :: e)) := by
  intro c z
  exact ⟨B, P, .mk p61 (z :: c :: B :: a0 :: a1 :: a2 :: a3 :: P :: e), hB, hP, fun s => by adv; exact fut_now rfl,
    fun s => by adv; exact fut_now rfl⟩

theorem read_input (q : List Bool) : ∀ (bs l : List Bool) (P : Cl) (e), PR l P →
    Fut (loopC, loopC :: P :: .mk (listTerm (bs.flatMap (fun b => [true, b]) ++ false :: q)) e :: [])
      (Begin (bs.reverse ++ l) q) := by
  intro bs
  induction bs with
  | nil =>
    intro l P e hP
    simp only [List.reverse_nil, List.nil_append, List.flatMap_nil]
    adv until p36
    rw [arg_listTerm]
    refine Fut.adv 2 (fut_now ⟨_, _, _, _, _, _, _, hP, recR_len _ q.length _ _ (listRep_listTerm q _) fun s => ⟨5, rfl⟩,
      ch_zero _, rfl⟩)
  | cons b bs ih =>
    intro l P e hP
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    adv until cLoop
    rw [arg_listTerm]
    refine ih (b :: l) _ _ ?_
    refine pr_cons ?_ hP _ _ _ _ _
    intro x y s
    cases b <;> (adv; exact fut_now rfl)

theorem listTerm_begin (n q : List Bool) : Fut (.mk mainTerm [], [.mk (listTerm (input n q)) []]) (Begin n q) := by
  unfold input
  adv until cLoop
  have := read_input q n.reverse [] (.mk p0 [loopC]) [] (fun c z s => by adv; exact fut_now rfl)
  simp only [List.reverse_reverse, List.append_nil] at this
  exact this

/-- The term, applied to the input of the row `n` and of the word `q`, has a weak head normal form iff `(n, |q|) ∈ D`. -/
theorem mainTerm_computes (n q : List Bool) :
    HasWHNF (.app mainTerm (listTerm (input n q))) ↔ (n, q.length) ∈ H0.D := by
  rw [halts_app mainTerm_closed (listTerm_closed _)]
  obtain ⟨i, r0, mk0, w0, P, self, V, Z, hP, hV, hZ, hi⟩ := listTerm_begin n q
  rw [Fut.halts_iff ⟨i, hi⟩]
  show _ ↔ ∃ t, H0.Chooses n t ∧ H0.tried n t < q.length
  rcases hq : q.length with _ | r
  · rw [hq] at hV
    exact ⟨fun h => absurd h (hV _ _), fun ⟨_, _, h⟩ => absurd h (Nat.not_lt_zero _)⟩
  · rw [hq] at hV
    obtain ⟨V', h1, h2⟩ := hV Z Z
    rw [Fut.halts_iff h2]
    have h0 : AtT n (r + 1) 0 (.mk cTry (envM Z V' (envG r0 mk0 w0 P self)), [.mk cTry (envM Z V' (envG r0 mk0 w0 P self)), Z]) :=
      ⟨r0, mk0, w0, P, self, Z, V', Z, hP, hZ, hZ, Nat.succ_pos _, h1, rfl⟩
    constructor
    · rintro ⟨k, hk⟩; exact chooses_of_halts k 0 _ h0 hk
    · rintro ⟨t, c, hn⟩; exact halts_of_chooses t 0 _ h0 (by rwa [Nat.zero_add]) (by rwa [Nat.zero_add])
end H0.Term
