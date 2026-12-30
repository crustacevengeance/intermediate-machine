import IntermediateMachine.A4.Term.Watch
/-! The loop of a row: one turn, and the start. -/
namespace A4.Term
open A3.Term

/-! ### `Y Y` never halts -/
inductive YG : Cl → Prop
  | y : YG yC
  | fix {h} : YG h → YG (fixC h)
theorem no_halt_YY (s) : ¬ Halts (yC, yC :: s) := by
  refine no_halt (P := fun A => ∃ g f s, YG g ∧ YG f ∧ A = (g, f :: s)) ?_ ?_ _ ⟨_, _, _, .y, .y, rfl⟩
  · rintro _ ⟨g, f, s, _, _, rfl⟩ ⟨b, e, h⟩; cases h
  · rintro _ ⟨g, f, s, hg, hf, rfl⟩
    cases hg with
    | y =>
      refine .of (C := (yC, f :: s)) (fut_now rfl) ?_
      adv
      exact fut_now ⟨_, _, _, hf, .fix hf, rfl⟩
    | @fix h hh =>
      refine .of (C := (fixC h, f :: s)) (fut_now rfl) ?_
      adv
      exact fut_now ⟨_, _, _, hh, .fix hh, rfl⟩

/-! ### The word `q` -/
/-- `Q` is the list of the bits `l` -/
def LRep : List Bool → Cl → Prop
  | [], Q => ∀ x y s, Fut (Q, x :: y :: s) (· = (y, s))
  | b :: l, Q => ∀ k s, Fut (Q, k :: s) fun B => ∃ b' T, IsBit (b = true) b' ∧ LRep l T ∧ B = (k, b' :: T :: s)
/-- the list is finished -/
def Ended (Q : Cl) : Prop := (∀ x y s, Fut (Q, x :: y :: s) (· = (y, s))) ∨ ∀ x s, Fut (Q, x :: s) (· = (x, s))
/-- the word `q` after `t` ticks -/
def LAt (q : List Bool) (t : ℕ) (Q : Cl) : Prop := if t ≤ q.length then LRep (q.drop t) Q else Ended Q

theorem isBit_bool (b : Bool) (e) : IsBit (b = true) (.mk (boolTerm b) e) := by
  cases b
  · exact ⟨fun _ x y s => by adv; exact fut_now rfl, fun h => by cases h⟩
  · exact ⟨fun h => absurd rfl h, fun _ x y s => by adv; exact fut_now rfl⟩
theorem lRep_listTerm : ∀ (q : List Bool) (e), LRep q (.mk (listTerm q) e)
  | [], e => fun x y s => by adv; exact fut_now rfl
  | b :: q, e => fun k s => by adv; rw [arg_listTerm]; exact fut_now ⟨_, _, isBit_bool b _, lRep_listTerm q _, rfl⟩
theorem ended_tail {Q} (h : Ended Q) (a b c e) : Ended (.mk tTl (a :: b :: c :: Q :: e)) := by
  rcases h with h | h
  · refine .inr fun x s => ?_
    adv; exact use_eq (h _ _ _) (fut_now rfl)
  · refine .inl fun x y s => ?_
    adv; refine use_eq (h _ _) ?_
    adv; exact fut_now rfl
theorem lAt_tail {q t Q} (h : LAt q t Q) (a b c e) : LAt q (t + 1) (.mk tTl (a :: b :: c :: Q :: e)) := by
  unfold LAt at *
  by_cases h1 : t ≤ q.length
  · rw [ite_eq_left h1] at h
    by_cases h2 : t + 1 ≤ q.length
    · rw [ite_eq_left h2]
      rw [List.drop_eq_getElem_cons (by omega : t < q.length)] at h
      have red : ∀ s, Fut (.mk tTl (a :: b :: c :: Q :: e), s) fun B => ∃ T, LRep (q.drop (t + 1)) T ∧ B = (T, s) := by
        intro s
        adv; refine (h _ _).andThen ?_
        rintro _ ⟨b', T, _, hT, rfl⟩
        adv; exact fut_now ⟨T, hT, rfl⟩
      revert red
      generalize q.drop (t + 1) = l
      intro red
      cases l with
      | nil => exact fun x y s => (red _).andThen fun _ ⟨T, hT, e⟩ => e ▸ hT x y s
      | cons b l => exact fun k s => (red _).andThen fun _ ⟨T, hT, e⟩ => e ▸ hT k s
    · rw [ite_eq_right h2]
      rw [show q.drop t = [] by apply List.drop_eq_nil_of_le; omega] at h
      exact ended_tail (.inl h) _ _ _ _
  · rw [ite_eq_right h1] at h
    rw [ite_eq_right (by omega)]
    exact ended_tail h _ _ _ _

/-! ### The program of the row -/
/-- `V` applied to `N j` runs `τ` on `N (t + j)` -/
def VRun (τ : Tree) (t : ℕ) (V : Cl) : Prop := ∀ j y s, VRep (N j) y → Fut (V, y :: s) fun B =>
  ∃ V0 y', VRep τ.tm V0 ∧ VRep (N (t + j)) y' ∧ B = (V0, y' :: s)
theorem vRun_zero {τ : Tree} {V} (h : VRep τ.tm V) : VRun τ 0 V := fun j y s hy =>
  fut_now ⟨_, _, h, by rwa [Nat.zero_add], rfl⟩
theorem vRun_succ {τ t V} (h : VRun τ t V) (a b c d e) : VRun τ (t + 1) (.mk tNv (a :: b :: c :: d :: V :: e)) := by
  intro j y s hy
  adv
  refine (h (j + 1) _ _ ⟨y, hy, fun x s => ?_⟩).andThen ?_
  · adv; exact fut_now rfl
  · rintro _ ⟨V0, y', h1, h2, rfl⟩
    exact fut_now ⟨V0, y', h1, by rwa [show t + 1 + j = t + (j + 1) by omega], rfl⟩

/-! ### One turn of the loop -/
abbrev eL (q G v : Cl) : List Cl := q :: G :: v :: e0
abbrev fixL (e : List Cl) : Cl := fixC (.mk tL e)
/-- State of the loop at tick `t`: current run `c` (it does not matter if there is a change now), stream of changes `γ`. -/
def Loop (τ : Tree) (q : List Bool) (t : ℕ) (c : Cfg) (γ : ℕ → Prop) (A : St) : Prop :=
  ∃ q0 G v V Q S W, VRun τ t V ∧ LAt q t Q ∧ (γ 0 ∨ Sm (fixL (eL q0 G v)) c S []) ∧ BitStream γ W ∧
    A = (.mk tL (eL q0 G v), [fixL (eL q0 G v), V, Q, S, W])
theorem loop_not_final {τ q t c γ A} (h : Loop τ q t c γ A) : ¬ Final A := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
  rintro ⟨b, e, h⟩; cases h

abbrev start (τ : Tree) (t : ℕ) : Cfg := .ap τ.tm (N t) []

/-- the end of a turn, once the run `X` to continue is chosen -/
theorem turn {τ q t c} {γ : ℕ → Prop} {q0 G v V Q S W W' X u} (hV : VRun τ t V) (hQ : LAt q t Q) (hW : BitStream (fun i => γ (i + 1)) W')
    (hX : Sm (fixL (eL q0 G v)) c X []) {A : St} (hA : ∃ C, Fut A (· = C) ∧ Fut (step C) (· =
      (X, [.mk tH (u :: W :: S :: Q :: V :: fixL (eL q0 G v) :: eL q0 G v), W']))) :
    (HaltsWithin c 0 → Halts A) ∧ (¬ HaltsWithin c 0 → ∃ c', (∀ s, HaltsWithin c (s + 1) ↔ HaltsWithin c' s) ∧
      Fut1 A (Loop τ q (t + 1) c' fun i => γ (i + 1))) := by
  obtain ⟨C, hC, hA⟩ := hA
  rcases sm_cases _ X [] _ c le_rfl hX with ⟨h0, h1⟩ | ⟨h0, c', h1, h2⟩
  · refine ⟨fun _ => ?_, fun h => absurd h0 h⟩
    refine Fut.halts hC (.of_step ?_)
    refine Fut.halts hA (final_of_fut ?_)
    refine (h1 _).andThen ?_
    rintro _ ⟨w, rfl⟩
    adv; exact fut_now ⟨_, _, rfl⟩
  · refine ⟨fun h => absurd h h0, fun _ => ⟨c', h1, .of hC ?_⟩⟩
    refine use_eq hA ?_
    refine (h2 _ _).andThen ?_
    rintro _ ⟨r, rfl, hr⟩
    adv until tL
    exact fut_now ⟨_, _, _, _, _, _, _, vRun_succ hV _ _ _ _ _, lAt_tail hQ _ _ _ _, .inr hr, hW, rfl⟩

theorem loop_turn {τ q t c γ A} (h : Loop τ q t c γ A) :
    (¬ γ 0 → (HaltsWithin c 0 → Halts A) ∧ (¬ HaltsWithin c 0 → ∃ c', (∀ s, HaltsWithin c (s + 1) ↔ HaltsWithin c' s) ∧
      Fut1 A (Loop τ q (t + 1) c' fun i => γ (i + 1)))) ∧
    (γ 0 → q[t]? = some false → (HaltsWithin (start τ t) 0 → Halts A) ∧ (¬ HaltsWithin (start τ t) 0 →
      ∃ c', (∀ s, HaltsWithin (start τ t) (s + 1) ↔ HaltsWithin c' s) ∧ Fut1 A (Loop τ q (t + 1) c' fun i => γ (i + 1)))) ∧
    (γ 0 → q[t]? = none → ¬ Halts A) ∧
    (γ 0 → q[t]? = some true → (Halts A ↔ t + 1 = q.length)) := by
  obtain ⟨q0, G, v, V, Q, S, W, hV, hQ, hS, hW, rfl⟩ := h
  obtain ⟨n, b, W', hb, hW', hn⟩ := hW.out (.mk tLc (W :: S :: Q :: V :: fixL (eL q0 G v) :: eL q0 G v)) []
  have first : Fut (.mk tL (eL q0 G v), [fixL (eL q0 G v), V, Q, S, W])
      (· = (.mk tLc (W :: S :: Q :: V :: fixL (eL q0 G v) :: eL q0 G v), [b, W'])) := by
    adv; exact ⟨n, hn⟩
  -- the restart
  have stop : γ 0 → Fut (step (.mk tLc (W :: S :: Q :: V :: fixL (eL q0 G v) :: eL q0 G v), [b, W']))
      (· = (.mk tR (b :: W :: S :: Q :: V :: fixL (eL q0 G v) :: eL q0 G v),
        [.mk tH (b :: W :: S :: Q :: V :: fixL (eL q0 G v) :: eL q0 G v), W'])) := fun hg => by
    adv; exact use_eq (hb.2 hg _ _ _) (fut_now rfl)
  have stop' : γ 0 → Fut (.mk tL (eL q0 G v), [fixL (eL q0 G v), V, Q, S, W])
      (· = (.mk tR (b :: W :: S :: Q :: V :: fixL (eL q0 G v) :: eL q0 G v),
        [.mk tH (b :: W :: S :: Q :: V :: fixL (eL q0 G v) :: eL q0 G v), W'])) := fun hg =>
    first.andThen fun B e => by subst e; exact Fut.adv 1 (stop hg)
  refine ⟨fun hg => ?_, fun hg hq => ?_, fun hg hq => ?_, fun hg hq => ?_⟩
  · refine turn (S := S) (W := W) (u := b) hV hQ hW' (hS.resolve_left hg) ⟨_, first, ?_⟩
    adv; exact use_eq (hb.1 hg _ _ _) (fut_now rfl)
  · refine turn hV hQ hW' (X := .mk tR (b :: W :: S :: Q :: V :: fixL (eL q0 G v) :: eL q0 G v)) ?_ ⟨_, first, stop hg⟩
    obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 hq
    unfold LAt at hQ
    rw [ite_eq_left (by omega), List.drop_eq_getElem_cons hl, he] at hQ
    intro s
    adv; refine (hQ _ _).andThen ?_
    rintro _ ⟨b', T, hb', _, rfl⟩
    adv; refine use_eq (hb'.1 (by simp) _ _ _) ?_
    adv; refine (hV 0 _ _ (rx_code [])).andThen ?_
    rintro _ ⟨V0, y', h1, h2, rfl⟩
    exact fut_now ⟨_, _, _, h1, h2, fun s => fut_now rfl, rfl⟩
  · have hl := List.getElem?_eq_none_iff.1 hq
    have hE : Ended Q := by
      unfold LAt at hQ
      split at hQ
      · rw [List.drop_eq_nil_of_le hl] at hQ; exact .inl hQ
      · exact hQ
    have key : Fut (.mk tL (eL q0 G v), [fixL (eL q0 G v), V, Q, S, W]) fun B => ∃ s, B = (yC, yC :: s) := by
      refine use_eq (stop' hg) ?_
      rcases hE with hE | hE
      · adv; refine use_eq (hE _ _ _) ?_
        exact ⟨2, _, rfl⟩
      · adv; refine use_eq (hE _ _) ?_
        exact ⟨5, _, rfl⟩
    obtain ⟨i, s, hi⟩ := key
    rw [Fut.halts_iff ⟨i, hi⟩]; exact no_halt_YY _
  · obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 hq
    unfold LAt at hQ
    rw [ite_eq_left (by omega), List.drop_eq_getElem_cons hl, he] at hQ
    have key : Fut (.mk tL (eL q0 G v), [fixL (eL q0 G v), V, Q, S, W]) fun B => ∃ T e, LRep (q.drop (t + 1)) T ∧
        B = (T, [.mk (.app (.var 9) (.var 9)) (b :: W :: S :: Q :: V :: fixL (eL q0 G v) :: eL q0 G v), .mk tH e, W']) ∧
        ∃ a b c d V' f, e = a :: b :: c :: d :: V' :: fixL (eL q0 G v) :: f := by
      refine use_eq (stop' hg) ?_
      adv; refine (hQ _ _).andThen ?_
      rintro _ ⟨b', T, hb', hT, rfl⟩
      adv; refine use_eq (hb'.2 rfl _ _ _) ?_
      exact fut_now ⟨T, _, hT, rfl, _, _, _, _, _, _, rfl⟩
    obtain ⟨i, T, e, hT, hi, x1, x2, x3, x4, V', f, rfl⟩ := key
    rw [Fut.halts_iff ⟨i, hi⟩]
    by_cases h1 : t + 1 = q.length
    · rw [List.drop_eq_nil_of_le (by omega)] at hT
      refine ⟨fun _ => h1, fun _ => final_of_fut (use_eq (hT _ _ _) ?_)⟩
      adv; exact fut_now ⟨_, _, rfl⟩
    · refine ⟨fun h => absurd h ?_, fun h => absurd h h1⟩
      rw [List.drop_eq_getElem_cons (by omega : t + 1 < q.length)] at hT
      have k2 : Fut (T, [.mk (.app (.var 9) (.var 9)) (b :: W :: S :: Q :: V :: fixL (eL q0 G v) :: eL q0 G v),
          .mk tH (x1 :: x2 :: x3 :: x4 :: V' :: fixL (eL q0 G v) :: f), W']) fun B => ∃ s, B = (yC, yC :: s) := by
        refine (hT _ _).andThen ?_
        rintro _ ⟨b', T', _, _, rfl⟩
        exact ⟨2, _, rfl⟩
      obtain ⟨j, s, hj⟩ := k2
      rw [Fut.halts_iff ⟨j, hj⟩]; exact no_halt_YY _

/-! ### The start -/
theorem end_stream (a b c) : BitStream (fun _ => False) (.mk (.app (.var 3) tEnd) (a :: b :: c :: e0)) := by
  refine ⟨fun β Z => β = (fun _ => False) ∧ (Z = .mk (.app (.var 3) tEnd) (a :: b :: c :: e0) ∨
    Z = fixC (.mk tEnd (a :: b :: c :: e0))), ⟨rfl, .inl rfl⟩, ?_⟩
  rintro _ Z ⟨rfl, rfl | rfl⟩ k s
  all_goals
    adv
    refine fut_now ⟨_, _, ⟨fun _ x y s => ?_, False.elim⟩, ⟨rfl, .inr rfl⟩, rfl⟩
    adv; exact fut_now rfl

/-- The changes seen by a row that watches the trees of depth `≤ d`. -/
def changes (d : ℕ) (k : ℕ) : Prop := ∃ t : Tree, t.depth ≤ d ∧ StopsAt (start t 0) k

theorem handler_w (a b c) : Handler (fun t => StopsAt (start t 0)) (.mk tW (a :: b :: c :: e0)) := by
  intro t V γ w Z hV hw hZ
  apply watcher
  intro s
  refine use_eq (hZ s) ?_
  adv until tM
  refine fut_now ⟨_, _, _, V :: a :: b :: c :: e0, fun s => ?_, hw, rfl⟩
  adv; exact fut_now ⟨_, _, _, hV, rx_code _, fun s => fut_now rfl, rfl⟩

theorem row_start {τ : Tree} {V G d} (hV : VRep τ.tm V) (hG : Enum d G) (h0 : changes d 0) (q : List Bool) (e c) :
    Fut (.mk tRow e0, [V, G, .mk (listTerm q) e]) (Loop τ q 0 c (changes d)) := by
  adv until tL
  refine fut_now ⟨_, _, _, _, _, _, _, vRun_zero hV, ?_, .inl h0, ?_, rfl⟩
  · unfold LAt; rw [ite_eq_left (Nat.zero_le _), List.drop_zero]; exact lRep_listTerm q e
  · have := hG _ _ _ _ (.mk tWS (.mk (listTerm q) e :: G :: V :: e0)) (handler_w (.mk (listTerm q) e) G V)
      (end_stream (.mk (listTerm q) e) G V) fun s => by adv; exact fut_now rfl
    refine (congrArg (fun β => BitStream β _) ?_).mp this
    funext k; simp [changes]

theorem X_change {d : ℕ} (h : 1 ≤ d) : changes d 0 :=
  ⟨.X, h, X_halts, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem len_pos (t : Tree) : 1 ≤ t.len := by cases t <;> simp [Tree.len]

/-- The term, on the text of `τ` followed by `q`, starts the loop of the row `τ`. -/
theorem main_start (τ : Tree) (q : List Bool) (c) :
    Fut (.mk mainTerm [], [.mk (listTerm (text τ ++ q)) []]) (Loop τ q 0 c (changes τ.len)) := by
  adv until tE
  refine (reader τ _ _ 0 _ _ _ (enum_zero _)).andThen ?_
  rintro _ ⟨V, G, e, rfl, hV, hG⟩
  rw [Nat.zero_add] at hG
  exact row_start hV hG (X_change (len_pos τ)) q e c
/-- On a word that does not begin with the text of a tree, the term halts. -/
theorem main_or (w : List Bool) : (∃ t q, w = text t ++ q) ∨ (Halts (.mk mainTerm [], [.mk (listTerm w) []]) ∧
    (w.foldl scan (1, 1, [])).1 ≠ 0) := by
  rcases reader_or _ w le_rfl with ⟨t, q, h, _⟩ | ⟨h, h'⟩
  · exact .inl ⟨t, q, h⟩
  · refine .inr ⟨?_, h' 0 1⟩
    have start : Fut (.mk mainTerm [], [.mk (listTerm w) []]) (· = (.mk tE e0, [fixE, .mk tRow e0, .mk KI e0, .mk (listTerm w) []])) := by
      adv until tE
      exact fut_now rfl
    exact Fut.halts start (h _ _ 0 _ (enum_zero _))
end A4.Term
