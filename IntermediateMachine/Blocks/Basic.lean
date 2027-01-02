import IntermediateMachine.Statement
import Mathlib.Data.List.GetD
import Mathlib.Logic.Relation
/-! Generic facts: counted runs, tapes as functions, the link with `Statement.lean`. -/
namespace IntermediateMachine.Blocks
open Function

section gen
variable {α : Type} {σ : α → Option α}

/-- `Reach σ t x y`: `t` steps of `σ` lead from `x` to `y`. -/
inductive Reach (σ : α → Option α) : ℕ → α → α → Prop
  | zero {x} : Reach σ 0 x x
  | succ {t x y z} : σ x = some y → Reach σ t y z → Reach σ (t + 1) x z

theorem Reach.trans {t u x y z} (h : Reach σ t x y) (h' : Reach σ u y z) : Reach σ (t + u) x z := by
  induction h with
  | zero => simpa using h'
  | succ s _ ih => rw [Nat.add_right_comm]; exact .succ s (ih h')

theorem Reach.halts {t m x y} (h : Reach σ t x y) (h' : HaltsIn σ m y) : HaltsIn σ (t + m) x := by
  induction h with
  | zero => simpa using h'
  | succ s _ ih => rw [Nat.add_right_comm]; exact .next s (ih h')

theorem Reach.of_halts {t m x y} (h : Reach σ t x y) (h' : HaltsIn σ m x) : ∃ m', m = t + m' ∧ HaltsIn σ m' y := by
  induction h generalizing m with
  | zero => exact ⟨m, by simp, h'⟩
  | succ s _ ih =>
    cases h' with
    | stop h' => rw [h'] at s; cases s
    | next s' h' =>
      rw [s] at s'; cases s'
      obtain ⟨m', e, h⟩ := ih h'
      exact ⟨m', by omega, h⟩

/-- halting from some point -/
def Hal (σ : α → Option α) (x : α) : Prop := ∃ m, HaltsIn σ m x

theorem Reach.hal_iff {t x y} (h : Reach σ t x y) : Hal σ x ↔ Hal σ y :=
  ⟨fun ⟨_, h'⟩ => let ⟨m', _, h''⟩ := h.of_halts h'; ⟨m', h''⟩, fun ⟨_, h'⟩ => ⟨_, h.halts h'⟩⟩

/-- A step-by-step match between two deterministic systems preserves the number of steps to halt. -/
theorem haltsIn_iff_of_bisim {β : Type} {τ : β → Option β} (R : α → β → Prop)
    (h0 : ∀ x y, R x y → (σ x = none ↔ τ y = none))
    (h1 : ∀ x y x', R x y → σ x = some x' → ∃ y', τ y = some y' ∧ R x' y')
    (h2 : ∀ x y y', R x y → τ y = some y' → ∃ x', σ x = some x' ∧ R x' y') :
    ∀ m x y, R x y → (HaltsIn σ m x ↔ HaltsIn τ m y) := by
  intro m
  induction m with
  | zero =>
    intro x y r
    constructor
    · intro h; cases h with | stop h => exact .stop ((h0 x y r).1 h)
    · intro h; cases h with | stop h => exact .stop ((h0 x y r).2 h)
  | succ m ih =>
    intro x y r
    constructor
    · intro h; cases h with
      | next s h =>
        obtain ⟨y', s', r'⟩ := h1 x y _ r s
        exact .next s' ((ih _ _ r').1 h)
    · intro h; cases h with
      | next s h =>
        obtain ⟨x', s', r'⟩ := h2 x y _ r s
        exact .next s' ((ih _ _ r').2 h)

theorem reach_of_bisim {β : Type} {τ : β → Option β} (R : α → β → Prop)
    (h2 : ∀ x y y', R x y → τ y = some y' → ∃ x', σ x = some x' ∧ R x' y') :
    ∀ {t y y'}, Reach τ t y y' → ∀ x, R x y → ∃ x', Reach σ t x x' ∧ R x' y' := by
  intro t y y' h
  induction h with
  | zero => exact fun x r => ⟨x, .zero, r⟩
  | succ s _ ih =>
    intro x r
    obtain ⟨x1, s1, r1⟩ := h2 _ _ _ r s
    obtain ⟨x2, h2, r2⟩ := ih x1 r1
    exact ⟨x2, .succ s1 h2, r2⟩
end gen

/-! ### Tapes as functions -/

/-- A configuration whose tape is a function on `ℤ`: state, head position, tape. -/
structure FC (Q S : Type) where
  q : Q
  p : ℤ
  T : ℤ → S

variable {a b : ℕ}

/-- one step of a table on functional configurations -/
def fstep {Q S : Type} (δ : Q → S → Option (S × Bool × Q)) (f : FC Q S) : Option (FC Q S) :=
  (δ f.q (f.T f.p)).map fun y => ⟨y.2.2, if y.2.1 then f.p + 1 else f.p - 1, update f.T f.p y.1⟩

/-- the tape of a finite configuration, head at `0` -/
def cell (c : Cfg a b) (x : ℤ) : Fin (b + 1) :=
  if 0 ≤ x then (c.2.2.1 :: c.2.2.2).getD x.toNat 0 else (c.2.2.1 :: c.2.1).getD (-x).toNat 0
theorem cellL (c : Cfg a b) {x : ℤ} (h : x ≤ 0) : cell c x = (c.2.2.1 :: c.2.1).getD (-x).toNat 0 := by
  unfold cell
  by_cases h' : 0 ≤ x
  · obtain rfl : x = 0 := by omega
    simp
  · rw [ite_eq_right h']
theorem cellR (c : Cfg a b) {x : ℤ} (h : 0 ≤ x) : cell c x = (c.2.2.1 :: c.2.2.2).getD x.toNat 0 := by
  unfold cell; rw [ite_eq_left h]

theorem getD_tail (l : List (Fin (b + 1))) (m : ℕ) : (l.headD 0 :: l.tail).getD m 0 = l.getD m 0 := by
  cases l with
  | nil => cases m <;> simp
  | cons => rfl

theorem cell_right (q q' : Fin a) (L R : List (Fin (b + 1))) (h y : Fin (b + 1)) (x : ℤ) :
    cell (q', y :: L, R.headD 0, R.tail) x = if x = -1 then y else cell (q, L, h, R) (x + 1) := by
  by_cases h1 : 0 ≤ x
  · rw [ite_eq_right (by omega), cellR _ h1, cellR _ (by omega), show (x + 1).toNat = x.toNat + 1 by omega]
    exact getD_tail R _
  · rw [cellL _ (by omega)]
    by_cases h2 : x = -1
    · subst h2; rfl
    · rw [ite_eq_right h2, cellL _ (by omega), show (-x).toNat = (-(x + 1)).toNat + 1 by omega,
        show (-(x + 1)).toNat = (-(x + 1)).toNat - 1 + 1 by omega]
      rfl
theorem cell_left (q q' : Fin a) (L R : List (Fin (b + 1))) (h y : Fin (b + 1)) (x : ℤ) :
    cell (q', L.tail, L.headD 0, y :: R) x = if x = 1 then y else cell (q, L, h, R) (x + -1) := by
  by_cases h1 : x ≤ 0
  · rw [ite_eq_right (by omega), cellL _ h1, cellL _ (by omega), show (-(x + -1)).toNat = (-x).toNat + 1 by omega]
    exact getD_tail L _
  · rw [cellR _ (by omega)]
    by_cases h2 : x = 1
    · subst h2; rfl
    · rw [ite_eq_right h2, cellR _ (by omega), show x.toNat = (x + -1).toNat + 1 by omega,
        show (x + -1).toNat = (x + -1).toNat - 1 + 1 by omega]
      rfl

/-- a finite configuration and a functional one describe the same situation, up to translation -/
def Rel0 (c : Cfg a b) (f : FC (Fin a) (Fin (b + 1))) : Prop := f.q = c.1 ∧ ∀ x, f.T (f.p + x) = cell c x

theorem rel0_view (c : Cfg a b) : Rel0 c ⟨c.1, 0, cell c⟩ := ⟨rfl, fun x => by simp⟩

theorem rel0_step (M : TM a b) {c : Cfg a b} {f} (h : Rel0 c f) :
    (step M c = none ∧ fstep M f = none) ∨
    ∃ c' f', step M c = some c' ∧ fstep M f = some f' ∧ Rel0 c' f' := by
  obtain ⟨q, L, x, R⟩ := c
  obtain ⟨h1, hT⟩ := h
  have h2 : f.T f.p = x := by have := hT 0; rw [add_zero] at this; rw [this]; rfl
  simp only at h1
  cases ht : M q x with
  | none =>
    exact .inl ⟨by simp only [step, ht], by simp only [fstep, h1, h2, ht]; rfl⟩
  | some y =>
    obtain ⟨y, d, q'⟩ := y
    cases d with
    | true =>
      refine .inr ⟨(q', y :: L, R.headD 0, R.tail), ⟨q', f.p + 1, update f.T f.p y⟩,
        by simp only [step, ht], by simp only [fstep, h1, h2, ht]; rfl, rfl, fun z => ?_⟩
      show update f.T f.p y (f.p + 1 + z) = _
      rw [cell_right q q' L R x y z]
      by_cases hz : z = -1
      · subst hz; simp
      · rw [update_of_ne (by omega), ite_eq_right hz, ← hT, show f.p + 1 + z = f.p + (z + 1) by omega]
    | false =>
      refine .inr ⟨(q', L.tail, L.headD 0, y :: R), ⟨q', f.p - 1, update f.T f.p y⟩,
        by simp only [step, ht], by simp only [fstep, h1, h2, ht]; rfl, rfl, fun z => ?_⟩
      show update f.T f.p y (f.p - 1 + z) = _
      rw [cell_left q q' L R x y z]
      by_cases hz : z = 1
      · subst hz; simp
      · rw [update_of_ne (by omega), ite_eq_right hz, ← hT, show f.p - 1 + z = f.p + (z + -1) by omega]

theorem rel0_haltsIn (M : TM a b) : ∀ m c f, Rel0 c f → (HaltsIn (step M) m c ↔ HaltsIn (fstep M) m f) := by
  refine haltsIn_iff_of_bisim Rel0 (fun c f r => ?_) (fun c f c' r s => ?_) (fun c f f' r s => ?_)
  · rcases rel0_step M r with ⟨h1, h2⟩ | ⟨c', f', h1, h2, _⟩
    · simp [h1, h2]
    · simp [h1, h2]
  · rcases rel0_step M r with ⟨h1, h2⟩ | ⟨c'', f', h1, h2, h3⟩
    · rw [h1] at s; cases s
    · rw [h1] at s; cases s; exact ⟨f', h2, h3⟩
  · rcases rel0_step M r with ⟨h1, h2⟩ | ⟨c', f'', h1, h2, h3⟩
    · rw [h2] at s; cases s
    · rw [h2] at s; cases s; exact ⟨c', h1, h3⟩

theorem rel0_halts (M : TM a b) {c f} (r : Rel0 c f) : Halts M c ↔ Hal (fstep M) f :=
  exists_congr fun m => rel0_haltsIn M m c f r

theorem rel0_reach (M : TM a b) {t f f'} (h : Reach (fstep M) t f f') {c} (r : Rel0 c f) :
    ∃ c', Reach (step M) t c c' ∧ Rel0 c' f' :=
  reach_of_bisim Rel0 (fun c f f' r s => by
    rcases rel0_step M r with ⟨h1, h2⟩ | ⟨c', f'', h1, h2, h3⟩
    · rw [h2] at s; cases s
    · rw [h2] at s; cases s; exact ⟨c', h1, h3⟩) h c r

end IntermediateMachine.Blocks
