import IntermediateMachine.Machine.Assembly
/-! Elimination rules for an endless run of an arbitrary table: instructions that are used only finitely often are removed,
by finite conditions on the table checked with `decide`. -/

namespace Elim
open IntermediateMachine

variable {a b : ℕ}

def Run (T : TM a b) (r : ℕ → Cfg a b) : Prop := ∀ n, step T (r n) = some (r (n + 1))
def NoLoop (r : ℕ → Cfg a b) : Prop := ∀ i j, i < j → r i ≠ r j

abbrev Al (a b : ℕ) := Fin a → Fin (b + 1) → Bool
def Ev (r : ℕ → Cfg a b) (A : Al a b) : Prop := ∃ n0, ∀ n, n0 ≤ n → A (r n).1 (r n).2.2.1 = true
def kill (A : Al a b) (l : List (Fin a × Fin (b + 1))) : Al a b := fun q s => A q s && !(l.contains (q, s))
def killSt (A : Al a b) (q0 : Fin a) : Al a b := fun q s => A q s && !(decide (q = q0))

def chk (T : TM a b) (A : Al a b) (f : Fin a → Fin (b + 1) → Fin (b + 1) → Bool → Fin a → Bool) : Bool :=
  decide (∀ q s, A q s = true → (match T q s with
    | none => true
    | some (y, m, p) => f q s y m p) = true)

theorem chk_spec {T : TM a b} {A : Al a b} {f} (h : chk T A f = true) {q s y m p} (hA : A q s = true)
    (hT : T q s = some (y, m, p)) : f q s y m p = true := by
  have := of_decide_eq_true h q s hA
  rw [hT] at this; exact this

def mv (y : Fin (b + 1)) (m : Bool) (p : Fin a) (L R : List (Fin (b + 1))) : Cfg a b :=
  bif m then (p, y :: L, R.headD 0, R.tail) else (p, L.tail, L.headD 0, y :: R)

theorem step_mv {T : TM a b} {c d : Cfg a b} (h : step T c = some d) :
    ∃ y m p, T c.1 c.2.2.1 = some (y, m, p) ∧ d = mv y m p c.2.1 c.2.2.2 := by
  unfold step at h
  split at h
  · cases h
  · rename_i y q e; exact ⟨y, true, q, e, (Option.some.inj h).symm⟩
  · rename_i y q e; exact ⟨y, false, q, e, (Option.some.inj h).symm⟩

theorem mv_fst (y : Fin (b + 1)) (m) (p : Fin a) (L R) : (mv y m p L R).1 = p := by cases m <;> rfl

theorem run_mv {T : TM a b} {r} (h : Run T r) (n : ℕ) :
    ∃ y m, T (r n).1 (r n).2.2.1 = some (y, m, (r (n + 1)).1) ∧ r (n + 1) = mv y m (r (n + 1)).1 (r n).2.1 (r n).2.2.2 := by
  obtain ⟨y, m, p, h1, h2⟩ := step_mv (h n)
  have : (r (n + 1)).1 = p := by rw [h2, mv_fst]
  exact ⟨y, m, by rw [this]; exact h1, by rw [this]; exact h2⟩

theorem fin_dec (φ : ℕ → ℕ) (E : ℕ → Prop) : ∀ v n0, φ n0 ≤ v → (∀ n, n0 ≤ n → φ (n + 1) ≤ φ n) →
    (∀ n, n0 ≤ n → E n → φ (n + 1) < φ n) → ∃ n1, n0 ≤ n1 ∧ ∀ n, n1 ≤ n → ¬ E n := by
  intro v
  induction v with
  | zero =>
    intro n0 hv h1 h2
    refine ⟨n0, le_refl _, fun n hn hE => ?_⟩
    have : φ n ≤ φ n0 := by
      induction n, hn using Nat.le_induction with
      | base => exact le_refl _
      | succ k hk ih => exact (h1 k hk).trans (Nat.le_of_not_lt fun h => by
          have hm : ∀ j, n0 ≤ j → φ j ≤ φ n0 := fun j hj => by
            induction j, hj using Nat.le_induction with
            | base => exact le_refl _
            | succ i hi ih' => exact (h1 i hi).trans ih'
          exact absurd (hm k hk) (by omega))
    have := h2 n hn hE
    omega
  | succ v ih =>
    intro n0 hv h1 h2
    by_cases hE : ∃ n, n0 ≤ n ∧ E n
    · obtain ⟨n, hn, hE⟩ := hE
      have hm : ∀ j, n0 ≤ j → φ j ≤ φ n0 := fun j hj => by
        induction j, hj using Nat.le_induction with
        | base => exact le_refl _
        | succ i hi ih' => exact (h1 i hi).trans ih'
      have h3 := h2 n hn hE
      have h4 := hm n hn
      obtain ⟨n1, h5, h6⟩ := ih (n + 1) (by omega) (fun k hk => h1 k (by omega)) (fun k hk => h2 k (by omega))
      exact ⟨n1, by omega, h6⟩
    · exact ⟨n0, le_refl _, fun n hn h => hE ⟨n, hn, h⟩⟩

def cnt (f : Fin (b + 1) → ℕ) : List (Fin (b + 1)) → ℕ
  | [] => 0
  | x :: L => f x + cnt f L
def tot (f : Fin (b + 1) → ℕ) (c : Cfg a b) : ℕ := cnt f c.2.1 + f c.2.2.1 + cnt f c.2.2.2

theorem cnt_pop (f : Fin (b + 1) → ℕ) (L) (h : f 0 = 0 ∨ L ≠ []) : f (L.headD 0) + cnt f L.tail = cnt f L := by
  cases L with
  | nil => rcases h with h | h
           · simp [cnt, h]
           · exact absurd rfl h
  | cons => rfl

theorem tot_mv (f : Fin (b + 1) → ℕ) (y m) (p : Fin a) (L R) (hL : f 0 = 0 ∨ (m = false → L ≠ [])) (hR : f 0 = 0 ∨ (m = true → R ≠ [])) :
    tot f (mv y m p L R) = cnt f L + f y + cnt f R := by
  cases m with
  | true =>
    have := cnt_pop f R (hR.imp id fun h => h rfl)
    simp only [mv, tot, Bool.cond_true, cnt]; omega
  | false =>
    have := cnt_pop f L (hL.imp id fun h => h rfl)
    simp only [mv, tot, Bool.cond_false, cnt]; omega

def Confined (T : TM a b) (r : ℕ → Cfg a b) : Prop := ∃ n0, ∀ n, n0 ≤ n → ∀ y m p, T (r n).1 (r n).2.2.1 = some (y, m, p) →
  (m = false → (r n).2.1 ≠ []) ∧ (m = true → (r n).2.2.2 ≠ [])

theorem weight {T : TM a b} {r} (hr : Run T r) {A : Al a b} (hA : Ev r A) (f : Fin (b + 1) → ℕ) (l)
    (h0 : f 0 = 0 ∨ Confined T r)
    (h : chk T A (fun q s y _ _ => decide (f y ≤ f s) && (!(l.contains (q, s)) || decide (f y < f s))) = true) : Ev r (kill A l) := by
  obtain ⟨n0, hA⟩ := hA
  obtain ⟨nb, hb⟩ : ∃ nb, f 0 = 0 ∨ ∀ n, nb ≤ n → ∀ y m p, T (r n).1 (r n).2.2.1 = some (y, m, p) →
      (m = false → (r n).2.1 ≠ []) ∧ (m = true → (r n).2.2.2 ≠ []) := by
    rcases h0 with h0 | ⟨nb, h0⟩
    · exact ⟨0, .inl h0⟩
    · exact ⟨nb, .inr h0⟩
  have key : ∀ n, max n0 nb ≤ n → tot f (r (n + 1)) ≤ tot f (r n) ∧
      (l.contains ((r n).1, (r n).2.2.1) = true → tot f (r (n + 1)) < tot f (r n)) := by
    intro n hn
    obtain ⟨y, m, h1, h2⟩ := run_mv hr n
    have h3 := chk_spec h (hA n (by omega)) h1
    have h4 : tot f (r (n + 1)) = cnt f (r n).2.1 + f y + cnt f (r n).2.2.2 := by
      rw [h2]; exact tot_mv f y m _ _ _ (hb.imp id fun h => (h n (by omega) _ _ _ h1).1) (hb.imp id fun h => (h n (by omega) _ _ _ h1).2)
    rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h3
    rw [h4]; unfold tot
    refine ⟨by omega, fun hl => ?_⟩
    rcases h3.2 with h5 | h5
    · rw [hl] at h5; cases h5
    · omega
  obtain ⟨n1, h1, h2⟩ := fin_dec (fun n => tot f (r n)) (fun n => l.contains ((r n).1, (r n).2.2.1) = true) _ (max n0 nb) (le_refl _)
    (fun n hn => (key n hn).1) (fun n hn => (key n hn).2)
  refine ⟨n1, fun n hn => ?_⟩
  have := h2 n hn
  simp only [kill, hA n (by omega), Bool.true_and]
  simpa using this

theorem dirR {T : TM a b} {r} (hr : Run T r) {n0} (h : ∀ n, n0 ≤ n → (r n).2.2.1 ≠ 0 ∧ ∃ y p, T (r n).1 (r n).2.2.1 = some (y, true, p)) : False := by
  have key : ∀ l n, n0 ≤ n → (r n).2.2.2.length ≤ l → False := by
    intro l
    induction l with
    | zero =>
      intro n hn hl
      obtain ⟨y, p, h1⟩ := (h n hn).2
      obtain ⟨y', m, h2, h3⟩ := run_mv hr n
      rw [h1] at h2; cases h2
      apply (h (n + 1) (by omega)).1
      rw [h3, List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)]; rfl
    | succ l ih =>
      intro n hn hl
      obtain ⟨y, p, h1⟩ := (h n hn).2
      obtain ⟨y', m, h2, h3⟩ := run_mv hr n
      rw [h1] at h2; cases h2
      refine ih (n + 1) (by omega) ?_
      rw [h3]; simp only [mv, Bool.cond_true, List.length_tail]; omega
  exact key _ n0 (le_refl _) (le_refl _)

theorem dirL {T : TM a b} {r} (hr : Run T r) {n0} (h : ∀ n, n0 ≤ n → (r n).2.2.1 ≠ 0 ∧ ∃ y p, T (r n).1 (r n).2.2.1 = some (y, false, p)) : False := by
  have key : ∀ l n, n0 ≤ n → (r n).2.1.length ≤ l → False := by
    intro l
    induction l with
    | zero =>
      intro n hn hl
      obtain ⟨y, p, h1⟩ := (h n hn).2
      obtain ⟨y', m, h2, h3⟩ := run_mv hr n
      rw [h1] at h2; cases h2
      apply (h (n + 1) (by omega)).1
      rw [h3, List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)]; rfl
    | succ l ih =>
      intro n hn hl
      obtain ⟨y, p, h1⟩ := (h n hn).2
      obtain ⟨y', m, h2, h3⟩ := run_mv hr n
      rw [h1] at h2; cases h2
      refine ih (n + 1) (by omega) ?_
      rw [h3]; simp only [mv, Bool.cond_false, List.length_tail]; omega
  exact key _ n0 (le_refl _) (le_refl _)

theorem bounceRL {T : TM a b} {r} (hr : Run T r) {n} (h1 : T (r n).1 (r n).2.2.1 = some ((r n).2.2.1, true, (r n).1))
    (h2 : T (r (n + 1)).1 (r (n + 1)).2.2.1 = some ((r (n + 1)).2.2.1, false, (r (n + 1)).1)) (h0 : (r (n + 1)).2.2.1 ≠ 0) : r n = r (n + 2) := by
  obtain ⟨y, m, e1, e2⟩ := run_mv hr n
  obtain ⟨y', m', e3, e4⟩ := run_mv hr (n + 1)
  rw [h1] at e1; rw [h2] at e3
  simp only [Option.some.injEq, Prod.mk.injEq] at e1 e3
  obtain ⟨rfl, rfl, e1⟩ := e1
  obtain ⟨rfl, rfl, e3⟩ := e3
  rw [e4, ← e3, ← e1]
  rw [e2] at h0 ⊢
  generalize r n = c at *
  obtain ⟨q, L, s, R⟩ := c
  cases R with
  | nil => exact absurd rfl h0
  | cons x R => rfl
theorem bounceLR {T : TM a b} {r} (hr : Run T r) {n} (h1 : T (r n).1 (r n).2.2.1 = some ((r n).2.2.1, false, (r n).1))
    (h2 : T (r (n + 1)).1 (r (n + 1)).2.2.1 = some ((r (n + 1)).2.2.1, true, (r (n + 1)).1)) (h0 : (r (n + 1)).2.2.1 ≠ 0) : r n = r (n + 2) := by
  obtain ⟨y, m, e1, e2⟩ := run_mv hr n
  obtain ⟨y', m', e3, e4⟩ := run_mv hr (n + 1)
  rw [h1] at e1; rw [h2] at e3
  simp only [Option.some.injEq, Prod.mk.injEq] at e1 e3
  obtain ⟨rfl, rfl, e1⟩ := e1
  obtain ⟨rfl, rfl, e3⟩ := e3
  rw [e4, ← e3, ← e1]
  rw [e2] at h0 ⊢
  generalize r n = c at *
  obtain ⟨q, L, s, R⟩ := c
  cases L with
  | nil => exact absurd rfl h0
  | cons x L => rfl

def bal (T : TM a b) (A : Al a b) (q : Fin a) : Bool :=
  chk T A (fun q' s _ m p => !(decide (q' = q)) || !(decide (p = q)) || (!(decide (s = 0)) && m)) ||
  chk T A (fun q' s _ m p => !(decide (q' = q)) || !(decide (p = q)) || (!(decide (s = 0)) && !m)) ||
  chk T A (fun q' s y _ p => !(decide (q' = q)) || !(decide (p = q)) || (!(decide (s = 0)) && decide (y = s)))

theorem sortOut {T : TM a b} {r} (hr : Run T r) (hn : NoLoop r) {A : Al a b} {n0} (hA : ∀ n, n0 ≤ n → A (r n).1 (r n).2.2.1 = true)
    {q} (h : bal T A q = true) : ∀ n, n0 ≤ n → ∃ k, n ≤ k ∧ (r k).1 ≠ q := by
  intro n hn0
  by_contra hc
  push Not at hc
  unfold bal at h
  rw [Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · refine dirR hr (n0 := n) fun k hk => ?_
    obtain ⟨y, m, h1, -⟩ := run_mv hr k
    have h2 := chk_spec h (hA k (by omega)) h1
    simp only [hc k hk, hc (k + 1) (by omega), decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h2
    obtain ⟨h2, rfl⟩ := h2
    exact ⟨h2, y, _, h1⟩
  · refine dirL hr (n0 := n) fun k hk => ?_
    obtain ⟨y, m, h1, -⟩ := run_mv hr k
    have h2 := chk_spec h (hA k (by omega)) h1
    simp only [hc k hk, hc (k + 1) (by omega), decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h2
    obtain ⟨h2, rfl⟩ := h2
    exact ⟨h2, y, _, h1⟩
  · have key : ∀ k, n ≤ k → (r k).2.2.1 ≠ 0 ∧ ∃ m, T (r k).1 (r k).2.2.1 = some ((r k).2.2.1, m, (r k).1) := by
      intro k hk
      obtain ⟨y, m, h1, -⟩ := run_mv hr k
      have h2 := chk_spec h (hA k (by omega)) h1
      simp only [hc k hk, hc (k + 1) (by omega), decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h2
      obtain ⟨h2, rfl⟩ := h2
      rw [hc (k + 1) (by omega), ← hc k hk] at h1
      exact ⟨h2, m, h1⟩
    obtain ⟨-, m, hm⟩ := key n (le_refl _)
    have cst : ∀ k, n ≤ k → T (r k).1 (r k).2.2.1 = some ((r k).2.2.1, m, (r k).1) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact hm
      | succ k hk ih =>
        obtain ⟨h0, m', hm'⟩ := key (k + 1) (by omega)
        cases m <;> cases m'
        · exact hm'
        · exact absurd (bounceLR hr ih hm' h0) (hn _ _ (by omega))
        · exact absurd (bounceRL hr ih hm' h0) (hn _ _ (by omega))
        · exact hm'
    cases m
    · exact dirL hr (n0 := n) fun k hk => ⟨(key k hk).1, _, _, cst k hk⟩
    · exact dirR hr (n0 := n) fun k hk => ⟨(key k hk).1, _, _, cst k hk⟩

theorem status {T : TM a b} {r} (hr : Run T r) (hn : NoLoop r) {A : Al a b} (hA : Ev r A) (q : Fin a) (h : bal T A q = true)
    (h' : (chk T A (fun q' _ _ _ p => !(decide (q' = q)) || decide (p = q)) ||
      chk T A (fun q' _ _ _ p => decide (q' = q) || !(decide (p = q)))) = true) : Ev r (killSt A q) := by
  obtain ⟨n0, hA⟩ := hA
  have so := sortOut hr hn hA h
  rw [Bool.or_eq_true] at h'
  rcases h' with h' | h'
  · refine ⟨n0, fun n hn' => ?_⟩
    have : (r n).1 ≠ q := by
      intro hq
      obtain ⟨k, hk, hk'⟩ := so n hn'
      apply hk'
      induction k, hk using Nat.le_induction with
      | base => exact hq
      | succ k hk ih =>
        by_cases e : (r k).1 = q
        · obtain ⟨y, m, h1, -⟩ := run_mv hr k
          have := chk_spec h' (hA k (by omega)) h1
          simpa [e] using this
        · exact absurd e (by intro e'; exact e' (ih e))
    simp [killSt, hA n hn', this]
  · obtain ⟨k0, hk0, hk'⟩ := so n0 (le_refl _)
    refine ⟨k0, fun n hn' => ?_⟩
    have : (r n).1 ≠ q := by
      induction n, hn' using Nat.le_induction with
      | base => exact hk'
      | succ k hk ih =>
        obtain ⟨y, m, h1, -⟩ := run_mv hr k
        have := chk_spec h' (hA k (by omega)) h1
        simpa [ih] using this
    simp [killSt, hA n (by omega), this]

theorem deadEnd {T : TM a b} {r} (hr : Run T r) {A : Al a b} (hA : Ev r A) (l)
    (h : chk T A (fun q s _ _ p => !(l.contains (q, s)) || decide (∀ x, A p x = false)) = true) : Ev r (kill A l) := by
  obtain ⟨n0, hA⟩ := hA
  refine ⟨n0, fun n hn => ?_⟩
  obtain ⟨y, m, h1, -⟩ := run_mv hr n
  have h2 := chk_spec h (hA n hn) h1
  have h3 := hA (n + 1) (by omega)
  rw [Bool.or_eq_true, decide_eq_true_eq] at h2
  rcases h2 with h2 | h2
  · simp only [kill, hA n hn, h2, Bool.and_self]
  · rw [h2] at h3; cases h3

theorem borderL {T : TM a b} {r} (hr : Run T r) {A : Al a b} {n0} (hA : ∀ n, n0 ≤ n → A (r n).1 (r n).2.2.1 = true)
    (h : chk T A (fun _ _ _ m p => m || !(A p 0) || (match T p 0 with | some (_, false, p') => !(A p' 0) | _ => false)) = true) :
    ∀ n, n0 ≤ n → ∀ y p, T (r n).1 (r n).2.2.1 = some (y, false, p) → (r n).2.1 ≠ [] := by
  intro n hn y p h1 hL
  have h2 := chk_spec h (hA n hn) h1
  obtain ⟨y', m, h3, h4⟩ := run_mv hr n
  rw [h1] at h3
  simp only [Option.some.injEq, Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl, h3⟩ := h3
  rw [hL, ← h3] at h4
  have h5 := hA (n + 1) (by omega)
  obtain ⟨y2, m2, h6, h7⟩ := run_mv hr (n + 1)
  have h8 := hA (n + 1 + 1) (by omega)
  rw [h7] at h8
  rw [h4] at h5 h6 h8
  simp only [mv, Bool.cond_false, List.headD_nil, List.tail_nil] at h5 h6 h8
  simp only [h5, h6, Bool.false_or, Bool.not_true] at h2
  cases m2
  · simp only [Bool.cond_false, List.headD_nil] at h8
    simp [h8] at h2
  · simp at h2
theorem borderR {T : TM a b} {r} (hr : Run T r) {A : Al a b} {n0} (hA : ∀ n, n0 ≤ n → A (r n).1 (r n).2.2.1 = true)
    (h : chk T A (fun _ _ _ m p => !m || !(A p 0)) = true) :
    ∀ n, n0 ≤ n → ∀ y p, T (r n).1 (r n).2.2.1 = some (y, true, p) → (r n).2.2.2 ≠ [] := by
  intro n hn y p h1 hL
  have h2 := chk_spec h (hA n hn) h1
  obtain ⟨y', m, h3, h4⟩ := run_mv hr n
  rw [h1] at h3
  simp only [Option.some.injEq, Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl, h3⟩ := h3
  rw [hL, ← h3] at h4
  have h5 := hA (n + 1) (by omega)
  rw [h4] at h5
  simp only [mv, Bool.cond_true, List.headD_nil] at h5
  simp [h5] at h2

section BlankSide
variable (d : Fin (b + 1))
def bR : List (Fin (b + 1)) → ℕ
  | [] => 0
  | x :: R => (if x = 0 ∧ d ∈ R then 1 else 0) + bR R
def bL (h : Bool) : List (Fin (b + 1)) → ℕ
  | [] => 0
  | x :: L => (if x = 0 ∧ h = true then 1 else 0) + bL (h || decide (x = d)) L
def bC (L R : List (Fin (b + 1))) : ℕ := bL d (decide (d ∈ R)) L + bR d R
def beta (c : Cfg a b) : ℕ := bC d c.2.1 (c.2.2.1 :: c.2.2.2)

theorem bC_shift (x : Fin (b + 1)) (L R) : bC d (x :: L) R = bC d L (x :: R) := by
  have e : (decide (d ∈ R) || decide (x = d)) = decide (d ∈ x :: R) := by
    rw [← Bool.decide_or]; exact decide_eq_decide.2 (by rw [List.mem_cons, eq_comm (a := d)]; tauto)
  unfold bC
  simp only [bL, bR, e, decide_eq_true_eq]; omega

theorem bC_nil (hd : d ≠ 0) (L) : bC d L [0] = bC d L [] := by
  have e : decide (d ∈ [(0 : Fin (b + 1))]) = decide (d ∈ ([] : List (Fin (b + 1)))) := decide_eq_decide.2 (by simp [hd])
  unfold bC
  rw [e]; simp [bR]

theorem beta_mv (y m) (p : Fin a) (L R) (hd : d ≠ 0) (hL : m = false → L ≠ []) :
    beta d (mv y m p L R) = bC d L (y :: R) := by
  cases m with
  | true =>
    cases R with
    | nil => show bC d (y :: L) [0] = _
             rw [bC_nil d hd, bC_shift]
    | cons x R => exact bC_shift d y L (x :: R)
  | false =>
    cases L with
    | nil => exact absurd rfl (hL rfl)
    | cons x L => exact (bC_shift d x L (y :: R)).symm

theorem blanks {T : TM a b} {r} (hr : Run T r) {A : Al a b} {n0} (hA : ∀ n, n0 ≤ n → A (r n).1 (r n).2.2.1 = true) (hd : d ≠ 0)
    (hL : ∀ n, n0 ≤ n → ∀ y p, T (r n).1 (r n).2.2.1 = some (y, false, p) → (r n).2.1 ≠ [])
    (h : chk T A (fun _ s y _ _ => (!(decide (y = 0)) || decide (s = 0)) && (decide (y = d) == decide (s = d))) = true) :
    ∃ n1, n0 ≤ n1 ∧ ∀ n, n1 ≤ n → ¬ ((r n).2.2.1 = 0 ∧ d ∈ (r n).2.2.2 ∧ ∀ m p, T (r n).1 0 ≠ some (0, m, p)) := by
  have key : ∀ n, n0 ≤ n → ∃ y m p, T (r n).1 (r n).2.2.1 = some (y, m, p) ∧ (y = 0 → (r n).2.2.1 = 0) ∧
      beta d (r n) + (if y = 0 ∧ d ∈ (r n).2.2.2 then 1 else 0) = beta d (r (n + 1)) + (if (r n).2.2.1 = 0 ∧ d ∈ (r n).2.2.2 then 1 else 0) := by
    intro n hn
    obtain ⟨y, m, h1, h2⟩ := run_mv hr n
    have h3 := chk_spec h (hA n hn) h1
    rw [Bool.and_eq_true, beq_iff_eq, decide_eq_decide] at h3
    obtain ⟨h3, h4⟩ := h3
    refine ⟨y, m, _, h1, by simpa [or_iff_not_imp_left] using h3, ?_⟩
    rw [h2, beta_mv d y m _ _ _ hd (by rintro rfl; exact hL n hn _ _ h1)]
    have e : decide (d ∈ (r n).2.2.1 :: (r n).2.2.2) = decide (d ∈ y :: (r n).2.2.2) := decide_eq_decide.2 (by
      simp only [List.mem_cons, eq_comm (a := d), h4])
    unfold beta bC
    rw [e]
    simp only [bR]; omega
  refine fin_dec (fun n => beta d (r n)) _ _ n0 (le_refl _) (fun n hn => ?_) (fun n hn hE => ?_)
  · obtain ⟨y, m, p, h1, h2, h3⟩ := key n hn
    show beta d (r (n + 1)) ≤ beta d (r n)
    by_cases hy : y = 0
    · simp only [hy, h2 hy] at h3; omega
    · simp only [hy, false_and, ite_false] at h3; omega
  · obtain ⟨y, m, p, h1, h2, h3⟩ := key n hn
    show beta d (r (n + 1)) < beta d (r n)
    have hy : y ≠ 0 := by rintro rfl; rw [hE.1] at h1; exact hE.2.2 _ _ h1
    simp only [hy, false_and, ite_false, hE.1, hE.2.1, and_self, ite_true] at h3; omega
end BlankSide
end Elim
