import IntermediateMachine.M16x12.BorderBridge
import IntermediateMachine.M16x12.RightSide
import IntermediateMachine.M16x12.Measure
/-! `RightSide` stated on configurations. -/

namespace M16x12.F
open IntermediateMachine Mach

def Far (c : Cfg 16 11) : Prop := ∀ b : ℤ, ∃ m, b < pos (fun n => it M n c) m

theorem strip_nil : ∀ L : List (Fin 12), M16x12Half.strip L = [] → ∀ s ∈ L, s = 0 := by
  intro L
  induction L with
  | nil => intro _ s h; cases h
  | cons y L ih =>
    intro h s hs
    have h : M16x12Half.push y (M16x12Half.strip L) = [] := h
    have h1 : y = 0 ∧ M16x12Half.strip L = [] := by
      generalize M16x12Half.strip L = L' at h ⊢
      unfold M16x12Half.push at h
      split at h
      · exact ⟨rfl, rfl⟩
      · cases h
    rcases List.mem_cons.1 hs with rfl | hs
    · exact h1.1
    · exact ih h1.2 s hs
theorem ma_clp {c : Cfg 16 11} (h : M16x12Over.ma c = 0) : ∀ k, clp (c.2.1.getD k 0) := by
  have h0 := strip_nil _ (List.length_eq_zero_iff.1 h)
  have tab : ∀ s : Fin 12, M16x12Over.estR s = true → s = 0 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 11 := by decide
  have hm : ∀ s ∈ c.2.1, clp s := fun s hs => by
    rw [← List.takeWhile_append_dropWhile (p := M16x12Over.estR) (l := c.2.1)] at hs
    rcases List.mem_append.1 hs with k | k
    · exact tab s (List.all_eq_true.1 (List.all_takeWhile) s k)
    · exact .inl (h0 s k)
  intro k
  by_cases hk : k < c.2.1.length
  · rw [List.getD_eq_getElem _ _ hk]; exact hm _ (List.getElem_mem hk)
  · rw [List.getD_eq_default _ _ (by omega)]; exact .inl rfl

theorem cz : ∀ L : List (Fin 12), (∀ k, L.getD k 0 = 0) → L.countP (· != 0) = 0 := by
  intro L h
  rw [List.countP_eq_zero]
  intro s hs
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
  have := h k
  rw [List.getD_eq_getElem _ _ hk] at this
  rw [this]; decide
theorem dw6 : ∀ (L : List (Fin 12)) (j : ℕ), (∀ k, k < j → L.getD k 0 = 6) → (∀ k, j ≤ k → L.getD k 0 = 0) → (L.dropWhile (· == 6)).countP (· != 0) = 0 := by
  intro L
  induction L with
  | nil => intro _ _ _; rfl
  | cons s L ih =>
    intro j h1 h2
    cases j with
    | zero =>
      have : s = 0 := h2 0 (Nat.le_refl _)
      subst this
      exact cz _ (fun k => h2 k (Nat.zero_le _))
    | succ j =>
      have : s = 6 := h1 0 (by omega)
      subst this
      exact ih j (fun k hk => h1 (k + 1) (by omega)) (fun k hk => h2 (k + 1) (by omega))
theorem dw1 : ∀ (L : List (Fin 12)) (n j : ℕ), (∀ k, k < n → L.getD k 0 = 1) → (∀ k, n ≤ k → k < n + j → L.getD k 0 = 6) → (∀ k, n + j ≤ k → L.getD k 0 = 0) →
    ((L.dropWhile (· == 1)).dropWhile (· == 6)).countP (· != 0) = 0 := by
  intro L
  induction L with
  | nil => intro _ _ _ _ _; rfl
  | cons s L ih =>
    intro n j h1 h2 h3
    cases n with
    | zero =>
      have hs : s ≠ 1 := by
        cases j with
        | zero => have : s = 0 := h3 0 (by omega)
                  rw [this]; decide
        | succ j => have : s = 6 := h2 0 (by omega) (by omega)
                    rw [this]; decide
      rw [List.dropWhile_cons_of_neg (by simpa using hs)]
      exact dw6 _ j (fun k hk => h2 k (by omega) (by omega)) (fun k hk => h3 k (by omega))
    | succ n =>
      have : s = 1 := h1 0 (by omega)
      subst this
      exact ih n j (fun k hk => h1 (k + 1) (by omega)) (fun k k1 k2 => h2 (k + 1) (by omega) (by omega)) (fun k hk => h3 (k + 1) (by omega))
theorem sweeping_mr {r : ℕ → Cfg 16 11} {n : ℕ} (h : Sweeping (tape r n) (pos r n)) : M16x12Over.mr (r n) = 0 := by
  obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := h
  have tt : ∀ k : ℕ, (r n).2.2.2.getD k 0 = tape r n (pos r n + 1 + k) := fun k => by
    unfold tape cell
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show (pos r n + 1 + (k : ℤ) - pos r n - 1).toNat = k by omega]
  exact dw1 _ (a - pos r n).toNat (b - a).toNat (fun k hk => by rw [tt]; exact h3 _ (by omega) (by omega))
    (fun k k1 k2 => by rw [tt]; exact h4 _ (by omega) (by omega)) (fun k hk => by rw [tt]; exact h5 _ (by omega))

theorem right_far (c : Cfg 16 11) (hb : M16x12Over.Bad c) (ha : ∀ m, M16x12.Overflowing (it M m c) → M16x12Over.ma (it M m c) = 0) (hU : Far c) :
    ∃ m, M16x12.Overflowing (it M m c) ∧ M16x12Over.mr (it M m c) = 0 := by
  have hr := (M16x12Over.bad_run hb).1
  obtain ⟨T0, p, hB, hO⟩ := border_bad c hb
  have pp := pas_pos hr
  have ov : ∀ n, Ov (fun n => (it M (n + T0) c).1) (fun n => pos (fun n => it M n c) (n + T0)) (fun n => tape (fun n => it M n c) (n + T0)) n → M16x12.Overflowing (it M (n + T0) c) := fun n hn => by
    refine ⟨hn.1, ?_⟩
    have := hn.2; beta_reduce at this; rwa [tape_head] at this
  have g : Bd (fun n => (it M (n + T0) c).1) (fun n => pos (fun n => it M n c) (n + T0)) (fun n => tape (fun n => it M n c) (n + T0)) p := by
    refine ⟨fun n => ?_, fun n => hB.1 _ (by omega), fun n => (hO _ (by omega)).1, fun n => (hO _ (by omega)).2, fun n hn => ?_, fun n => ?_, fun n => finite_tape _ _⟩
    · have := pp (n + T0); unfold StepAt at *; beta_reduce; rw [show n + 1 + T0 = n + T0 + 1 by omega]; exact this
    · exact hB.2 (n + T0) (by omega) (ov n hn)
    · obtain ⟨m, h1, h2, h3⟩ := hb.2.2.2 (n + T0)
      refine ⟨m - T0, by omega, ?_⟩
      unfold Ov; simp only [show m - T0 + T0 = m by omega]
      exact ⟨h2, by rw [tape_head]; exact h3⟩
  obtain ⟨n0, _, o0⟩ := g.i 0
  have hp0 := g.ov n0 o0
  have hl : ∀ x, x < p → clp (tape (fun n => it M n c) (n0 + T0) x) := fun x hx => by
    beta_reduce at hp0
    unfold tape cell
    rw [ite_eq_left (by omega)]
    exact ma_clp (ha _ (ov n0 o0)) _

  have bdd : ∀ N : ℕ, ∃ B : ℤ, ∀ m, m ≤ N → pos (fun n => it M n c) m ≤ B := by
    intro N
    induction N with
    | zero => exact ⟨pos (fun n => it M n c) 0, fun m hm => by rw [show m = 0 by omega]⟩
    | succ N ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨max B (pos (fun n => it M n c) (N + 1)), fun m hm => ?_⟩
      by_cases k : m = N + 1
      · rw [k]; omega
      · have := hB m (by omega); omega
  obtain ⟨n, _, o, _, w⟩ := right_if_far g o0 hl (fun b => by
    obtain ⟨B, hB2⟩ := bdd (n0 + T0)
    obtain ⟨m, hm⟩ := hU (max b B)
    have : n0 + T0 < m := by
      by_cases k : n0 + T0 < m
      · exact k
      · have := hB2 m (by omega); omega
    exact ⟨m - T0, by omega, by beta_reduce; rw [show m - T0 + T0 = m by omega]; omega⟩)
  refine ⟨n + T0, ov n o, sweeping_mr (r := fun n => it M n c) ?_⟩
  have := g.ov n o
  beta_reduce at this
  rw [this]; exact w
end M16x12.F
