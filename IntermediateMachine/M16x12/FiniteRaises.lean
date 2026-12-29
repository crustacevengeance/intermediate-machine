import IntermediateMachine.M16x12.Zones
import IntermediateMachine.M16x12.WithoutO
/-! Finitely many writes before an overflow, from any configuration. -/

namespace M16x12
open IntermediateMachine Mach

theorem finiteRaises : FiniteRaises := by
  intro c
  apply Classical.byContradiction
  intro hc
  have nd : ∀ m, ¬ Overflowing (it M m c) := fun m h => hc ⟨m, .inl ⟨m, Nat.le_refl _, h⟩⟩
  have inf : ∀ n, ∃ m, n ≤ m ∧ Rel (it M m c) := by
    intro n
    apply Classical.byContradiction
    intro h
    exact hc ⟨n, .inr fun m hm hr => h ⟨m, hm, hr⟩⟩

  have hr : ∀ n, step M (it M n c) = some (it M (n + 1) c) := by
    intro n
    rw [it_succ]
    cases h : step M (it M n c) with
    | some d => rfl
    | none =>
      exfalso
      have cst : ∀ k, it M (n + k) c = it M n c := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => rw [← Nat.add_assoc, it_succ, ih, h]; rfl
      obtain ⟨m, hm, h1, h2⟩ := inf n
      have e := cst (m - n)
      rw [show n + (m - n) = m by omega] at e
      rw [e] at h1 h2
      unfold step at h
      rw [h1] at h
      rcases h2 with h2 | h2 | h2 <;> rw [h2] at h <;> cases h
  obtain ⟨h, t, hp, ht, hf⟩ := F.traceOf hr
  have hd : ∀ n, (it M n c).1 = 14 → t n (h n) ≠ 10 := fun n h1 h2 => nd n ⟨h1, by rw [← ht]; exact h2⟩
  have hi : ∀ n, ∃ m, n ≤ m ∧ F.rel (it M m c).1.val (t m (h m)).val = true := by
    intro n
    obtain ⟨m, h1, h2⟩ := inf n
    exact ⟨m, h1, (F.rel_iff _ _).2 (by rw [ht]; exact h2)⟩

  obtain ⟨n0, _, h0⟩ := inf 0
  have tab : ∀ (q : Fin 16) (s : Fin 12), q ≠ 0 → ¬ (q = 14 ∧ s = 10) → ∀ y m p, M q s = some (y, m, p) → p ≠ 0 := by decide +kernel
  have ha : ∀ k, (it M (k + n0) c).1 ≠ 0 := by
    intro k
    induction k with
    | zero => rw [Nat.zero_add, h0.1]; decide
    | succ k ih =>
      obtain ⟨y, m, e, _, _⟩ := hp (k + n0)
      rw [show k + 1 + n0 = k + n0 + 1 by omega]
      exact tab _ _ ih (fun h => hd _ h.1 h.2) _ _ _ e
  refine F.contra (q := fun n => (it M (n + n0) c).1) (h := fun n => h (n + n0)) (t := fun n => t (n + n0)) ⟨fun n => ?_, ha, fun n => hd _, fun n => ?_, fun n => hf _⟩
  · have := hp (n + n0); unfold F.StepAt at *; beta_reduce; rw [show n + 1 + n0 = n + n0 + 1 by omega]; exact this
  · obtain ⟨m, h1, h2⟩ := hi (n + n0)
    exact ⟨m - n0, by omega, by simp only [show m - n0 + n0 = m by omega]; exact h2⟩

theorem reachesA : ReachesA := reachesA_of_finiteRaises finiteRaises
end M16x12
