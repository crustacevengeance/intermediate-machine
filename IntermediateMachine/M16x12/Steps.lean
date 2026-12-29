import IntermediateMachine.M16x12.Frame
/-! The sorting lemma cut into two statements. -/

namespace M16x12
open IntermediateMachine Mach

def Decide (c : Cfg 16 11) (m : ℕ) : Prop :=
  step M (it M m c) = none ∨ (∃ j < m, it M j c = it M m c) ∨ Drifts (it M m c)

def Overflowing (c : Cfg 16 11) : Prop := c.1 = 14 ∧ c.2.2.1 = 10

def ReachesA : Prop := ∀ c, ∃ m, Decide c m ∨ Overflowing (it M m c)

def AfterA : Prop := ∀ c, Overflowing c → ∃ m, Decide c m ∨ ∃ ρ k J p p', true ∈ ρ ∧ it M m c = startCfg ρ k J p p'

theorem decide_add {c : Cfg 16 11} {m m' : ℕ} (h : Decide (it M m c) m') : Decide c (m' + m) := by
  rcases h with h | ⟨j, hj, h⟩ | h
  · exact .inl (by rw [it_add]; exact h)
  · exact .inr (.inl ⟨j + m, by omega, by rw [it_add, it_add]; exact h⟩)
  · exact .inr (.inr (by rw [it_add]; exact h))

theorem sorting_of (h12 : ReachesA) (h345 : AfterA) : Sorting := by
  intro c
  obtain ⟨m, h | h⟩ := h12 c
  · rcases h with h | h | h
    · exact ⟨m, .inl h⟩
    · exact ⟨m, .inr (.inl h)⟩
    · exact ⟨m, .inr (.inr (.inl h))⟩
  · obtain ⟨m', h' | ⟨ρ, k, J, p, p', hρ, h'⟩⟩ := h345 _ h
    · rcases decide_add h' with h | h | h
      · exact ⟨m' + m, .inl h⟩
      · exact ⟨m' + m, .inr (.inl h)⟩
      · exact ⟨m' + m, .inr (.inr (.inl h))⟩
    · exact ⟨m' + m, .inr (.inr (.inr ⟨ρ, k, J, p, p', hρ, by rw [it_add]; exact h'⟩))⟩
end M16x12
