import IntermediateMachine.M16x12.Steps
/-! The first steps of the sorting lemma from two statements: no run avoids O, and finitely many writes before an overflow. -/

namespace M16x12
open IntermediateMachine Mach

def Rel (c : Cfg 16 11) : Prop := c.1 = 14 ∧ (c.2.2.1 = 1 ∨ c.2.2.1 = 5 ∨ c.2.2.1 = 11)

def NoO : Prop := ∀ c, ∃ m, Decide c m ∨ Overflowing (it M m c) ∨ Rel (it M (m + 1) c)

def FiniteRaises : Prop := ∀ c, ∃ m0, (∃ m, m ≤ m0 ∧ Overflowing (it M m c)) ∨ ∀ m, m0 ≤ m → ¬ Rel (it M m c)

theorem reachesA_of (h1 : NoO) (h2 : FiniteRaises) : ReachesA := by
  intro c
  obtain ⟨m0, ⟨m, _, h⟩ | h⟩ := h2 c
  · exact ⟨m, .inr h⟩
  · obtain ⟨m, hd | hd | hr⟩ := h1 (it M m0 c)
    · exact ⟨m + m0, .inl (decide_add hd)⟩
    · exact ⟨m + m0, .inr (by rw [it_add]; exact hd)⟩
    · exact absurd (by rw [it_add]; exact hr) (h (m + 1 + m0) (by omega))
end M16x12
