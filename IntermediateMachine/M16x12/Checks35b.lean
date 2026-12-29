import IntermediateMachine.M16x12.Checks35
/-! Closed sets of abstract configurations, checked by the kernel. -/

namespace M16x12.F
open IntermediateMachine
theorem par0' : ∀ (l : Fin 52) (t : Fin 7), (2 ≤ t.val ∧ t.val ≠ 3) → A2.row 6 6 t.val l.val = 0 := by decide +kernel
theorem par0 (l : Fin 52) : A2.row 6 6 2 l.val = 0 := par0' l 2 (by decide)

theorem parI1 : ∀ (l : Fin 52) (r : Fin 247), A2.mem 8 6 2 l.val r.val = true → r = 229 ∨ r = 230 := by decide +kernel
theorem parI1' : ∀ (l : Fin 52) (t : Fin 7), 3 ≤ t.val → A2.row 8 6 t.val l.val = 0 := by decide +kernel
theorem parI2 : ∀ (t : Fin 7) (s : Fin 12), 2 ≤ t.val → ∀ r : Fin 247, A2.dR t.val s.val r.val = 229 ∨ A2.dR t.val s.val r.val = 230 → s = 3 ∨ s = 4 := by decide +kernel

theorem parI3 : ∀ (q : Fin 16) (s : Fin 12), isAL q.val s.val = true → ¬ (q = 8 ∧ s = 6) → (M q s).elim true (fun e => decide (e.1 ≠ 8)) = true := by decide +kernel
theorem parI4 : M 8 6 = some (8, true, 8) ∧ M 8 3 = some (3, false, 8) ∧ M 8 4 = some (4, false, 8) ∧ M 8 8 = none := by decide +kernel
end M16x12.F
