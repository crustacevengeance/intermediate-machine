import IntermediateMachine.M16x12.Facts33
/-! More facts read in the tables. -/

namespace M16x12.F
open IntermediateMachine
theorem kg5 : ∀ r : Fin 27, A7.dR 2 0 r.val < 27 → A7.dR 2 0 r.val = 1 := by decide +kernel
theorem kg6 : ∀ (t : Fin 7) (s : Fin 12) (r : Fin 27), 4 ≤ t.val → A7.dR t.val s.val r.val < 27 → A7.dR t.val s.val r.val = 0 ∧ A6.dR t.val s.val 0 = 0 := by decide +kernel
theorem kg7 : A6.dR 2 0 1 = 1 := by decide +kernel

theorem kz1 : ∀ (q : Fin 16) (s : Fin 12) (l : Fin 81) (t : Fin 7), 2 ≤ t.val → A6.row q.val s.val t.val l.val = 0 ∨ ok6 q.val s.val t.val = false ∨ (M q s).elim true (fun e => decide (e.2.2 ≠ 12)) = true := by decide +kernel
end M16x12.F
