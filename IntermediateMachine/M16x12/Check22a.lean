import IntermediateMachine.M16x12.Checks22
/-! Kernel check of closed sets, split into several modules to bound the memory use. -/

namespace M16x12.F
theorem A2_q0 : A2.chk (fun q s t _ _ => ok2 q s t) 0 = true := by decide +kernel
theorem A2_q1 : A2.chk (fun q s t _ _ => ok2 q s t) 1 = true := by decide +kernel
theorem A2_q2 : A2.chk (fun q s t _ _ => ok2 q s t) 2 = true := by decide +kernel
theorem A2_q3 : A2.chk (fun q s t _ _ => ok2 q s t) 3 = true := by decide +kernel
end M16x12.F
