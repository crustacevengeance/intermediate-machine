import IntermediateMachine.M16x12.Checks22
/-! Kernel check of closed sets, split into several modules to bound the memory use. -/

namespace M16x12.F
theorem A2_q12 : A2.chk (fun q s t _ _ => ok2 q s t) 12 = true := by decide +kernel
theorem A2_q13 : A2.chk (fun q s t _ _ => ok2 q s t) 13 = true := by decide +kernel
theorem A2_q14 : A2.chk (fun q s t _ _ => ok2 q s t) 14 = true := by decide +kernel
theorem A2_q15 : A2.chk (fun q s t _ _ => ok2 q s t) 15 = true := by decide +kernel
end M16x12.F
