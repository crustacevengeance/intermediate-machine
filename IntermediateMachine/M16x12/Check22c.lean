import IntermediateMachine.M16x12.Checks22
/-! Kernel check of closed sets, split into several modules to bound the memory use. -/

namespace M16x12.F
theorem A2_q8 : A2.chk (fun q s t _ _ => ok2 q s t) 8 = true := by decide +kernel
theorem A2_q9 : A2.chk (fun q s t _ _ => ok2 q s t) 9 = true := by decide +kernel
theorem A2_q10 : A2.chk (fun q s t _ _ => ok2 q s t) 10 = true := by decide +kernel
theorem A2_q11 : A2.chk (fun q s t _ _ => ok2 q s t) 11 = true := by decide +kernel
end M16x12.F
