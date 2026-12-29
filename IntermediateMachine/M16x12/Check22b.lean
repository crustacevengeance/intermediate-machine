import IntermediateMachine.M16x12.Checks22
/-! Kernel check of closed sets, split into several modules to bound the memory use. -/

namespace M16x12.F
theorem A2_q4 : A2.chk (fun q s t _ _ => ok2 q s t) 4 = true := by decide +kernel
theorem A2_q5 : A2.chk (fun q s t _ _ => ok2 q s t) 5 = true := by decide +kernel
theorem A2_q6 : A2.chk (fun q s t _ _ => ok2 q s t) 6 = true := by decide +kernel
theorem A2_q7 : A2.chk (fun q s t _ _ => ok2 q s t) 7 = true := by decide +kernel
end M16x12.F
