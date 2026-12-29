import IntermediateMachine.M16x12.Checks33
/-! Kernel check of closed sets, split into several modules to bound the memory use. -/

namespace M16x12.F
theorem A6_q7 : A6.chk (fun q s t _ _ => ok6 q s t) 7 = true := by decide +kernel
theorem A8_q7 : A8.chk (fun q s t l _ => ok8 q s t l) 7 = true := by decide +kernel
theorem A6_q8 : A6.chk (fun q s t _ _ => ok6 q s t) 8 = true := by decide +kernel
theorem A8_q8 : A8.chk (fun q s t l _ => ok8 q s t l) 8 = true := by decide +kernel
theorem A6_q9 : A6.chk (fun q s t _ _ => ok6 q s t) 9 = true := by decide +kernel
theorem A8_q9 : A8.chk (fun q s t l _ => ok8 q s t l) 9 = true := by decide +kernel
end M16x12.F
