import IntermediateMachine.M16x12.Checks33
/-! Kernel check of closed sets, split into several modules to bound the memory use. -/

namespace M16x12.F
theorem A6_q4 : A6.chk (fun q s t _ _ => ok6 q s t) 4 = true := by decide +kernel
theorem A8_q4 : A8.chk (fun q s t l _ => ok8 q s t l) 4 = true := by decide +kernel
theorem A6_q5 : A6.chk (fun q s t _ _ => ok6 q s t) 5 = true := by decide +kernel
theorem A8_q5 : A8.chk (fun q s t l _ => ok8 q s t l) 5 = true := by decide +kernel
theorem A6_q6 : A6.chk (fun q s t _ _ => ok6 q s t) 6 = true := by decide +kernel
theorem A8_q6 : A8.chk (fun q s t l _ => ok8 q s t l) 6 = true := by decide +kernel
end M16x12.F
