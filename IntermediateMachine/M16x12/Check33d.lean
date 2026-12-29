import IntermediateMachine.M16x12.Checks33
/-! Kernel check of closed sets, split into several modules to bound the memory use. -/

namespace M16x12.F
theorem A6_q10 : A6.chk (fun q s t _ _ => ok6 q s t) 10 = true := by decide +kernel
theorem A8_q10 : A8.chk (fun q s t l _ => ok8 q s t l) 10 = true := by decide +kernel
theorem A6_q11 : A6.chk (fun q s t _ _ => ok6 q s t) 11 = true := by decide +kernel
theorem A8_q11 : A8.chk (fun q s t l _ => ok8 q s t l) 11 = true := by decide +kernel
theorem A6_q12 : A6.chk (fun q s t _ _ => ok6 q s t) 12 = true := by decide +kernel
theorem A8_q12 : A8.chk (fun q s t l _ => ok8 q s t l) 12 = true := by decide +kernel
theorem A6_q13 : A6.chk (fun q s t _ _ => ok6 q s t) 13 = true := by decide +kernel
theorem A8_q13 : A8.chk (fun q s t l _ => ok8 q s t l) 13 = true := by decide +kernel
theorem A6_q14 : A6.chk (fun q s t _ _ => ok6 q s t) 14 = true := by decide +kernel
theorem A8_q14 : A8.chk (fun q s t l _ => ok8 q s t l) 14 = true := by decide +kernel
theorem A6_q15 : A6.chk (fun q s t _ _ => ok6 q s t) 15 = true := by decide +kernel
theorem A8_q15 : A8.chk (fun q s t l _ => ok8 q s t l) 15 = true := by decide +kernel
end M16x12.F
