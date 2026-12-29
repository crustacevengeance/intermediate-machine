import IntermediateMachine.M16x12.Checks33
/-! Kernel check of closed sets, split into several modules to bound the memory use. -/

namespace M16x12.F
theorem A6_q0 : A6.chk (fun q s t _ _ => ok6 q s t) 0 = true := by decide +kernel
theorem A8_q0 : A8.chk (fun q s t l _ => ok8 q s t l) 0 = true := by decide +kernel
theorem A6_q1 : A6.chk (fun q s t _ _ => ok6 q s t) 1 = true := by decide +kernel
theorem A8_q1 : A8.chk (fun q s t l _ => ok8 q s t l) 1 = true := by decide +kernel
theorem A6_q2 : A6.chk (fun q s t _ _ => ok6 q s t) 2 = true := by decide +kernel
theorem A8_q2 : A8.chk (fun q s t l _ => ok8 q s t l) 2 = true := by decide +kernel
theorem A6_q3 : A6.chk (fun q s t _ _ => ok6 q s t) 3 = true := by decide +kernel
theorem A8_q3 : A8.chk (fun q s t l _ => ok8 q s t l) 3 = true := by decide +kernel
end M16x12.F
