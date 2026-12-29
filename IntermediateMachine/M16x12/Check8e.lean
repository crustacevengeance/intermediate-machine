import IntermediateMachine.M16x12.Checks8
/-! Kernel check of closed sets, split into several modules to bound the memory use. -/

namespace M16x12.F
theorem nc_q0 : (bp ncI).chk okc 0 = true := by decide +kernel
theorem nc_q1 : (bp ncI).chk okc 1 = true := by decide +kernel
theorem nc_q2 : (bp ncI).chk okc 2 = true := by decide +kernel
theorem nc_q3 : (bp ncI).chk okc 3 = true := by decide +kernel
theorem nc_q4 : (bp ncI).chk okc 4 = true := by decide +kernel
theorem nc_q5 : (bp ncI).chk okc 5 = true := by decide +kernel
theorem nc_q6 : (bp ncI).chk okc 6 = true := by decide +kernel
theorem nc_q7 : (bp ncI).chk okc 7 = true := by decide +kernel
theorem nc_q8 : (bp ncI).chk okc 8 = true := by decide +kernel
theorem nc_q9 : (bp ncI).chk okc 9 = true := by decide +kernel
theorem nc_q10 : (bp ncI).chk okc 10 = true := by decide +kernel
theorem nc_q11 : (bp ncI).chk okc 11 = true := by decide +kernel
theorem nc_q12 : (bp ncI).chk okc 12 = true := by decide +kernel
theorem nc_q13 : (bp ncI).chk okc 13 = true := by decide +kernel
theorem nc_q14 : (bp ncI).chk okc 14 = true := by decide +kernel
theorem nc_q15 : (bp ncI).chk okc 15 = true := by decide +kernel
end M16x12.F
