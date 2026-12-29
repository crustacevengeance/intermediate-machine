import IntermediateMachine.M16x12.Check33a
import IntermediateMachine.M16x12.Check33b
import IntermediateMachine.M16x12.Check33c
import IntermediateMachine.M16x12.Check33d
/-! Kernel check of closed sets, split into several modules to bound the memory use. -/

namespace M16x12.F
theorem A6_chk : ∀ q, A6.chk (fun q s t _ _ => ok6 q s t) q = true
  | ⟨0, _⟩ => A6_q0
  | ⟨1, _⟩ => A6_q1
  | ⟨2, _⟩ => A6_q2
  | ⟨3, _⟩ => A6_q3
  | ⟨4, _⟩ => A6_q4
  | ⟨5, _⟩ => A6_q5
  | ⟨6, _⟩ => A6_q6
  | ⟨7, _⟩ => A6_q7
  | ⟨8, _⟩ => A6_q8
  | ⟨9, _⟩ => A6_q9
  | ⟨10, _⟩ => A6_q10
  | ⟨11, _⟩ => A6_q11
  | ⟨12, _⟩ => A6_q12
  | ⟨13, _⟩ => A6_q13
  | ⟨14, _⟩ => A6_q14
  | ⟨15, _⟩ => A6_q15
  | ⟨n + 16, h⟩ => absurd h (by omega)
theorem A8_chk : ∀ q, A8.chk (fun q s t l _ => ok8 q s t l) q = true
  | ⟨0, _⟩ => A8_q0
  | ⟨1, _⟩ => A8_q1
  | ⟨2, _⟩ => A8_q2
  | ⟨3, _⟩ => A8_q3
  | ⟨4, _⟩ => A8_q4
  | ⟨5, _⟩ => A8_q5
  | ⟨6, _⟩ => A8_q6
  | ⟨7, _⟩ => A8_q7
  | ⟨8, _⟩ => A8_q8
  | ⟨9, _⟩ => A8_q9
  | ⟨10, _⟩ => A8_q10
  | ⟨11, _⟩ => A8_q11
  | ⟨12, _⟩ => A8_q12
  | ⟨13, _⟩ => A8_q13
  | ⟨14, _⟩ => A8_q14
  | ⟨15, _⟩ => A8_q15
  | ⟨n + 16, h⟩ => absurd h (by omega)
end M16x12.F
