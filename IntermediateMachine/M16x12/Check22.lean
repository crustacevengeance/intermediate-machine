import IntermediateMachine.M16x12.Check22a
import IntermediateMachine.M16x12.Check22b
import IntermediateMachine.M16x12.Check22c
import IntermediateMachine.M16x12.Check22d
/-! Kernel check of closed sets, split into several modules to bound the memory use. -/

namespace M16x12.F
theorem A2_chk : ∀ q, A2.chk (fun q s t _ _ => ok2 q s t) q = true
  | ⟨0, _⟩ => A2_q0
  | ⟨1, _⟩ => A2_q1
  | ⟨2, _⟩ => A2_q2
  | ⟨3, _⟩ => A2_q3
  | ⟨4, _⟩ => A2_q4
  | ⟨5, _⟩ => A2_q5
  | ⟨6, _⟩ => A2_q6
  | ⟨7, _⟩ => A2_q7
  | ⟨8, _⟩ => A2_q8
  | ⟨9, _⟩ => A2_q9
  | ⟨10, _⟩ => A2_q10
  | ⟨11, _⟩ => A2_q11
  | ⟨12, _⟩ => A2_q12
  | ⟨13, _⟩ => A2_q13
  | ⟨14, _⟩ => A2_q14
  | ⟨15, _⟩ => A2_q15
  | ⟨n + 16, h⟩ => absurd h (by omega)
end M16x12.F
