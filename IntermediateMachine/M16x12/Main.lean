import IntermediateMachine.M16x12.Lemma2
import IntermediateMachine.M16x12.Conditional
import IntermediateMachine.M16x12.Lemma1
/-! THE THEOREM on the 16 x 12 machine, announced in `M16x12/Table.lean`. -/
namespace IntermediateMachine
open M16x12

/-- The halting problem of the 16 x 12 machine has a Turing degree strictly between `0` and `0'`. -/
theorem machine16x12_intermediate : Intermediate (HaltSet M16x12.M) :=
  (intermediate16_of M16x12Half.followsTable sorting : Statement16x12)

end IntermediateMachine
