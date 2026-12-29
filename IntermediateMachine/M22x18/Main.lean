import IntermediateMachine.M22x18.Lemma2
import IntermediateMachine.M22x18.Degree
import IntermediateMachine.M22x18.Universality
/-! THE THEOREM on the 22 x 18 machine, announced in `M22x18/Table.lean`. -/
namespace IntermediateMachine
open M22x18

/-- The halting problem of the 22 x 18 machine has a Turing degree strictly between `0` and `0'`. -/
theorem machine22x18_intermediate : Statement22x18 := table_intermediaire'' (degreA_of_univ univ)

end IntermediateMachine
