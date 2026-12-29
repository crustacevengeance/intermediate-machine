import IntermediateMachine.M20x18.Reductions
import IntermediateMachine.M22x18.Main
/-! THE THEOREM on the 20 x 18 machine with a periodic background, announced in `M20x18/Table.lean`. -/
namespace IntermediateMachine
open M22x18

/-- The halting problem of the 20 x 18 machine, on all finite changes of its periodic background, has a degree strictly between `0` and `0'`. -/
theorem machine20x18_periodic_intermediate : M20x18.Statement20x18 := weak_of_degreA (degreA_of_univ univ)

end IntermediateMachine
