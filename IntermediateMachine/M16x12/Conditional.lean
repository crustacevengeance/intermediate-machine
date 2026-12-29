import IntermediateMachine.M16x12.Frame
import IntermediateMachine.M22x18.Main
/-! The theorem on the 16 x 12 machine, given Lemmas 1 and 2. The set `A` and its degree are those of the 22 x 18 machine. -/

namespace M16x12
open IntermediateMachine
theorem intermediate16_of (h1 : FollowsTable) (h2 : Sorting) : Statement16x12 := table_intermediate h1 h2 (M22x18.degreA_of_univ M22x18.univ)
end M16x12
