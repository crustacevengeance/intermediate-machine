import IntermediateMachine.FewSymbols.M187x2
import IntermediateMachine.FewSymbols.M134x3
import IntermediateMachine.FewSymbols.M77x4
import IntermediateMachine.M16x12.Main
/-! # Machines with 2, 3 and 4 symbols

The halting problem of each machine, on all finite configurations, has intermediate degree. The definitions are those of
`Statement`. The proof goes through the 16 x 12 machine and the general theorem on block codes (`Blocks/Transfer`). -/
namespace IntermediateMachine

/-- 187 states, 2 symbols. -/
theorem machine187x2_intermediate : Intermediate (HaltSet M187x2.N) :=
  M187x2.intermediate_of_16x12 machine16x12_intermediate

/-- 134 states, 3 symbols. -/
theorem machine134x3_intermediate : Intermediate (HaltSet M134x3.N) :=
  M134x3.intermediate_of_16x12 machine16x12_intermediate

/-- 77 states, 4 symbols. -/
theorem machine77x4_intermediate : Intermediate (HaltSet M77x4.N) :=
  M77x4.intermediate_of_16x12 machine16x12_intermediate

end IntermediateMachine
