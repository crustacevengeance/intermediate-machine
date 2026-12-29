import IntermediateMachine.M22x18.Term.Main
import IntermediateMachine.M22x18.Frame
/-! The theorem on the term, stated with the set `M22x18.ASet` of the degree theorem. -/
namespace M22x18.Term
open A3.Term

/-- `mainTerm` applied to `0^n 1 0^k` has a weak head normal form iff the code of `(n, k+1)` is in `ASet`. -/
theorem mainTerm_computes_ASet (n k : ℕ) :
    HasWHNF (.app mainTerm (listTerm (inputPair n k))) ↔ Nat.pair n (k + 1) ∈ M22x18.ASet :=
  mainTerm_computes_set n k
end M22x18.Term
