import IntermediateMachine.M16x12.Checks1
import IntermediateMachine.M16x12.Tables2
/-! Closed sets of abstract configurations, checked by the kernel. -/

namespace M16x12.F

def dz : Aut := ⟨3, 30, 18, [(0, 0), (0, 1), (1, 2), (2, 2)], dzL, dzR, dzS⟩
def okz (q s _t _l r : ℕ) : Bool := !(Nat.beq q 8 && Nat.beq s 0 && Nat.beq r 0)
theorem dz_chk : ∀ q, dz.chk okz q = true := by decide +kernel
end M16x12.F
