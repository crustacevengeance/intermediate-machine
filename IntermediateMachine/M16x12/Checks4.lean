import IntermediateMachine.M16x12.Checks1
import IntermediateMachine.M16x12.Tables4
/-! Closed sets of abstract configurations, checked by the kernel. -/

namespace M16x12.F

def wv : Aut := ⟨3, 7, 30, [(0, 0), (0, 1), (1, 2), (2, 2)], wvL, wvR, wvS⟩

def zv : Aut := ⟨3, 5, 8, [(0, 0), (0, 1), (1, 2), (2, 2)], zvL, zvR, zvS⟩
def okv (q s t _l _r : ℕ) : Bool := !(Nat.beq t 1 && Nat.beq q 12) && !(Nat.beq q 14 && Nat.beq s 10)
def oky (q s t _l _r : ℕ) : Bool := !(Nat.beq t 1 && (Nat.beq q 9 && Nat.beq s 8)) && !(Nat.beq t 0 && (Nat.beq q 14 && Nat.beq s 10))
theorem zv_chk : ∀ q, zv.chk oky q = true := by decide +kernel
theorem wv_chk : ∀ q, wv.chk okv q = true := by decide +kernel
end M16x12.F
