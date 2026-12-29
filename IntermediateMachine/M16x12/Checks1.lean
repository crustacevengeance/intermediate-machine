import IntermediateMachine.M16x12.RunBase
import IntermediateMachine.M16x12.Tables1
/-! Closed sets of abstract configurations, checked by the kernel. -/

namespace M16x12.F

def dr : Aut := ⟨3, 24, 18, [(0, 0), (0, 1), (1, 2), (2, 2)], drL, drR, drS⟩

def ga : Aut := ⟨2, 5, 25, [(0, 0), (0, 1), (1, 1)], gaL, gaR, gaS⟩

def gb : Aut := ⟨2, 5, 25, [(0, 0), (0, 1), (1, 1)], gbL, gbR, gbS⟩

def mu : Aut := ⟨3, 4, 7, [(0, 0), (0, 1), (1, 2), (2, 2)], muL, muR, muS⟩

def okd (q s _t _l r : ℕ) : Bool := !(Nat.beq q 8 && Nat.beq s 0 && Nat.beq r 0) && !(Nat.beq q 14 && Nat.beq s 10)
def okg (q s t l _r : ℕ) : Bool :=
  !(Nat.beq t 0 && ((Nat.beq q 14 && (Nat.beq s 1 || Nat.beq s 5 || Nat.beq s 11)) || (Nat.beq q 12 && Nat.beq s 8))) &&
  !(Nat.beq q 14 && Nat.beq s 0 && Nat.beq l 0) && !(Nat.beq q 14 && Nat.beq s 10)
def okm (q s _t _l _r : ℕ) : Bool := !(Nat.beq q 14 && Nat.beq s 10)

theorem gb_chk : ∀ q, gb.chk okg q = true := by decide +kernel
theorem mu_chk : ∀ q, mu.chk okm q = true := by decide +kernel
theorem ga_chk : ∀ q, ga.chk okg q = true := by decide +kernel
theorem dr_chk : ∀ q, dr.chk okd q = true := by decide +kernel
end M16x12.F
