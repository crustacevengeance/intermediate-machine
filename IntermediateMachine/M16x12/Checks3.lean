import IntermediateMachine.M16x12.Checks1
import IntermediateMachine.M16x12.Tables2
/-! Closed sets of abstract configurations, checked by the kernel. -/

namespace M16x12.F
def ha : Aut := ⟨2, 5, 25, [(0, 0), (0, 1), (1, 1)], haL, haR, haS⟩
def hb : Aut := ⟨2, 5, 25, [(0, 0), (0, 1), (1, 1)], hbL, hbR, hbS⟩
def mv : Aut := ⟨3, 4, 7, [(0, 0), (0, 1), (1, 2), (2, 2)], mvL, mvR, mvS⟩

def okh (q s t l _r : ℕ) : Bool :=
  !(Nat.beq t 0 && ((Nat.beq q 14 && (Nat.beq s 1 || Nat.beq s 5 || Nat.beq s 11)) || (Nat.beq q 12 && Nat.beq s 8))) &&
  !(Nat.beq q 14 && Nat.beq s 0 && Nat.beq l 0) && !(Nat.beq t 0 && (Nat.beq q 14 && Nat.beq s 10 || Nat.beq q 0))
def okw (q s t _l _r : ℕ) : Bool := !(Nat.beq t 1 && (Nat.beq q 14 && Nat.beq s 10))
theorem hb_chk : ∀ q, hb.chk okh q = true := by decide +kernel
theorem mv_chk : ∀ q, mv.chk okw q = true := by decide +kernel
theorem ha_chk : ∀ q, ha.chk okh q = true := by decide +kernel
end M16x12.F
