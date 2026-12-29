import IntermediateMachine.M16x12.RunBase2
import IntermediateMachine.M16x12.Checks1
import IntermediateMachine.M16x12.Tables8
/-! Closed sets of abstract configurations, checked by the kernel. -/

namespace M16x12.F

def bpIdx (I q s : ℕ) : ℕ := (I >>> (bpB * ((q * 12 + s) * (5 * bpNL)))) &&& (2 ^ (bpB * (5 * bpNL)) - 1)
def bpRow (I : ℕ) (q s t l : ℕ) : ℕ :=
  (bpU >>> (bpNR * ((bpIdx I q s >>> (bpB * (t * bpNL + l))) &&& (2 ^ bpB - 1)))) &&& (2 ^ bpNR - 1)
def bp (I : ℕ) : AutR := ⟨5, bpNL, bpNR, [(0, 0), (0, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 4), (4, 4)], bpL, bpR, bpiL, bpiR, bpRow I⟩
def elt (l : List ℕ) (x : ℕ) : Bool := l.any (Nat.beq x)

def oka (q s t l _r : ℕ) : Bool :=
  !(Nat.blt t 3 && (Nat.beq q 14 || Nat.beq q 0)) &&
  !(Nat.beq t 3 && (Nat.beq q 0 || (Nat.beq q 9 && Nat.beq s 8) || elt bpClean l || elt bpDead l))

def okb (q s t l r : ℕ) : Bool := oka q s t l r && !(Nat.beq t 2 && (Nat.beq q 9 && Nat.beq s 0))

def okc (q s t l r : ℕ) : Bool := okb q s t l r && !(Nat.beq t 2 && (Nat.beq q 9 && Nat.beq s 8))
theorem bp_comp : ∀ I, (bp I).Comp := by
  have h : (∀ t, t < 5 → ∀ s, s < 12 → ∀ l, l < bpNL → (bp 0).dL t s l < bpNL → Aut.bit ((bp 0).vL t s ((bp 0).dL t s l)) l = true) ∧
      ∀ t, t < 5 → ∀ s, s < 12 → ∀ r, r < bpNR → (bp 0).dR t s r < bpNR → Aut.bit ((bp 0).vR t s ((bp 0).dR t s r)) r = true := by decide +kernel
  exact fun I => h
end M16x12.F
