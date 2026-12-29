import IntermediateMachine.M16x12.RunBase3
import IntermediateMachine.M16x12.Checks16
import IntermediateMachine.M16x12.Tables22
/-! Closed sets of abstract configurations, checked by the kernel. -/

namespace M16x12.F
def hIdx (I B q s : ℕ) : ℕ := (I >>> (B * ((q * 12 + s) * (7 * hNL)))) &&& (2 ^ (B * (7 * hNL)) - 1)
def hRow (I U B R : ℕ) (q s t l : ℕ) : ℕ := (U >>> (R * ((hIdx I B q s >>> (B * (t * hNL + l))) &&& (2 ^ B - 1)))) &&& (2 ^ R - 1)

def hInv (I U B n t s x : ℕ) : ℕ := (U >>> (n * ((I >>> (B * ((t * 12 + s) * n + x))) &&& (2 ^ B - 1)))) &&& (2 ^ n - 1)
def hnx : List (ℕ × ℕ) := [(0, 0), (0, 1), (1, 2), (2, 2), (2, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 6), (6, 6)]
def A2 : AutS := ⟨7, hNL, hR2, hnx, h2L, h2R, hInv h2iLI h2iLU h2iLB hNL, hInv h2iRI h2iRU h2iRB hR2, hRow h2I h2U h2B hR2⟩
def A5 : AutS := ⟨7, hNL, hR5, hnx, h5L, h5R, hInv h5iLI h5iLU h5iLB hNL, hInv h5iRI h5iRU h5iRB hR5, hRow h5I h5U h5B hR5⟩

def opP (_q s t : ℕ) : Bool := !(Nat.beq t 1 && !(Nat.beq s 8 || Nat.beq s 10))

def blk (q : ℕ) : Bool := Nat.beq q 3 || Nat.beq q 5 || Nat.beq q 7 || Nat.beq q 11 || Nat.beq q 12 || Nat.beq q 14
def ok2 (q s t : ℕ) : Bool := okp q s t && opP q s t && !(Nat.beq t 3 && (Nat.beq q 6 || Nat.beq s 1)) && !(Nat.beq t 5 && !(blk q))
def ok5 (q s t : ℕ) : Bool := okp q s t && opP q s t && !(Nat.beq t 0 && !(zst q))
theorem A2_comp : A2.Comp := by
  have h : (∀ t, t < 7 → ∀ s, s < 12 → ∀ l, l < hNL → A2.dL t s l < hNL → Aut.bit (A2.vL t s (A2.dL t s l)) l = true) ∧
      ∀ t, t < 7 → ∀ s, s < 12 → ∀ r, r < hR2 → A2.dR t s r < hR2 → Aut.bit (A2.vR t s (A2.dR t s r)) r = true := by decide +kernel
  exact h
theorem A5_comp : A5.Comp := by
  have h : (∀ t, t < 7 → ∀ s, s < 12 → ∀ l, l < hNL → A5.dL t s l < hNL → Aut.bit (A5.vL t s (A5.dL t s l)) l = true) ∧
      ∀ t, t < 7 → ∀ s, s < 12 → ∀ r, r < hR5 → A5.dR t s r < hR5 → Aut.bit (A5.vR t s (A5.dR t s r)) r = true := by decide +kernel
  exact h
theorem A5_chk : ∀ q, A5.chk (fun q s t _ _ => ok5 q s t) q = true := by decide +kernel
end M16x12.F
