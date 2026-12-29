import IntermediateMachine.M16x12.RunBase3
import IntermediateMachine.M16x12.Checks16
import IntermediateMachine.M16x12.Checks22
import IntermediateMachine.M16x12.Tables33
/-! Closed sets of abstract configurations, checked by the kernel. -/

namespace M16x12.F
open IntermediateMachine
def jIdx (I B L q s : ℕ) : ℕ := (I >>> (B * ((q * 12 + s) * (7 * L)))) &&& (2 ^ (B * (7 * L)) - 1)
def jRow (I U B L R : ℕ) (q s t l : ℕ) : ℕ := (U >>> (R * ((jIdx I B L q s >>> (B * (t * L + l))) &&& (2 ^ B - 1)))) &&& (2 ^ R - 1)
def A7 : AutS := ⟨7, gNL, gNR, hnx, gL, gR, hInv giLI giLU giLB gNL, hInv giRI giRU giRB gNR, jRow gI gU gB gNL gNR⟩
def A6 : AutS := ⟨7, kNL, kNR, hnx, kL, kR, hInv kiLI kiLU kiLB kNL, hInv kiRI kiRU kiRB kNR, jRow kI kU kB kNL kNR⟩
def A8 : AutS := ⟨7, kNL, kNR, hnx, kL, kR, hInv kiLI kiLU kiLB kNL, hInv kiRI kiRU kiRB kNR, jRow mI mU mB kNL kNR⟩
def A9 : AutS := ⟨7, vNL, vNR, hnx, vL, vR, hInv viLI viLU viLB vNL, hInv viRI viRU viRB vNR, jRow vI vU vB vNL vNR⟩

def tx (s : ℕ) : Bool := Nat.beq s 1 || Nat.beq s 2 || Nat.beq s 3 || Nat.beq s 4 || Nat.beq s 11
def inTxt (l : ℕ) : Bool := kTxt.any (Nat.beq l)

def rk (s : ℕ) : ℕ := if s = 0 then 0 else if s = 3 ∨ s = 4 then 1 else if s = 9 then 2 else if s = 7 then 3 else if s = 5 then 4 else 5

def upQ' : List (ℕ × ℕ) := [(0, 0), (4, 0), (4, 5), (6, 0), (7, 3), (7, 4), (7, 7), (7, 9), (8, 0), (9, 0), (10, 3), (10, 4), (12, 7), (13, 3), (13, 4), (13, 5), (14, 5), (15, 0), (15, 9)]
def upR (q s t l : ℕ) : Bool := Nat.beq t 2 && !(inTxt l && tx s) && upQ'.any (fun e => Nat.beq e.1 q && Nat.beq e.2 s)
def ok7 (q s t : ℕ) : Bool := !(Nat.beq t 1 && (Nat.beq q 1 || !(Nat.beq s 8))) && !(Nat.beq q 12) && !(Nat.beq t 3 && Nat.beq s 1) && !(Nat.beq t 0 && (Nat.beq q 14 || Nat.beq q 0))
def ok6 (q s t : ℕ) : Bool := !(Nat.beq q 12) && !(Nat.beq t 3 && (Nat.beq q 6 || (Nat.beq s 1 && (Nat.beq q 4 || Nat.beq q 1))))
def ok8 (q s t l : ℕ) : Bool := ok6 q s t && !(upR q s t l)
theorem comp33 : A7.Comp ∧ A6.Comp ∧ A9.Comp := by
  have h7 : (∀ t, t < 7 → ∀ s, s < 12 → ∀ l, l < gNL → A7.dL t s l < gNL → Aut.bit (A7.vL t s (A7.dL t s l)) l = true) ∧
      ∀ t, t < 7 → ∀ s, s < 12 → ∀ r, r < gNR → A7.dR t s r < gNR → Aut.bit (A7.vR t s (A7.dR t s r)) r = true := by decide +kernel
  have h6 : (∀ t, t < 7 → ∀ s, s < 12 → ∀ l, l < kNL → A6.dL t s l < kNL → Aut.bit (A6.vL t s (A6.dL t s l)) l = true) ∧
      ∀ t, t < 7 → ∀ s, s < 12 → ∀ r, r < kNR → A6.dR t s r < kNR → Aut.bit (A6.vR t s (A6.dR t s r)) r = true := by decide +kernel
  have h9 : (∀ t, t < 7 → ∀ s, s < 12 → ∀ l, l < vNL → A9.dL t s l < vNL → Aut.bit (A9.vL t s (A9.dL t s l)) l = true) ∧
      ∀ t, t < 7 → ∀ s, s < 12 → ∀ r, r < vNR → A9.dR t s r < vNR → Aut.bit (A9.vR t s (A9.dR t s r)) r = true := by decide +kernel
  exact ⟨h7, h6, h9⟩
theorem A8_comp : A8.Comp := comp33.2.1
theorem A7_chk : ∀ q, A7.chk (fun q s t _ _ => ok7 q s t) q = true := by decide +kernel
theorem A9_chk : ∀ q, A9.chk (fun _ _ _ _ _ => true) q = true := by decide +kernel
end M16x12.F
