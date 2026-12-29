import IntermediateMachine.M16x12.RunBase
import IntermediateMachine.M16x12.Window
/-! Finite checks of the local lemma, done by the kernel. -/

namespace M16x12.F
open IntermediateMachine

def cl (i s : ℕ) : ℕ := (fCl >>> (4 * (12 * i + s))) &&& 15
def lev (k p : ℕ) : ℕ := (fLev >>> (2 * (k * 66 + p))) &&& 3
def wt : ℕ → ℕ | 0 => 1 | 1 => 2 | 2 => 12 | _ => 72
def nc : ℕ → ℕ | 0 => 2 | 1 => 6 | 2 => 6 | _ => 4
def rel (q s : ℕ) : Bool := Nat.beq q 14 && (Nat.beq s 1 || Nat.beq s 5 || Nat.beq s 11)

def pc (i : ℕ) (m : Bool) (p : ℕ) : ℕ :=
  bif m then (bif Nat.beq i 3 then 1 else 2 + 16 * (i + 1) + p) else (bif Nat.beq i 0 then 0 else 2 + 16 * (i - 1) + p)
def cin (i : ℕ) (q : Fin 16) : Bool :=
  (List.finRange 12).all fun s => match M q s with
  | none => true
  | some (y, m, p) => bif Nat.beq q.val 14 && (Nat.beq s.val 10 || Nat.blt i 2) then true else
    (List.range 288).all fun k => bif Nat.beq (k / wt i % nc i) 0 then
        Nat.ble (lev (k + cl i y.val * wt i) (pc i m p.val) + bif Nat.beq i 2 && rel q.val s.val then 1 else 0)
          (lev (k + cl i s.val * wt i) (2 + 16 * i + q.val))
      else true
def cout (q : Fin 16) : Bool :=
  (List.finRange 12).all fun s => match M q s with
  | none => true
  | some (_, true, p) => (List.range 288).all fun k => Nat.ble (lev k (2 + p.val)) (lev k 0)
  | some (_, false, p) => (List.range 288).all fun k => Nat.ble (lev k (50 + p.val)) (lev k 1)
theorem cin_ok : ∀ i : Fin 4, ∀ q : Fin 16, q ≠ 0 → cin i.val q = true := by decide +kernel
theorem cout_ok : ∀ q : Fin 16, q ≠ 0 → cout q = true := by decide +kernel
theorem cl_lt : ∀ s : Fin 12, cl 0 s.val < 2 ∧ cl 1 s.val < 6 ∧ cl 2 s.val < 6 ∧ cl 3 s.val < 4 := by decide +kernel

end M16x12.F
