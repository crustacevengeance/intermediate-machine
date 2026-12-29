import IntermediateMachine.M16x12.LocalCheck
import IntermediateMachine.M16x12.Window2
/-! Finite checks of the local lemma when overflows are allowed at cells right of `r`. -/

namespace M16x12.F
open IntermediateMachine
def lev2 (k p : ℕ) : ℕ := (gLev >>> (2 * (k * 66 + p))) &&& 3
def cin2 (i : ℕ) (q : Fin 16) : Bool :=
  (List.finRange 12).all fun s => match M q s with
  | none => true
  | some (y, m, p) => bif (Nat.beq q.val 14 && Nat.blt i 2) || (Nat.beq q.val 0 && Nat.blt i 3) then true else
    (List.range 288).all fun k => bif Nat.beq (k / wt i % nc i) 0 then
        Nat.ble (lev2 (k + cl i y.val * wt i) (pc i m p.val) + bif Nat.beq i 2 && rel q.val s.val then 1 else 0)
          (lev2 (k + cl i s.val * wt i) (2 + 16 * i + q.val))
      else true
def cout2 (q : Fin 16) : Bool :=
  (List.finRange 12).all fun s => match M q s with
  | none => true
  | some (_, true, p) => bif Nat.beq p.val 0 then true else (List.range 288).all fun k => Nat.ble (lev2 k (2 + p.val)) (lev2 k 0)
  | some (_, false, p) => (List.range 288).all fun k => Nat.ble (lev2 k (50 + p.val)) (lev2 k 1)
theorem cin2_ok : ∀ i : Fin 4, ∀ q : Fin 16, cin2 i.val q = true := by decide +kernel
theorem cout2_ok : ∀ q : Fin 16, cout2 q = true:= by decide +kernel
end M16x12.F
