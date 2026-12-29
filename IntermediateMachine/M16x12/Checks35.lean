import IntermediateMachine.M16x12.Checks16
import IntermediateMachine.M16x12.Checks22
import IntermediateMachine.M16x12.Tables35
/-! Closed sets of abstract configurations, checked by the kernel. -/

namespace M16x12.F
open IntermediateMachine
def ng : Aut := ⟨3, ngNL, ngNR, [(0, 0), (0, 1), (1, 2), (2, 2)], ngL, ngR, ngS⟩
def isAL (q s : ℕ) : Bool := pAL.any fun e => Nat.beq e.1 q && Nat.beq e.2 s
def isAP (q : ℕ) : Bool := pAP.any (Nat.beq q)
def okn (q s t l : ℕ) : Bool := okp q s t && (!(Nat.beq t 2) || (isAL q s && !(Nat.beq q 8 && ngFst.any (Nat.beq l)))) && (!(Nat.beq t 1) || isAP q)
theorem ng_chk : ∀ q, ng.chk (fun q s t l _ => okn q s t l) q = true := by decide +kernel

theorem ng1 : ∀ (l r : Fin 27), ng.mem 14 10 1 l.val r.val = true → l.val ≤ 1 := by decide +kernel
theorem ng2 : ∀ (s : Fin 12) (l : Fin 27), ng.dL 0 s.val l.val ≤ 1 → s ≠ 7 ∧ l.val ≤ 1 := by decide +kernel

theorem ng3 : ng.dL 0 0 0 = 0 ∧ (∀ s : Fin 12, (s = 6 ∨ s = 8 ∨ s = 11) → ng.dL 0 s.val 0 = 1 ∧ ng.dL 0 s.val 1 = 1) ∧ ng.dL 1 8 0 = 3 ∧ ng.dL 1 8 1 = 3 ∧ ng.dL 1 10 0 = 4 ∧ ng.dL 1 10 1 = 4 := by decide +kernel
theorem ng5 : ∀ (s : Fin 12) (r : Fin 27), s ≠ 8 → r.val < 3 → ng.dR 2 s.val r.val < 3 := by decide +kernel
theorem ng6 : ng.dR 2 0 0 = 0 ∧ ∀ (s : Fin 12) (r : Fin 27), r.val < 3 → ng.mem 0 s.val 2 3 r.val = true ∧ ng.mem 12 s.val 2 4 r.val = true := by decide +kernel

theorem ng7 : ∀ (s : Fin 12) (l : Fin 27), ngFst.any (Nat.beq (ng.dL 2 s.val l.val)) = false := by decide +kernel

theorem par1 : ∀ (q : Fin 16) (s : Fin 12) (l : Fin 52) (t : Fin 6), 1 ≤ t.val → A2.row q.val s.val t.val l.val = 0 ∨ M q s = none ∨ (q = 6 ∧ s = 6) ∨ (if t.val = 1 then isAP q.val || !(Nat.beq s.val 8 || Nat.beq s.val 10) else isAL q.val s.val) = true := by decide +kernel
theorem par2 : ∀ (s : Fin 12) (l l' : Fin 52), A2.dL 1 s.val l'.val < 52 → l.val = A2.dL 1 s.val l'.val → ∀ s' : Fin 12, A2.row 8 s'.val 2 l.val = 0 := by decide +kernel
theorem par3 : ∀ q : Fin 16, (q = 3 ∨ q = 5 ∨ q = 7) → isAL q.val 0 = true ∧ isAL q.val 1 = true ∧ isAL q.val 6 = true := by decide +kernel
theorem par4 : isAL 13 1 = true ∧ isAL 13 6 = true := by decide +kernel
end M16x12.F
