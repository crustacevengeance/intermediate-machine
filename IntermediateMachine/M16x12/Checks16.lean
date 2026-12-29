import IntermediateMachine.M16x12.Checks1
import IntermediateMachine.M16x12.Tables16
import IntermediateMachine.M16x12.Tables17
/-! Closed sets of abstract configurations, checked by the kernel. -/

namespace M16x12.F
open IntermediateMachine

def pr : Aut := ⟨3, 4, 27, [(0, 0), (0, 1), (1, 2), (2, 2)], prL, prR, prS⟩

def qr : Aut := ⟨4, 3, 3, [(0, 0), (0, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)], qrL, qrR, qrS⟩

def okp (q s t : ℕ) : Bool := !(Nat.beq q 14 && Nat.beq s 10) && !(Nat.beq t 0 && (Nat.beq q 14 || Nat.beq q 0)) && !(Nat.beq t 1 && (Nat.beq q 0 || (Nat.beq q 9 && Nat.beq s 8)))

def zst (q : ℕ) : Bool := Nat.beq q 1 || Nat.beq q 6 || Nat.beq q 8 || Nat.beq q 9 || Nat.beq q 11 || Nat.beq q 12
def okr (q s t : ℕ) : Bool := okp q s t && !(Nat.beq t 3) && (!(Nat.beq t 0) || zst q)
theorem pr_chk : ∀ q, pr.chk (fun q s t _ _ => okp q s t) q = true := by decide +kernel
theorem qr_chk : ∀ q, qr.chk (fun q s t _ _ => okr q s t) q = true := by decide +kernel

def exO (q : Fin 16) (s : Fin 12) : Prop := (q = 14 ∧ s = 9) ∨ (q = 15 ∧ (s = 7 ∨ s = 9)) ∨ (q = 0 ∧ s = 0)
instance (q s) : Decidable (exO q s) := by unfold exO; infer_instance
theorem p1 : ∀ (q : Fin 16) (s : Fin 12) (l : Fin 4) (r : Fin 27), pr.mem q.val s.val 2 l.val r.val = true → exO q s → l = 1 := by decide +kernel
theorem p2 : ∀ (q : Fin 16) (s : Fin 12) (l : Fin 4) (r : Fin 27), pr.mem q.val s.val 0 l.val r.val = true → zst q.val = true := by decide +kernel
theorem p3 : ∀ (s : Fin 12) (l : Fin 4), pr.dL 0 s.val l.val < 4 → pr.dL 0 s.val l.val = 0 ∧ l = 0 ∧ (s = 0 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 11) := by decide +kernel
theorem p4 : ∀ (s : Fin 12) (l : Fin 4), (pr.dL 1 s.val l.val = 1 → s = 8) ∧ (pr.dL 2 s.val l.val = 1 → (s = 3 ∨ s = 4 ∨ s = 8) ∨ (l = 1 ∧ s ≠ 0)) := by decide +kernel
theorem p5 : ∀ (s : Fin 12) (r : Fin 27), (r.val < 3 → pr.dR 2 s.val r.val < 3 ∧ pr.mem 0 s.val 2 1 r.val = true) ∧ pr.dR 2 0 0 = 0 := by decide +kernel
theorem p6 : (∀ s : Fin 12, (s = 0 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 11) → pr.dL 0 s.val 0 = 0) ∧ pr.dL 1 8 0 = 1 := by decide +kernel
theorem q1 : ∀ (l r : Fin 3), qr.mem 14 10 1 l.val r.val = false := by decide +kernel
theorem q2 : ∀ (s : Fin 12), qr.dL 0 s.val 0 = 0 ∧ (s = 8 → qr.dL 1 s.val 0 = 1) ∧ (s = 10 → qr.dL 1 s.val 0 = 2) ∧ qr.dR 3 s.val 0 = 0 ∧
    ∀ l : Fin 3, 1 ≤ l.val → 1 ≤ qr.dL 2 s.val l.val ∧ qr.dL 2 s.val l.val < 3 ∧ ((s = 3 ∨ s = 4 ∨ s = 8) → qr.dL 2 s.val l.val = 1) ∧ (l = 1 → s ≠ 0 → qr.dL 2 s.val l.val = 1) := by decide +kernel

def exq (q : ℕ) : Bool := Nat.beq q 4 || Nat.beq q 6 || Nat.beq q 8 || Nat.beq q 9 || Nat.beq q 10 || Nat.beq q 11 || Nat.beq q 13

theorem q3 : ∀ (q0 : Fin 16) (s0 : Fin 12), ¬ (q0 = 14 ∧ s0 = 10) → ∀ y q', M q0 s0 = some (y, false, q') → ¬ (y = 0 ∨ y = 1 ∨ y = 6) →
    (exO q0 s0 ∧ q' = 14) ∨ exq q'.val = true := by decide +kernel
theorem q5 : ∀ (q : Fin 16) (s : Fin 12), exq q.val = true → ((s = 8 ∨ s = 10) → qr.mem q.val s.val 1 0 0 = true) ∧
    ∀ l : Fin 3, 1 ≤ l.val → qr.mem q.val s.val 2 l.val 0 = true := by decide +kernel
theorem q4 : qr.mem 14 8 1 0 0 = true ∧ ∀ (s : Fin 12) (l : Fin 3), 1 ≤ l.val → ((s = 3 ∨ s = 4 ∨ s = 8) ∨ (l = 1 ∧ s ≠ 0)) → qr.mem 14 s.val 2 l.val 0 = true := by decide +kernel
end M16x12.F
