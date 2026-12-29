import IntermediateMachine.M16x12.Checks8
import IntermediateMachine.M16x12.Tables9
/-! Facts read in the tables of `Checks8`, and the closed set of the dead left part. -/

namespace M16x12.F
open IntermediateMachine

def fo (s : Fin 12) : Bool := elt [1, 2, 3, 4, 5, 9, 10] s.val

def clR : List ℕ := [2, 63, 3, 51, 4, 33, 5, 12]

theorem f1 : ∀ s : Fin 12, (bp 0).dL 0 s.val 0 = 0 ∧ (bp 0).dR 4 s.val 0 = 0 := by decide +kernel
theorem f2 : ∀ s : Fin 12, (fo s = true → elt bpNorm ((bp 0).dL 1 s.val 0) = true) ∧ ∀ l : Fin 73, elt bpNorm l.val = true →
    (fo s = false → elt bpNorm ((bp 0).dL 2 s.val l.val) = true) ∧ ((s = 8 ∨ s = 10) → elt clR ((bp 0).dL 3 s.val l.val) = true) := by decide +kernel
theorem f3 : ∀ (s : Fin 12) (l : Fin 73), elt clR l.val = true → elt clR ((bp 0).dL 4 s.val l.val) = true ∧ elt bpNorm l.val = true := by decide +kernel

theorem f4 : ∀ (s : Fin 12) (l : Fin 73), (elt clR ((bp 0).dL 4 s.val l.val) = true → elt clR l.val = true) ∧
    (elt clR ((bp 0).dL 3 s.val l.val) = true → elt bpNorm l.val = true) ∧
    (elt bpNorm ((bp 0).dL 2 s.val l.val) = true → fo s = false ∧ elt bpNorm l.val = true) ∧
    (elt bpNorm ((bp 0).dL 1 s.val l.val) = true → fo s = true) := by decide +kernel
theorem f5 : ∀ (s : Fin 12) (l : Fin 73), (elt bpClean ((bp 0).dL 2 s.val l.val) = true → fo s = false ∧ elt bpClean l.val = true) ∧
    (elt bpClean ((bp 0).dL 1 s.val l.val) = true → fo s = false) := by decide +kernel
theorem f6 : ∀ (s : Fin 12) (l : Fin 73), (elt bpDead ((bp 0).dL 2 s.val l.val) = true → (fo s = true ∧ s ≠ 10) ∨ ((s = 6 ∨ s = 7 ∨ s = 11) ∧ elt bpDead l.val = true)) ∧
    elt bpDead ((bp 0).dL 1 s.val l.val) = false := by decide +kernel
theorem f7 : ∀ l, l < bpNL ∨ l = 127 → elt bpNorm l = true ∨ elt bpClean l = true ∨ elt bpDead l = true ∨ elt clR l = true → l < bpNL := by
  intro l h1 h2; rcases h1 with h1 | rfl
  · exact h1
  · revert h2; decide +kernel

def stOk (I : ℕ) : Bool := (List.range 16).all fun q => (List.range 12).all fun s => clR.all fun l => (bp I).mem q s 4 l 0
theorem st_a : stOk caI = true := by decide +kernel
theorem st_b : stOk cbI = true := by decide +kernel

def rOk (I : ℕ) : Bool := (List.range 16).all fun q => (List.range 12).all fun s => (List.range bpNL).all fun l => elt clR l || Nat.beq ((bp I).row q s 4 l) 0
theorem r_a : rOk caI = true := by decide +kernel
theorem r_b : rOk cbI = true := by decide +kernel

def tOk (I : ℕ) : Bool := (List.range 16).all fun q => (List.range 12).all fun s =>
  bif Nat.beq q 0 || (Nat.beq q 9 && Nat.beq s 8) then true else
  (bpClean.all fun l => Nat.beq ((bp I).row q s 3 l) 0 || (Nat.beq s 10 && (Nat.beq q 12 || Nat.beq q 15))) &&
  (bpDead.all fun l => Nat.beq ((bp I).row q s 3 l) 0 || Nat.beq s 10)
theorem t_ca : tOk caI = true := by decide +kernel
theorem t_na : tOk naI = true := by decide +kernel
theorem t_cb : tOk cbI = true := by decide +kernel
theorem t_nb : tOk nbI = true := by decide +kernel
theorem t_nc : tOk ncI = true := by decide +kernel

def nOk (I : ℕ) : Bool := (List.range 16).all fun q => (List.range 12).all fun s => (List.range bpNL).all fun l => Nat.beq ((bp I).row q s 4 l) 0
theorem n_a : nOk naI = true := by decide +kernel
theorem n_b : nOk nbI = true := by decide +kernel
theorem n_c : nOk ncI = true := by decide +kernel

def iOk (I J : ℕ) (al : List (ℕ × ℕ)) : Bool := (List.range 16).all fun q => (List.range 12).all fun s =>
  al.any (fun e => Nat.beq e.1 q && Nat.beq e.2 s) || (List.range bpNL).all fun l => AutR.sub ((bp I).row q s 2 l) ((bp J).row q s 2 l)
def al2 : List (ℕ × ℕ) := [(1, 11), (1, 7), (6, 11), (6, 0), (6, 6), (6, 7), (6, 8), (9, 11), (9, 6), (9, 7), (9, 8), (11, 11), (11, 0), (11, 6), (11, 7), (11, 8), (12, 11), (12, 4), (12, 6), (12, 7)]
def al1 : List (ℕ × ℕ) := (8, 11) :: (8, 0) :: (8, 6) :: (9, 0) :: al2
theorem i_a : iOk caI naI al1 = true := by decide +kernel
theorem i_b : iOk cbI nbI (((9, 0) : ℕ × ℕ) :: al2) = true := by decide +kernel

theorem fl_c : ((List.range bpNL).all fun l => AutR.sub ((bp cbI).row 12 8 3 l) ((bp ncI).row 12 8 3 l)) = true := by decide +kernel

def wa (s : Fin 12) : ℕ := if s = 0 ∨ s = 3 ∨ s = 4 then 1 else 0
def wb (s : Fin 12) : ℕ := if s = 8 then 1 else 0
theorem g1 : ∀ (q : Fin 16) (s : Fin 12), al1.any (fun e => Nat.beq e.1 q.val && Nat.beq e.2 s.val) = true → ∀ y m p, M q s = some (y, m, p) →
    wa y + (if q = 9 ∧ s = 0 then 1 else 0) ≤ wa s := by decide +kernel
theorem g2 : ∀ (q : Fin 16) (s : Fin 12), (((9, 0) : ℕ × ℕ) :: al2).any (fun e => Nat.beq e.1 q.val && Nat.beq e.2 s.val) = true → ¬ (q = 9 ∧ s = 0) →
    ∀ y m p, M q s = some (y, m, p) → wb y + (if q = 9 ∧ s = 8 then 1 else 0) ≤ wb s := by decide +kernel

def de : Aut := ⟨5, 2, 9, [(0, 0), (0, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 4), (4, 4)], deL, deR, deS⟩
def okq (q s t _l _r : ℕ) : Bool := !(Nat.blt t 3 && (Nat.beq q 14 || Nat.beq q 0)) && !(Nat.beq t 3 && (Nat.beq q 0 || (Nat.beq q 9 && Nat.beq s 8)))
theorem de_chk : ∀ q, de.chk okq q = true := by decide +kernel
theorem k1 : ∀ s : Fin 12, de.dL 0 s.val 0 = 0 ∧ ((fo s = true ∧ s ≠ 10) → de.dL 1 s.val 0 = 1) ∧ ((s = 6 ∨ s = 7 ∨ s = 11) → de.dL 2 s.val 1 = 1) ∧ de.dR 4 s.val 0 = 0 := by decide +kernel
theorem k2 : ∀ q : Fin 16, de.mem q.val 10 3 1 0 = true := by decide +kernel
theorem k3 : ∀ (l : Fin 2) (r : Fin 9), de.mem 12 8 3 l.val r.val = false := by decide +kernel
end M16x12.F
