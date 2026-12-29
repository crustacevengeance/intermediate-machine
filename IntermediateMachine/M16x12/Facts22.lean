import IntermediateMachine.M16x12.Check22
import IntermediateMachine.M16x12.Checks1
import IntermediateMachine.M16x12.Tables23
/-! Facts read in the tables of `Checks22` about the shape of the right side. -/

namespace M16x12.F
open IntermediateMachine
theorem rrow0 {A : AutS} {q s t l r : ℕ} (h : A.row q s t l = 0) (m : A.mem q s t l r = true) : False := by
  unfold AutS.mem at m; rw [h, bit_tb, Nat.zero_testBit] at m; cases m
theorem rrow1 {A : AutS} {q s t l r : ℕ} (h : A.row q s t l = 1) (m : A.mem q s t l r = true) : r = 0 := by
  unfold AutS.mem at m; rw [h, bit_tb] at m
  exact Nat.testBit_one_eq_true_iff_self_eq_zero.1 m
theorem fw1 : ∀ r : Fin 247, (r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) → A2.mem 0 1 2 1 r.val = true := by decide +kernel
theorem fw2 : (∀ s : Fin 12, (s = 0 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 11) → A2.dL 0 s.val 0 = 0) ∧ A2.dL 1 8 0 = 1 := by decide +kernel
theorem fw3 : (∀ s : Fin 12, A2.dR 6 s.val 0 = 0) ∧ A2.dR 5 0 0 = 0 ∧ A2.dR 4 1 0 = 0 ∧ A2.dR 4 6 0 = 0 ∧ A2.dR 3 1 0 = 0 ∧ A2.dR 3 6 0 = 0 ∧ A2.dR 2 0 0 = 1 ∧ A2.dR 2 0 1 = 1 := by decide +kernel
theorem fw3b : A2.dR 2 6 1 = 3 ∧ A2.dR 2 6 3 = 3 ∧ A2.dR 2 1 1 = 2 ∧ A2.dR 2 1 2 = 2 ∧ A2.dR 2 1 3 = 4 ∧ A2.dR 2 1 4 = 4 := by decide +kernel
theorem fw3c : ∀ r : Fin 7, 1 ≤ r.val → (1 ≤ A2.dR 2 6 r.val ∧ A2.dR 2 6 r.val < 7) ∧ (A2.dR 2 1 r.val = 2 ∨ A2.dR 2 1 r.val = 4 ∨ A2.dR 2 1 r.val = 6) := by decide +kernel
theorem fw4 : ∀ (s : Fin 12) (r : Fin 247), (A2.dR 3 s.val r.val < 247 → s = 1 ∨ s = 6) ∧ (A2.dR 4 s.val r.val = 0 → (s = 1 ∨ s = 6) ∧ r = 0) ∧ (A2.dR 5 s.val r.val < 247 → s = 0) := by decide +kernel

theorem fw5' : ∀ (q : Fin 16) (l : Fin 52), A2.row q.val 1 3 l.val = 0 ∨ M q 1 = none ∨ (A2.row q.val 1 3 l.val = 1 ∧
    ((∀ r5 : Fin 4, 1 ≤ r5.val → A5.mem q.val 1 3 l.val r5.val = true) ∨ (∀ r2 : Fin 7, 1 ≤ r2.val → A2.mem q.val 1 2 l.val r2.val = true) ∨
      ((q = 3 ∨ q = 5 ∨ q = 7) ∧ ∀ (s : Fin 12) (l' : Fin 52), A2.dL 2 s.val l'.val = l.val → ∀ r2 : Fin 7, (r2 = 2 ∨ r2 = 4 ∨ r2 = 6) → A2.mem 13 s.val 2 l'.val r2.val = true))) := by decide +kernel
theorem fw5 (q : Fin 16) (l : Fin 52) (r : ℕ) (h : A2.mem q.val 1 3 l.val r = true) : M q 1 = none ∨
    (r = 0 ∧ ((∀ r5 : Fin 4, 1 ≤ r5.val → A5.mem q.val 1 3 l.val r5.val = true) ∨ (∀ r2 : Fin 7, 1 ≤ r2.val → A2.mem q.val 1 2 l.val r2.val = true) ∨
      ((q = 3 ∨ q = 5 ∨ q = 7) ∧ ∀ (s : Fin 12) (l' : Fin 52), A2.dL 2 s.val l'.val = l.val → ∀ r2 : Fin 7, (r2 = 2 ∨ r2 = 4 ∨ r2 = 6) → A2.mem 13 s.val 2 l'.val r2.val = true))) := by
  rcases fw5' q l with k | k | ⟨k, k2⟩
  · exact (rrow0 k h).elim
  · exact .inl k
  · exact .inr ⟨rrow1 k h, k2⟩
theorem fw6' : ∀ (s : Fin 12) (l : Fin 52), A2.row 6 s.val 3 l.val = 0 ∨ M 6 s = none ∨ (A2.row 6 s.val 3 l.val = 1 ∧ ∀ r5 : Fin 4, 1 ≤ r5.val → A5.mem 6 s.val 3 l.val r5.val = true) := by decide +kernel
theorem fw6 (s : Fin 12) (l : Fin 52) (r : ℕ) (h : A2.mem 6 s.val 3 l.val r = true) : M 6 s = none ∨ (r = 0 ∧ ∀ r5 : Fin 4, 1 ≤ r5.val → A5.mem 6 s.val 3 l.val r5.val = true) := by
  rcases fw6' s l with k | k | ⟨k, k2⟩
  · exact (rrow0 k h).elim
  · exact .inl k
  · exact .inr ⟨rrow1 k h, k2⟩
theorem fw6b' : ∀ (q : Fin 16) (s : Fin 12) (l : Fin 52), A2.row q.val s.val 3 l.val = 0 ∨ q = 6 ∨ s = 1 ∨ M q s = none ∨ (M q s).map Prod.fst = some s := by decide +kernel
theorem fw6b (q : Fin 16) (s : Fin 12) (l : Fin 52) (r : ℕ) (h : A2.mem q.val s.val 3 l.val r = true) (h1 : q ≠ 6) (h2 : s ≠ 1) (y m p) (e : M q s = some (y, m, p)) : s = y := by
  rcases fw6b' q s l with k | k | k | k | k
  · exact (rrow0 k h).elim
  · exact absurd k h1
  · exact absurd k h2
  · rw [k] at e; cases e
  · rw [e] at k; exact (Option.some.inj k).symm

theorem fw7' : ∀ (q : Fin 16) (l : Fin 52), A2.row q.val 0 5 l.val = 0 ∨ blk q.val = true ∨ M q 0 = none ∨
    (A2.dL 2 1 l.val = l.val ∧ A2.dL 2 6 l.val = l.val ∧ A2.mem q.val 0 2 l.val 0 = true ∧ A2.mem q.val 0 2 l.val 1 = true) := by decide +kernel
theorem fw7 (q : Fin 16) (l : Fin 52) (r : ℕ) (h : A2.mem q.val 0 5 l.val r = true) (hb : blk q.val = false) : M q 0 = none ∨
    (A2.dL 2 1 l.val = l.val ∧ A2.dL 2 6 l.val = l.val ∧ A2.mem q.val 0 2 l.val 0 = true ∧ A2.mem q.val 0 2 l.val 1 = true) := by
  rcases fw7' q l with k | k | k
  · exact (rrow0 k h).elim
  · rw [k] at hb; cases hb
  · exact k
theorem fw8 : ∀ (s : Fin 12) (l : Fin 52), (A2.dL 3 s.val l.val < 52 → (s = 1 ∨ s = 6) ∧ A2.dL 3 s.val l.val = l.val) ∧ (A2.dL 4 s.val l.val < 52 → (s = 1 ∨ s = 6) ∧ A2.dL 4 s.val l.val = l.val) := by decide +kernel
theorem fw10' : ∀ (q : Fin 16) (s : Fin 12) (l : Fin 52), A2.row q.val s.val 6 l.val = 0 := by decide +kernel
theorem fw10 (q : Fin 16) (s : Fin 12) (l : Fin 52) (r : ℕ) (h : A2.mem q.val s.val 6 l.val r = true) : False := rrow0 (fw10' q s l) h
theorem fw11' : ∀ (l : Fin 52), A5.row 14 10 1 l.val = 0 := by decide +kernel
theorem fw11 (l : Fin 52) (r : ℕ) (h : A5.mem 14 10 1 l.val r = true) : False := rrow0 (fw11' l) h
theorem fw12 : ∀ (t : Fin 3) (s : Fin 12) (l : Fin 52), A2.dL t.val s.val l.val < 52 → A5.dL t.val s.val l.val = A2.dL t.val s.val l.val := by decide +kernel
theorem fw13 : (∀ s : Fin 12, A5.dR 6 s.val 0 = 0) ∧ A5.dR 5 0 0 = 1 ∧ ∀ r : Fin 4, 1 ≤ r.val → (1 ≤ A5.dR 4 1 r.val ∧ A5.dR 4 1 r.val < 4) ∧ (1 ≤ A5.dR 4 6 r.val ∧ A5.dR 4 6 r.val < 4) := by decide +kernel
theorem fw19' : ∀ (q : Fin 16) (s : Fin 12) (l : Fin 52), s = 0 ∨ A2.row q.val s.val 5 l.val = 0 := by decide +kernel
theorem fw19 (q : Fin 16) (s : Fin 12) (l : Fin 52) (r : ℕ) (h : A2.mem q.val s.val 5 l.val r = true) : s = 0 := (fw19' q s l).resolve_right (fun k => rrow0 k h)
theorem fw20 : ∀ r : Fin 247, A2.dR 2 1 r.val < 7 → A2.dR 2 1 r.val = 0 ∨ A2.dR 2 1 r.val = 2 ∨ A2.dR 2 1 r.val = 4 ∨ A2.dR 2 1 r.val = 6 := by decide +kernel

def pha (r : ℕ) : ℕ := if r = 2 ∨ r = 4 ∨ r = 78 then 0 else if r = 3 ∨ r = 238 then 1 else if r = 1 then 2 else 3
theorem fw14 : ∀ (l : Fin 52) (r : Fin 247), A2.mem 14 10 1 l.val r.val = true → pha r.val = 0 := by decide +kernel
theorem fw15 : ∀ (s : Fin 12) (r : Fin 247), (pha (A2.dR 2 s.val r.val) = 0 → s = 1 ∧ (r = 0 ∨ pha r.val ≤ 2)) ∧ (pha (A2.dR 2 s.val r.val) = 1 → s = 6 ∧ (r = 0 ∨ pha r.val = 1 ∨ pha r.val = 2)) ∧
    (pha (A2.dR 2 s.val r.val) = 2 → s = 0 ∧ (r = 0 ∨ pha r.val = 2)) ∧ A2.dR 2 s.val r.val ≠ 0 := by decide +kernel

theorem fw16 : ∀ q : Fin 16, (q = 3 ∨ q = 5 ∨ q = 7) → M q 1 = some (1, true, q) ∧ M q 6 = some (6, true, q) ∧ M q 0 = some (0, false, 13) := by decide +kernel
theorem fw17 : M 13 1 = some (1, false, 13) ∧ M 13 6 = some (6, false, 13) := by decide +kernel
theorem fw18 : M 0 1 = some (5, true, 0) ∧ M 0 6 = some (9, true, 0) ∧ M 0 0 = some (9, false, 14) ∧ M 14 9 = some (9, false, 14) ∧ M 14 8 = none := by decide +kernel

def az : Aut := ⟨4, 6, 9, [(0, 0), (0, 1), (1, 2), (2, 2), (2, 3), (3, 3)], azL, azR, azS⟩
theorem az_chk : ∀ q, az.chk (fun _ _ _ _ _ => true) q = true := by decide +kernel
theorem za1 : (∀ s : Fin 12, az.dL 0 s.val 0 = 0 ∧ az.dR 3 s.val 2 = 2) ∧ az.dL 1 9 0 = 1 ∧ az.dR 2 0 2 = 0 ∧ (∀ r : Fin 2, az.dR 2 1 r.val < 2 ∧ az.dR 2 6 r.val < 2 ∧ az.mem 0 1 2 1 r.val = true) := by decide +kernel
theorem za2 : ∀ (q : Fin 16) (s : Fin 12) (l : Fin 6) (r : Fin 9), az.mem q.val s.val 0 l.val r.val = false := by decide +kernel
end M16x12.F
