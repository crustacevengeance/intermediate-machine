import IntermediateMachine.M16x12.Checks33
import IntermediateMachine.M16x12.Facts22
/-! Facts read in the tables of `Checks33`. -/

namespace M16x12.F
open IntermediateMachine

theorem kg1 : (∀ r : Fin 27, (r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) → A7.mem 0 1 2 1 r.val = true) ∧ (∀ s : Fin 12, (s = 0 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 11) → A7.dL 0 s.val 0 = 0) ∧ A7.dL 1 8 0 = 1 := by decide +kernel
theorem kg2 : (∀ s : Fin 12, A7.dR 6 s.val 0 = 0) ∧ A7.dR 5 0 0 = 0 ∧ A7.dR 4 1 0 = 0 ∧ A7.dR 4 6 0 = 0 ∧ A7.dR 3 1 0 = 0 ∧ A7.dR 3 6 0 = 0 ∧ A7.dR 2 0 0 = 1 ∧ A7.dR 2 0 1 = 1 ∧
    A7.dR 2 6 1 = 3 ∧ A7.dR 2 6 3 = 3 ∧ A7.dR 2 1 1 = 2 ∧ A7.dR 2 1 2 = 2 ∧ A7.dR 2 1 3 = 4 ∧ A7.dR 2 1 4 = 4 := by decide +kernel

theorem kg3 : ∀ (l : Fin 9) (r : Fin 27), A7.mem 1 8 1 l.val r.val = true → l = 0 ∧ 5 ≤ r.val ∧ r.val ≤ 8 := by decide +kernel

theorem kg4 : ∀ (q : Fin 16) (s : Fin 12) (l : Fin 9), (A7.row q.val s.val 0 l.val = 0 ∨ q = 11 ∨ ((q = 1 ∨ q = 12) ∧ (s = 7 ∨ s = 11))) ∧
    (A7.row q.val s.val 1 l.val = 0 ∨ q = 1 ∨ q = 4 ∨ q = 12 ∨ q = 14) ∧ (A7.row q.val s.val 2 l.val = 0 ∨ q = 0 ∨ q = 4 ∨ q = 14 ∨ q = 15) ∧
    A7.row q.val s.val 3 l.val = 0 ∧ A7.row q.val s.val 4 l.val = 0 ∧ A7.row q.val s.val 5 l.val = 0 ∧ A7.row q.val s.val 6 l.val = 0 := by decide +kernel

def rl (a b : ℕ) : Bool := rel76.any fun e => Nat.beq e.1 a && Nat.beq e.2 b
theorem kr1 : rl 0 0 = true ∧ rl 1 1 = true := by decide +kernel
theorem kr2' : (rel76.all fun e => (List.range 7).all fun t => (List.range 12).all fun s => Nat.blt t 2 || !(Nat.blt (A7.dR t s e.1) 27) || (rl (A7.dR t s e.1) (A6.dR t s e.2) && Nat.blt (A6.dR t s e.2) 278)) = true := by decide +kernel
theorem kr2 (t s a b : ℕ) (ht : t < 7) (hs : s < 12) (h2 : 2 ≤ t) (hr : rl a b = true) (hd : A7.dR t s a < 27) : rl (A7.dR t s a) (A6.dR t s b) = true ∧ A6.dR t s b < 278 := by
  obtain ⟨e, he, he2⟩ := List.any_eq_true.1 hr
  rw [Bool.and_eq_true] at he2
  have e1 := Nat.eq_of_beq_eq_true he2.1
  have e2 := Nat.eq_of_beq_eq_true he2.2
  have k := kr2'
  rw [List.all_eq_true] at k
  have k := k e he
  rw [List.all_eq_true] at k
  have k := k t (List.mem_range.2 ht)
  rw [List.all_eq_true] at k
  have k := k s (List.mem_range.2 hs)
  have b1 : Nat.blt t 2 = false := by apply Bool.eq_false_iff.2; intro h; have := Nat.le_of_ble_eq_true h; omega
  have b2 : Nat.blt (A7.dR t s e.1) 27 = true := by rw [e1]; exact Nat.ble_eq_true_of_le hd
  rw [b1, b2, e1, e2] at k
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at k
  exact ⟨k.1, Nat.le_of_ble_eq_true k.2⟩
theorem kr3' : (rel76.all fun e => !(Nat.ble 5 e.1 && Nat.ble e.1 8) || A6.mem 1 8 1 0 e.2) = true := by decide +kernel
theorem kr3 (a b : ℕ) (h1 : 5 ≤ a) (h2 : a ≤ 8) (hr : rl a b = true) : A6.mem 1 8 1 0 b = true := by
  obtain ⟨e, he, he2⟩ := List.any_eq_true.1 hr
  rw [Bool.and_eq_true] at he2
  have e1 := Nat.eq_of_beq_eq_true he2.1
  have e2 := Nat.eq_of_beq_eq_true he2.2
  have k := kr3'
  rw [List.all_eq_true] at k
  have k := k e he
  rw [e1, e2, Nat.ble_eq_true_of_le h1, Nat.ble_eq_true_of_le h2] at k
  exact k

theorem kt1 : A6.dL 1 8 0 = 1 ∧ inTxt 1 = true ∧ (∀ s : Fin 12, (s = 0 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 11) → A6.dL 0 s.val 0 = 0) := by decide +kernel
theorem kt2 : ∀ (s : Fin 12) (l : Fin 81), l ≠ 0 → A6.dL 2 s.val l.val < 81 → A6.dL 2 s.val l.val ≠ 0 ∧ (inTxt (A6.dL 2 s.val l.val) = (inTxt l.val && tx s.val)) := by decide +kernel
theorem kt2b : ∀ (s : Fin 12) (l : Fin 81), A6.dL 1 s.val l.val < 81 → A6.dL 1 s.val l.val = 1 := by decide +kernel

theorem kw1 : ∀ (q : Fin 16) (s : Fin 12) (l : Fin 81), A6.row q.val s.val 2 l.val = 0 ∨ l = 0 ∨ (M q s).elim true (fun e => if inTxt l.val = true ∧ tx s.val = true then tx e.1.val else
    decide (rk s.val ≤ rk e.1.val) && (!(inTxt l.val) || !(tx e.1.val))) = true := by decide +kernel
theorem kw2 : ∀ (q : Fin 16) (s : Fin 12) (l : Fin 81) (t : Fin 7), 3 ≤ t.val → A6.row q.val s.val t.val l.val = 0 ∨ ok6 q.val s.val t.val = false ∨ (M q s).elim true (fun e => decide (e.1 = s)) = true := by decide +kernel
theorem kw3 : ∀ (q : Fin 16) (s : Fin 12) (l : Fin 81), A6.row q.val s.val 6 l.val = 0 ∧ (A6.row q.val s.val 2 l.val = 0 ∨ l ≠ 0) := by decide +kernel

theorem ks1 : ∀ (q : Fin 16) (s : Fin 12) (l : Fin 81), (A6.row q.val s.val 0 l.val = 0 ∨ q = 11 ∨ ((q = 1 ∨ q = 12) ∧ (s = 7 ∨ s = 11))) ∧
    (A6.row q.val s.val 1 l.val = 0 ∨ M q s = none ∨ (l = 0 ∧ s = 8 ∧ (q = 1 ∨ q = 10 ∨ q = 12))) := by decide +kernel
theorem ks2 : ∀ (q : Fin 16) (s : Fin 12) (l : Fin 81) (t : Fin 7), 2 ≤ t.val → A6.row q.val s.val t.val l.val = 0 ∨ (q ≠ 12 ∧ q ≠ 14 ∧ q ≠ 11 ∧ q ≠ 0) := by decide +kernel

theorem kb1 : ∀ r : Fin 278, A6.mem 1 8 1 0 r.val = true → A8.mem 1 8 1 0 r.val = true := by decide +kernel
theorem kb2 : ∀ (q : Fin 16) (s : Fin 12) (l : Fin 81), q = 1 ∨ A8.row q.val s.val 1 l.val = 0 ∨ M q s = none := by decide +kernel

theorem kc1 : ∀ (q : Fin 16) (s : Fin 12) (l : Fin 81), A6.row q.val s.val 3 l.val = 0 ∨ ok6 q.val s.val 3 = true ∨ M q s = none ∨ q = 12 ∨
    (A6.row q.val s.val 3 l.val = 1 ∧ ∀ r : Fin 4, 1 ≤ r.val → A9.mem q.val s.val 3 l.val r.val = true) := by decide +kernel
theorem kc2 : ∀ (t : Fin 3) (s : Fin 12) (l : Fin 81), A6.dL t.val s.val l.val < 81 → A9.dL t.val s.val l.val = A6.dL t.val s.val l.val := by decide +kernel
theorem kc3 : (∀ s : Fin 12, A9.dR 6 s.val 0 = 0) ∧ A9.dR 5 0 0 = 1 ∧ ∀ r : Fin 4, 1 ≤ r.val → (1 ≤ A9.dR 4 1 r.val ∧ A9.dR 4 1 r.val < 4) ∧ (1 ≤ A9.dR 4 6 r.val ∧ A9.dR 4 6 r.val < 4) := by decide +kernel
theorem kc4 : ∀ (q : Fin 16) (s : Fin 12) (l : Fin 81), A9.row q.val s.val 1 l.val = 0 := by decide +kernel
theorem kc5 : ∀ (s : Fin 12) (r : Fin 278), (A6.dR 4 s.val r.val = 0 → (s = 1 ∨ s = 6) ∧ r = 0) ∧ (A6.dR 5 s.val r.val < 278 → s = 0) := by decide +kernel
theorem ku1 : ∀ (q : Fin 16) (s : Fin 12), upQ'.any (fun e => Nat.beq e.1 q.val && Nat.beq e.2 s.val) = (M q s).elim false (fun e => decide (rk s.val < rk e.1.val)) := by decide +kernel
end M16x12.F
