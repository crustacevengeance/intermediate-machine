import IntermediateMachine.M16x12.Local
import IntermediateMachine.M16x12.Local2Check
/-! Local lemma when overflows are allowed at cells right of `r`. -/

namespace M16x12.F
open IntermediateMachine
theorem cin2_use {i : ℕ} (hi : i < 4) {q s y m p} (e : M q s = some (y, m, p)) (h : ¬ (q = 14 ∧ i < 2)) (h' : ¬ (q = 0 ∧ i < 3))
    {k : ℕ} (hk : k < 288) (h0 : k / wt i % nc i = 0) :
    lev2 (k + cl i y.val * wt i) (pc i m p.val) + (if i = 2 ∧ rel q.val s.val = true then 1 else 0) ≤ lev2 (k + cl i s.val * wt i) (2 + 16 * i + q.val) := by
  have c := cin2_ok ⟨i, hi⟩ q
  unfold cin2 at c
  rw [List.all_eq_true] at c
  have c := c s (List.mem_finRange _)
  rw [e] at c
  have h1 : ((Nat.beq q.val 14 && Nat.blt i 2) || (Nat.beq q.val 0 && Nat.blt i 3)) = false := by
    apply Bool.eq_false_iff.2
    intro hb
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hb
    exact hb.elim (fun hb => h ⟨Fin.ext (Nat.eq_of_beq_eq_true hb.1), Nat.le_of_ble_eq_true hb.2⟩)
      fun hb => h' ⟨Fin.ext (Nat.eq_of_beq_eq_true hb.1), Nat.le_of_ble_eq_true hb.2⟩
  simp only [h1, Bool.cond_false] at c
  rw [List.all_eq_true] at c
  have c := c k (List.mem_range.2 hk)
  rw [h0] at c
  simp only [show Nat.beq 0 0 = true from rfl, Bool.cond_true] at c
  have c := Nat.le_of_ble_eq_true c
  refine Nat.le_trans (Nat.add_le_add_left ?_ _) c
  by_cases h2 : i = 2 ∧ rel q.val s.val = true
  · rw [ite_eq_left h2, h2.1, h2.2]; exact Nat.le_refl _
  · rw [ite_eq_right h2]; exact Nat.zero_le _

theorem le_idx2 {a a' b b' p q e : ℕ} (h : lev2 a p + e ≤ lev2 b q) (ha : a' = a) (hb : b' = b) : lev2 a' p + e ≤ lev2 b' q := by subst ha hb; exact h

theorem lev2_step {q h t n} (hp : StepAt q h t n) (r : ℤ) (ho : q n = 14 → r ≤ h n)
    (hq : q n = 0 → r < h n) (hq' : q (n + 1) = 0 → r < h (n + 1)) :
    lev2 (kk r (t (n + 1))) (pp r (h (n + 1)) (q (n + 1))) + (if h n = r ∧ rel (q n).val (t n (h n)).val = true then 1 else 0)
      ≤ lev2 (kk r (t n)) (pp r (h n) (q n)) := by
  obtain ⟨y, m, e, ht, hh⟩ := hp
  have b0 := (cl_lt (t n (r - 2))).1
  have b1 := (cl_lt (t n (r - 1))).2.1
  have b2 := (cl_lt (t n r)).2.2.1
  have b3 := (cl_lt (t n (r + 1))).2.2.2
  by_cases hin : r - 2 ≤ h n ∧ h n ≤ r + 1
  · obtain ⟨i, hi⟩ : ∃ i : ℕ, h n = r - 2 + i := ⟨(h n - (r - 2)).toNat, by omega⟩
    have hi4 : i < 4 := by omega
    have hno : ¬ (q n = 14 ∧ i < 2) := by
      rintro ⟨h1, h2⟩; have := ho h1; omega
    have hno' : ¬ (q n = 0 ∧ i < 3) := by
      rintro ⟨h1, h2⟩; have := hq h1; omega
    have use := fun k hk h0 => cin2_use hi4 e hno hno' (k := k) hk h0
    have hpc : pp r (h (n + 1)) (q (n + 1)) = pc i m (q (n + 1)).val := by
      unfold pp pc
      cases m with
      | true =>
        rw [ite_eq_left rfl] at hh
        rw [hh]
        by_cases h3 : i = 3
        · subst h3; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), show Nat.beq i 3 = false from beq_eq_false_iff_ne.2 h3]
          show 2 + 16 * _ + _ = 2 + 16 * (i + 1) + _
          rw [show (h n + 1 - (r - 2)).toNat = i + 1 by omega]
      | false =>
        rw [ite_eq_right (by decide)] at hh
        rw [hh]
        by_cases h3 : i = 0
        · subst h3; rw [ite_eq_left (by omega)]; rfl
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), show Nat.beq i 0 = false from beq_eq_false_iff_ne.2 h3]
          show 2 + 16 * _ + _ = 2 + 16 * (i - 1) + _
          rw [show (h n - 1 - (r - 2)).toNat = i - 1 by omega]
    have hpp : pp r (h n) (q n) = 2 + 16 * i + (q n).val := by
      unfold pp; rw [ite_eq_right (by omega), ite_eq_right (by omega), show (h n - (r - 2)).toNat = i by omega]
    have hrr : (h n = r ∧ rel (q n).val (t n (h n)).val = true) ↔ (i = 2 ∧ rel (q n).val (t n (h n)).val = true) := by
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
    simp only [hrr]
    rw [hpc, hpp]
    unfold kk
    rw [ht (r - 2), ht (r - 1), ht r, ht (r + 1)]
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have hx : h n = r - 2 := by omega
      have u := use (cl 1 (t n (r - 1)).val * 2 + cl 2 (t n r).val * 12 + cl 3 (t n (r + 1)).val * 72) (by omega) (by simp only [wt, nc]; omega)
      simp only [wt] at u
      rw [hx] at u ⊢
      exact le_idx2 u (by omega) (by omega)
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have hx : h n = r - 1 := by omega
      have u := use (cl 0 (t n (r - 2)).val + cl 2 (t n r).val * 12 + cl 3 (t n (r + 1)).val * 72) (by omega) (by simp only [wt, nc]; omega)
      simp only [wt] at u
      rw [hx] at u ⊢
      exact le_idx2 u (by omega) (by omega)
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
      have hx : h n = r := by omega
      have u := use (cl 0 (t n (r - 2)).val + cl 1 (t n (r - 1)).val * 2 + cl 3 (t n (r + 1)).val * 72) (by omega) (by simp only [wt, nc]; omega)
      simp only [wt] at u ⊢
      rw [hx] at u ⊢
      exact le_idx2 u (by omega) (by omega)
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      have hx : h n = r + 1 := by omega
      have u := use (cl 0 (t n (r - 2)).val + cl 1 (t n (r - 1)).val * 2 + cl 2 (t n r).val * 12) (by omega) (by simp only [wt, nc]; omega)
      simp only [wt] at u
      rw [hx] at u ⊢
      exact le_idx2 u (by omega) (by omega)
  · have hk : kk r (t (n + 1)) = kk r (t n) := by
      unfold kk
      rw [ht (r - 2), ht (r - 1), ht r, ht (r + 1), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ite_eq_right (by omega), hk, Nat.add_zero]
    have c := cout2_ok (q n)
    unfold cout2 at c
    rw [List.all_eq_true] at c
    have c := c (t n (h n)) (List.mem_finRange _)
    rw [e] at c
    cases m with
    | true =>
      rw [ite_eq_left rfl] at hh
      simp only at c
      rw [hh]
      by_cases h1 : h n < r - 2
      · have hz : Nat.beq (q (n + 1)).val 0 = false := by
          apply Bool.eq_false_iff.2
          intro hb
          have := hq' (Fin.ext (Nat.eq_of_beq_eq_true hb))
          omega
        rw [hz, Bool.cond_false, List.all_eq_true] at c
        have c := Nat.le_of_ble_eq_true (c _ (List.mem_range.2 (kk_lt r (t n))))
        rw [pp_l h1]
        by_cases h2 : h n + 1 < r - 2
        · rw [pp_l h2]
        · rw [pp_i (i := 0) (by omega) (by omega)]; exact c
      · rw [pp_r (by omega), pp_r (by omega)]
    | false =>
      rw [ite_eq_right (by decide)] at hh
      simp only at c
      rw [List.all_eq_true] at c
      have c := Nat.le_of_ble_eq_true (c _ (List.mem_range.2 (kk_lt r (t n))))
      rw [hh]
      by_cases h1 : h n < r - 2
      · rw [pp_l h1, pp_l (by omega)]
      · rw [pp_r (h := h n) (by omega)]
        by_cases h2 : r + 1 < h n - 1
        · rw [pp_r h2]
        · rw [pp_i (i := 3) (by omega) (by omega)]; exact c

theorem finite_local2 {q h t} (T : ℕ) (hp : ∀ n, T ≤ n → StepAt q h t n) (r : ℤ) (hq : ∀ n, T ≤ n → q n = 0 → r < h n)
    (ho : ∀ n, T ≤ n → q n = 14 → r ≤ h n) :
    ∃ T', T ≤ T' ∧ ∀ n, T' ≤ n → ¬ (h n = r ∧ rel (q n).val (t n (h n)).val = true) := by
  have st := fun n (hn : T ≤ n) => lev2_step (hp n hn) r (ho n hn) (hq n hn) (hq (n + 1) (by omega))
  have key : ∀ v T1, T ≤ T1 → lev2 (kk r (t T1)) (pp r (h T1) (q T1)) ≤ v →
      ∃ T', T ≤ T' ∧ ∀ n, T' ≤ n → ¬ (h n = r ∧ rel (q n).val (t n (h n)).val = true) := by
    intro v
    induction v with
    | zero =>
      intro T1 h1 h2
      refine ⟨T1, h1, fun n hn hr => ?_⟩
      have mono : ∀ d, lev2 (kk r (t (T1 + d))) (pp r (h (T1 + d)) (q (T1 + d))) ≤ 0 := by
        intro d
        induction d with
        | zero => exact h2
        | succ d ih => exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (st (T1 + d) (by omega))) ih
      have m1 := mono (n - T1)
      rw [show T1 + (n - T1) = n by omega] at m1
      have s1 := st n (by omega)
      rw [ite_eq_left hr] at s1
      omega
    | succ v ih =>
      intro T1 h1 h2
      by_cases hex : ∃ n, T1 ≤ n ∧ (h n = r ∧ rel (q n).val (t n (h n)).val = true)
      · obtain ⟨n, hn, hr⟩ := hex
        have mono : ∀ d, lev2 (kk r (t (T1 + d))) (pp r (h (T1 + d)) (q (T1 + d))) ≤ v + 1 := by
          intro d
          induction d with
          | zero => exact h2
          | succ d ih => exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (st (T1 + d) (by omega))) ih
        have m1 := mono (n - T1)
        rw [show T1 + (n - T1) = n by omega] at m1
        have s1 := st n (by omega)
        rw [ite_eq_left hr] at s1
        exact ih (n + 1) (by omega) (by omega)
      · exact ⟨T1, h1, fun n hn hr => hex ⟨n, hn, hr⟩⟩
  exact key _ T (Nat.le_refl _) (Nat.le_refl _)
end M16x12.F
