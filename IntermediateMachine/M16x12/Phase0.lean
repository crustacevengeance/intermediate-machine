import IntermediateMachine.M16x12.RightSweep
import IntermediateMachine.M16x12.Check33
import IntermediateMachine.M16x12.Facts33
/-! First phase of a sweep: the number of `g` written left of the border is bounded (beginning). -/

namespace M16x12.F
open IntermediateMachine
variable {q : ℕ → Fin 16} {h : ℕ → ℤ} {t : ℕ → ℤ → Fin 12} {p : ℤ}

def total (φ : Fin 12 → ℕ) (t : ℤ → Fin 12) (a : ℤ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => total φ t a d + φ (t (a + d))
theorem total_le {φ : Fin 12 → ℕ} {k : ℕ} (hφ : ∀ s, φ s ≤ k) (t : ℤ → Fin 12) (a : ℤ) : ∀ d, total φ t a d ≤ k * d
  | 0 => Nat.le_refl _
  | d + 1 => by have := total_le hφ t a d; have := hφ (t (a + d)); show total φ t a d + φ (t (a + d)) ≤ k * (d + 1); rw [Nat.mul_add]; omega
theorem total_congr {φ : Fin 12 → ℕ} {t t' : ℤ → Fin 12} {a : ℤ} : ∀ d : ℕ, (∀ x, a ≤ x → x < a + d → t' x = t x) → total φ t' a d = total φ t a d
  | 0, _ => rfl
  | d + 1, h => by
    show total φ t' a d + φ (t' (a + d)) = total φ t a d + φ (t (a + d))
    rw [total_congr d (fun x h1 h2 => h x h1 (by omega)), h (a + d) (by omega) (by omega)]
theorem total_upd {φ : Fin 12 → ℕ} {t t' : ℤ → Fin 12} {x : ℤ} {y : Fin 12} (ht : ∀ z, t' z = if z = x then y else t z) {a : ℤ} : ∀ d : ℕ, a ≤ x → x < a + d →
    total φ t' a d + φ (t x) = total φ t a d + φ y
  | 0, h1, h2 => by omega
  | d + 1, h1, h2 => by
    show total φ t' a d + φ (t' (a + d)) + φ (t x) = total φ t a d + φ (t (a + d)) + φ y
    by_cases k : x = a + d
    · rw [total_congr (t := t) d (fun z z1 z2 => by rw [ht, ite_eq_right (by omega)]), ht (a + d), ite_eq_left k.symm, ← k]; omega
    · have := total_upd (φ := φ) ht (a := a) d h1 (by omega)
      rw [ht (a + d), ite_eq_right (by omega)]; omega

theorem word1 {n0 n1 : ℕ} {b : ℤ} (T : SweepInfo q h t p n0 n1 b) : ∃ c e : ℤ, p + 1 < c ∧ c ≤ e ∧ e ≤ b + 1 ∧ (∀ x, p < x → x < c → t n0 x = 1) ∧ (∀ x, c ≤ x → x < e → t n0 x = 6) ∧ t n0 e = 0 := by
  have hr := T.g.ov n0 T.h0
  obtain ⟨y, m, e, ht, hh⟩ := T.g.p_ n0
  rw [T.h0.1, T.h0.2] at e
  obtain ⟨rfl, rfl, e3⟩ : (8 : Fin 12) = y ∧ true = m ∧ 0 = q (n0 + 1) := by
    have := Option.some.inj e; simpa only [Prod.mk.injEq] using this
  rw [ite_eq_left rfl, hr] at hh
  rw [hr] at ht
  have tp : t (n0 + 1) p = 8 := by rw [ht, ite_eq_left rfl]
  have tz0 : ∀ x, x ≠ p → t (n0 + 1) x = t n0 x := fun x hx => by rw [ht, ite_eq_right hx]
  have pb := T.pb

  obtain ⟨d, _, d1, d2⟩ := least (P := fun d => t n0 (p + 1 + d) ≠ 1) 0 ⟨(b - p).toNat, Nat.zero_le _, by rw [T.sup _ (by omega)]; decide⟩
  obtain ⟨d', _, d3, d4⟩ := least (P := fun d' => t n0 (p + 1 + d + d') ≠ 6) 0 ⟨(b - p).toNat, Nat.zero_le _, by rw [T.sup _ (by omega)]; decide⟩
  have z1 : ∀ x, p < x → x < p + 1 + d → t n0 x = 1 := fun x x1 x2 => by
    have := Classical.not_not.1 (d2 (x - p - 1).toNat (Nat.zero_le _) (by omega)); rwa [show p + 1 + ((x - p - 1).toNat : ℤ) = x by omega] at this
  have z6 : ∀ x, p + 1 + d ≤ x → x < p + 1 + d + d' → t n0 x = 6 := fun x x1 x2 => by
    have := Classical.not_not.1 (d4 (x - (p + 1 + d)).toNat (Nat.zero_le _) (by omega)); rwa [show p + 1 + (d : ℤ) + ((x - (p + 1 + d)).toNat : ℤ) = x by omega] at this
  have zz : ∀ x, p < x → x < p + 1 + d + d' → t n0 x = 1 ∨ t n0 x = 6 := fun x x1 x2 => by
    by_cases k : x < p + 1 + d
    · exact .inl (z1 x x1 k)
    · exact .inr (z6 x (by omega) x2)
  generalize hE : p + 1 + (d : ℤ) + d' = e at *
  have eb : e ≤ b + 1 := by
    by_cases k : e ≤ b + 1
    · exact k
    · have := T.sup (b + 1) (by omega)
      rcases zz (b + 1) (by omega) (by omega) with k | k <;> rw [this] at k <;> exact absurd k (by decide)
  have run := runA T.g.p_ (d + d') (n0 + 1) e3.symm (fun x x1 x2 => by rw [tz0 x (by omega)]; exact zz x (by omega) (by omega))
  rw [hh] at run
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := run
  have r2 : h (n0 + 1 + (d + d')) = e := by rw [r2]; omega
  have hlt : n0 + 1 + (d + d') < n1 := by
    rcases Nat.lt_trichotomy (n0 + 1 + (d + d')) n1 with k | k | k
    · exact k
    · have := T.h1.1; rw [← k, r1] at this; exact absurd this (by decide)
    · have := r6 n1 (by have := T.hn; omega) k; rw [T.h1.1] at this; exact absurd this (by decide)
  rcases T.pur e (by omega) with te | te | te
  ·
    cases d with
    | zero =>

      exfalso
      obtain ⟨z, mv, e1, ht', hh'⟩ := T.g.p_ (n0 + 1 + (0 + d'))
      rw [r1, r2, r4 e (by omega), tz0 e (by omega), te, fw18.2.2.1] at e1
      obtain ⟨rfl, rfl, e4⟩ : (9 : Fin 12) = z ∧ false = mv ∧ 14 = q (n0 + 1 + (0 + d') + 1) := by
        have := Option.some.inj e1; simpa only [Prod.mk.injEq] using this
      rw [ite_eq_right (by decide), r2] at hh'
      refine runO (p := p) T.g.p_ d' _ e4.symm (by omega) (by rw [ht', ite_eq_right (by omega), r3 p (by omega)]; exact tp) (fun x x1 x2 => ?_)
      rw [ht', ite_eq_right (by omega)]
      exact r5 x (by omega) (by omega) (by rw [tz0 x (by omega)]; exact z6 x (by omega) (by omega))
    | succ d => exact ⟨p + 1 + ((d + 1 : ℕ) : ℤ), e, by omega, by omega, eb, z1, z6, te⟩
  ·
    exfalso
    have d0 : d' ≠ 0 := fun k => by subst k; exact d1 (by rw [show p + 1 + (d : ℤ) = e by omega]; exact te)
    obtain ⟨k, _, k1, k2⟩ := least (P := fun k => t n0 (e + 1 + k) = 0) 0 ⟨(b + 1 - e).toNat, Nat.zero_le _, T.sup _ (by omega)⟩
    have := deadA T.g.p_ (z := e) (e := e + 1 + k) r1 r2 (by rw [r4 e (by omega), tz0 e (by omega)]; exact te)
      (r5 (e - 1) (by omega) (by omega) (by rw [tz0 _ (by omega)]; exact z6 _ (by omega) (by omega))) (by omega)
      (fun x x1 x2 => by
        rw [r4 x (by omega), tz0 x (by omega)]
        have := k2 (x - (e + 1)).toNat (Nat.zero_le _) (by omega)
        rw [show e + 1 + ((x - (e + 1)).toNat : ℤ) = x by omega] at this
        exact (T.pur x (by omega)).resolve_left this) (by rw [r4 _ (by omega), tz0 _ (by omega)]; exact k1) n1 (by omega)
    rw [T.g.ov n1 T.h1] at this
    omega
  · exact absurd te d3
end M16x12.F
