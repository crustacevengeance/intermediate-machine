import IntermediateMachine.M16x12.AllTop
/-! Cleaning of the left side for this case. -/

namespace M16x12All
open M16x12Left
open M16x12Digit hiding seg

section
variable {q : Nat → Fin 16} {h : Nat → Int} {τ : Nat → Int → Fin 12}

theorem leftG (R : Run q h τ) (NL : NoLoop2 q h τ) (hC : HC q h τ) (hp : ∀ n, τ n 0 = 8 ∨ τ n 0 = 10) {lam : Int} (hlam : lam ≤ 0)
    (h0 : h 0 = 0) (hs : ∀ x, x < lam → τ 0 x = 0) :
    ∃ m, ∀ n, m ≤ n → h n = 0 → q n = 14 → τ n 0 = 10 → Clean (τ n) := by
  have hI := inv_allG R hC hp hlam h0 hs
  have zone : ∀ n, h n < 0 → inZoneG (q n) (τ n (h n)) = true := fun n e => zone_of_StG ((hI n).2 e) e
    (fun e9 => ⟨fun e3 => hC n e9 e (.inl e3), fun e4 => hC n e9 e (.inr e4)⟩)
  have unch : ∀ {n : Nat} {x : Int}, x ≠ h n → τ (n + 1) x = τ n x := fun {n x} hx => by
    obtain ⟨_, _, _, hτ, _⟩ := R n; rw [hτ, upd_ne _ _ hx]
  have rkst : ∀ n x, x < 0 → rkD (τ n x) ≤ rkD (τ (n + 1) x) := by
    intro n x hx
    by_cases e : x = h n
    · subst e
      obtain ⟨y, d, hM, hτ, _⟩ := R n
      rw [hτ, upd_eq]; exact (rkG_mono (zone n hx) hM).1
    · rw [unch e]; exact Nat.le_refl _
  have rkt : ∀ x, x < 0 → ∀ k, rkD (τ 0 x) ≤ rkD (τ k x) := by
    intro x hx k
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => exact Nat.le_trans ih (rkst k x hx)
  obtain ⟨T, -, hT⟩ := freeze (fun n x => rkD (τ n x)) 4 (fun n x => rkD_le _) 0 lam (fun n x _ _ hx => rkst n x hx)
  have C : Ctx q h τ lam T := ⟨R, hC, hI, hT, hlam⟩
  by_cases hd : ∃ x, lam ≤ x ∧ x < 0 ∧ isDg (τ T x) = true
  ·
    have allEsc : ∀ k : Nat, ∀ a, (a - lam).toNat ≤ k → lam ≤ a → a < 0 → isDg (τ T a) = true → Esc h a := by
      intro k
      induction k with
      | zero =>
        intro a hk h1 h2 h3
        have ea : a = lam := by omega
        exact C.ZL h1 h2 h3 (lo := lam - 1) (by omega) (fun x h4 h5 => absurd h5 (by omega)) (.inr rfl)
      | succ k ih =>
        intro a hk h1 h2 h3
        by_cases ex : ∃ x, lam ≤ x ∧ x < 0 ∧ (x < a ∧ isDg (τ T x) = true)
        · obtain ⟨w, w1, w2, ⟨w3, w4⟩, w5⟩ := max_case (fun x => x < a ∧ isDg (τ T x) = true) lam ex
          have Ew := ih w (by omega) w1 w2 w4
          exact C.ZL h1 h2 h3 (lo := w) w3
            (fun x h4 h5 => by
              cases e : isDg (τ T x)
              · rfl
              · exact absurd ⟨h5, e⟩ (w5 x h4 (by omega)))
            (.inl ⟨w1, w4, Ew⟩)
        · exact C.ZL h1 h2 h3 (lo := lam - 1) (by omega)
            (fun x h4 h5 => by
              cases e : isDg (τ T x)
              · rfl
              · exact absurd ⟨x, by omega, by omega, h5, e⟩ ex)
            (.inr rfl)
    obtain ⟨d1, d11, d12, d13, d14⟩ := max_case (fun x => isDg (τ T x) = true) lam hd
    obtain ⟨Td, hTd⟩ := allEsc _ d1 (Nat.le_refl _) d11 d12 d13
    have dgp : ∀ n, T ≤ n → isDg (τ n d1) = true := fun n hn => C.dg hn d11 d12 d13
    by_cases hab : ∃ T', max T Td ≤ T' ∧ d1 < h T'
    · obtain ⟨T', hT', hh'⟩ := hab
      have stays : ∀ k, d1 < h (T' + k) := by
        intro k
        induction k with
        | zero => exact hh'
        | succ k ih =>
          rw [← Nat.add_assoc]
          obtain ⟨y, d, hM, hτ0, hh⟩ := R (T' + k)
          refine Classical.byContradiction fun hc => ?_
          have e1 : h (T' + k + 1) = d1 := by cases d <;> simp at hh <;> omega
          have e0 : h (T' + k) = d1 + 1 := by cases d <;> simp at hh <;> omega
          have dfalse : d = false := by cases d <;> simp at hh <;> first | rfl | omega
          subst dfalse

          have qs : q (T' + k + 1) = 11 ∨ q (T' + k + 1) = 6 ∨ q (T' + k + 1) = 9 ∨ q (T' + k + 1) = 8 := by
            by_cases hn : h (T' + k) < 0
            · exact left_statesG (zone _ hn) hM
            · have e00 : h (T' + k) = 0 := by omega
              have hs0 := hp (T' + k); rw [← e00] at hs0
              have hp1 := hp (T' + k + 1)
              rw [hτ0, show (0 : Int) = h (T' + k) from e00.symm, upd_eq] at hp1
              rcases left_border hs0 hM hp1 with e | e | e
              · exact .inl e
              · exact .inr (.inr (.inl e))
              · exact .inr (.inl e)
          have dg := dgp (T' + k + 1) (by omega)
          obtain ⟨y2, d2, hM2, _, hh2⟩ := R (T' + k + 1)
          rw [e1] at hM2
          rcases dg_read _ _ dg qs with n1 | ⟨q9, n1⟩
          · rw [n1] at hM2; cases hM2
          · rw [n1] at hM2
            simp only [Option.some.injEq, Prod.mk.injEq] at hM2
            obtain ⟨_, rfl, _⟩ := hM2
            simp only [Bool.false_eq_true, ite_false, e1] at hh2
            exact hTd _ (by omega) e1 hh2
      by_cases exd : ∃ T0, T' ≤ T0 ∧ h T0 = 0 ∧ q T0 = 14 ∧ τ T0 0 = 10
      · obtain ⟨T0, t1, t2, _, _⟩ := exd
        obtain ⟨m, hm⟩ := contactG R hC NL (T0 := T0) (fun n _ => hp n) t2 (w := d1) d12
          (fun x h1 h2 => by
            cases e : isDg (τ T0 x)
            · rfl
            · have u := hT T0 (by omega) x (by omega) h2
              rw [rkD_of_dg _ e] at u
              exact absurd (rkD_dg u.symm) (d14 x h1 h2))
          (fun n hn => by have := stays (n - T'); rwa [Nat.add_sub_cancel' (by omega)] at this)
        exact ⟨m, fun n hn e1 e2 e3 => absurd ⟨e1, e2, e3⟩ (hm n hn)⟩
      · exact ⟨T', fun n hn e1 e2 e3 => absurd ⟨n, hn, e1, e2, e3⟩ exd⟩
    · refine ⟨max T Td, fun n hn e1 _ _ => absurd ⟨n, hn, by omega⟩ hab⟩
  ·
    have nd0 : ∀ x, x < 0 → isDg (τ 0 x) = false := by
      intro x hx
      by_cases xl : x < lam
      · rw [hs x xl]; rfl
      · cases e : isDg (τ 0 x)
        · rfl
        · have u := rkt x hx T
          rw [rkD_of_dg _ e] at u
          have := rkD_le (τ T x)
          have v : rkD (τ T x) = 3 ∨ rkD (τ T x) = 4 := by omega
          rcases v with v | v
          · exact absurd ⟨x, by omega, hx, rkD_dg v⟩ hd
          ·
            exfalso
            have : ∀ k, isDg (τ k x) = true := by
              intro k
              induction k with
              | zero => exact e
              | succ k ih =>
                by_cases ex : x = h k
                · subst ex
                  obtain ⟨y, d, hM, hτ, _⟩ := R k
                  rw [hτ, upd_eq]
                  have hm := rkG_mono (zone k hx) hM
                  have r3 := rkD_of_dg _ ih
                  have := hm.1; rw [r3] at this
                  cases dy : isDg y
                  · have := hm.2.2 (rk34 y this dy)
                    rw [this] at ih; exact absurd ih (by decide)
                  · rfl
                · rw [unch ex]; exact ih
            have := rkD_of_dg _ (this T); omega
    exact leftG0 R hC hp hlam h0 hs nd0
end
end M16x12All
