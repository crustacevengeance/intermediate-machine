import IntermediateMachine.M16x12.AllZone
import IntermediateMachine.M16x12.LeftWall
/-! The top zone for this case. -/

namespace M16x12All
open M16x12Left
open M16x12Digit hiding seg

section
variable {q : Nat → Fin 16} {h : Nat → Int} {τ : Nat → Int → Fin 12}

theorem inv0G {lam : Int} (hlam : lam ≤ 0) {q0 : Fin 16} {t : Int → Fin 12} (hs : ∀ x, x < lam → t x = 0) :
    InvG lam q0 t 0 :=
  ⟨⟨lam, Int.le_refl _, by omega, hs, fun x h1 h2 => absurd h2 (by omega)⟩, fun e => absurd e (by omega)⟩

theorem inv_allG (R : Run q h τ) (hC : HC q h τ) (hp : ∀ n, τ n 0 = 8 ∨ τ n 0 = 10) {lam : Int} (hlam : lam ≤ 0)
    (h0 : h 0 = 0) (hs : ∀ x, x < lam → τ 0 x = 0) : ∀ n, InvG lam (q n) (τ n) (h n) := by
  intro n
  induction n with
  | zero => rw [h0]; exact inv0G hlam hs
  | succ n ih => exact inv_stepG R hC hp hlam n ih

theorem left_posH {lam : Int} {T : Nat} (C : Ctx q h τ lam T) (hp : ∀ n, τ n 0 = 8 ∨ τ n 0 = 10)
    (nodig : ∀ x, lam ≤ x → x < 0 → isDg (τ T x) = false) :
    ∃ m, ∀ n, m ≤ n → h n = 0 → q n = 14 → τ n 0 = 10 → Clean (τ n) := by
  have R := C.R
  by_cases hall : ∀ x, lam ≤ x → x < 0 → rkD (τ T x) = 2
  · refine ⟨T, fun n hn _ _ _ => ?_⟩
    obtain ⟨m, hm, _, hb, hr⟩ := (C.hI n).1
    have := C.hlam
    refine ⟨m, by omega, fun x h1 h2 => ?_, hb⟩
    by_cases hx : x < lam
    · exact hr x h1 hx
    · exact C.ru hn (by omega) h2 (hall x (by omega) h2)
  have ex : ∃ x, lam ≤ x ∧ x < 0 ∧ rkD (τ T x) ≠ 2 := Classical.byContradiction fun hc =>
    hall fun x h1 h2 => Classical.byContradiction fun e => hc ⟨x, h1, h2, e⟩
  obtain ⟨γ, g1, g2, g3, g4⟩ := max_case (fun x => rkD (τ T x) ≠ 2) lam ex
  have Fγ : ∀ n, T ≤ n → rkD (τ n γ) ≠ 2 := fun n hn => by rw [C.hT n hn γ g1 g2]; exact g3
  have Fru : ∀ n, T ≤ n → ∀ x, γ < x → x < 0 → isRu (τ n x) = true := fun n hn x h1 h2 =>
    C.ru hn (by omega) h2 (Classical.byContradiction (g4 x h1 h2))
  by_cases hneg : ∀ n, T ≤ n → h n < 0
  · exact ⟨T, fun n hn e => absurd e (by have := hneg n hn; omega)⟩
  have : ∃ T1, T ≤ T1 ∧ 0 ≤ h T1 := Classical.byContradiction fun hc =>
    hneg fun n hn => Classical.byContradiction fun e => hc ⟨n, hn, by omega⟩
  obtain ⟨T1, hT1, hh1⟩ := this

  have noI : ∀ k, q (T1 + k) = 8 → γ < h (T1 + k) → h (T1 + k) < 0 → False := by
    intro k
    induction k with
    | zero => intro _ _ e; rw [Nat.add_zero] at e; omega
    | succ k ih =>
      intro hq h1 h2
      obtain ⟨y, d, hM, hτ, hh⟩ := R (T1 + k)
      rw [← Nat.add_assoc] at hq h1 h2
      rw [hq] at hM
      rcases toI hM with e | ⟨e, rfl⟩
      · cases d with
        | true =>
          simp only [ite_true] at hh
          by_cases hg : γ < h (T1 + k)
          · exact ih e hg (by omega)
          · have eg : h (T1 + k) = γ := by omega
            rw [e] at hM
            have ru := I_rightH _ _ hM
            apply Fγ (T1 + k + 1) (by omega)
            rw [hτ, ← eg, upd_eq]; exact rkD_of_ru ru
        | false =>
          simp only [Bool.false_eq_true, ite_false] at hh
          by_cases hs : h (T1 + k) < 0
          · exact ih e (by omega) hs
          · have e0 : h (T1 + k) = 0 := by omega
            rw [e] at hM
            have := hp (T1 + k); rw [← e0] at this
            exact I_border this hM
      · simp only [Bool.false_eq_true, ite_false] at hh
        by_cases hs : h (T1 + k) < 0
        · have := Fru (T1 + k) (by omega) _ (by omega) hs; rw [e] at this; exact absurd this (by decide)
        · have e0 : h (T1 + k) = 0 := by omega
          have := hp (T1 + k); rw [← e0, e] at this; exact absurd this (by decide)
  have noI' : ∀ n, T1 ≤ n → q n = 8 → γ + 1 ≤ h n → h n < 0 → False := fun n hn hq h1 h2 => by
    have := noI (n - T1); rw [Nat.add_sub_cancel' hn] at this; exact this hq (by omega) h2
  obtain ⟨T2, hT2, iFix⟩ := C.ifreeze (T0 := T1) (L := γ + 1) (a := 0) (Int.le_refl _) (C.noNewI (Int.le_refl _) noI')

  have trap : ∀ k, T2 ≤ k → h k = 0 → h (k + 1) = -1 → q (k + 1) = 9 → ∀ n, k < n → h n < 0 := by
    intro k hk e0 e1 qk
    have W := C.walk (T2 := T2) (t := k + 1) (p := -1) (L0 := γ + 1) (by omega) qk e1
      (fun m hm x h1 h2 => Fru m (by omega) x (by omega) (by omega))
      (fun m hm x h1 h2 => iFix m hm x h1 (by omega))
    let j0 := (-1 - γ).toNat
    obtain ⟨wq, wh⟩ := W j0 (by omega)
    have wh' : h (k + 1 + j0) = γ := by rw [wh]; omega
    have tT : T ≤ k + 1 + j0 := by omega
    have hab : τ (k + 1 + j0) γ ≠ 3 ∧ τ (k + 1 + j0) γ ≠ 4 :=
      ⟨fun e => C.hC _ wq (by omega) (.inl (by rw [wh']; exact e)), fun e => C.hC _ wq (by omega) (.inr (by rw [wh']; exact e))⟩
    have nr : isRu (τ (k + 1 + j0) γ) = false := by
      cases e : isRu (τ (k + 1 + j0) γ)
      · rfl
      · exact absurd (rkD_of_ru e) (Fγ _ tT)
    have nd : isDg (τ (k + 1 + j0) γ) = false := by
      cases e : isDg (τ (k + 1 + j0) γ)
      · rfl
      · have u := C.hT _ tT γ g1 g2; rw [rkD_of_dg _ e] at u
        have := nodig γ g1 g2; rw [rkD_dg u.symm] at this; cases this
    obtain ⟨y, d, hM, hτ, hh⟩ := R (k + 1 + j0)
    rw [wq, wh'] at hM
    rcases J_nrG _ nr nd hab.1 hab.2 with e | cj | e
    · exfalso
      rw [e, M_9_0] at hM
      simp only [Option.some.injEq, Prod.mk.injEq] at hM
      obtain ⟨rfl, _, _⟩ := hM
      apply Fγ (k + 1 + j0 + 1) (by omega)
      rw [hτ, wh', upd_eq]; rfl
    · rw [J_cj _ cj] at hM
      simp only [Option.some.injEq, Prod.mk.injEq] at hM
      obtain ⟨_, rfl, _⟩ := hM
      simp only [Bool.false_eq_true, ite_false, wh'] at hh
      have r0 : rkD (τ T γ) = 0 := by rw [← C.hT _ tT γ g1 g2]; exact rkD_of_cj _ cj
      have P := C.trap g1 g2 r0 (t0 := k + 1 + j0 + 1) (by omega) hh
      intro n hn
      by_cases kk : n ≤ k + 1 + j0
      · have := (W (n - (k + 1)) (by omega)).2
        rw [Nat.add_sub_cancel' (by omega)] at this
        rw [this]; omega
      · have := P (n - (k + 1 + j0 + 1))
        rw [Nat.add_sub_cancel' (by omega)] at this
        rcases this with e | ⟨e, _⟩ <;> omega
    · exfalso; rw [e, M_9_10] at hM; cases hM

  by_cases exd : ∃ n1, T2 ≤ n1 ∧ h n1 = 0 ∧ q n1 = 14 ∧ τ n1 0 = 10
  · obtain ⟨n1, d1, d2, d3, d4⟩ := exd
    refine ⟨n1 + 1, fun n hn e0 _ e10 => ?_⟩
    exfalso
    have a8 : τ (n1 + 1) 0 = 8 := by
      obtain ⟨y, d, hM, hτ, _⟩ := R n1
      have d4' : τ n1 (h n1) = 10 := by rw [d2]; exact d4
      rw [d3, d4', M_14_10] at hM
      simp only [Option.some.injEq, Prod.mk.injEq] at hM
      obtain ⟨rfl, _, _⟩ := hM
      rw [hτ, ← d2, upd_eq]
    obtain ⟨j, j1, j2, j3, j4⟩ := crossing (fun n => τ n 0) hp (n1 + 1) a8 (n - (n1 + 1))
      (by show τ _ 0 = 10; rw [Nat.add_sub_cancel' hn]; exact e10)
    have hj : h j = 0 := Classical.byContradiction fun e => by
      rw [unch R (Ne.symm e), j3] at j4; exact absurd j4 (by decide)
    obtain ⟨y, d, hM, hτ, hh⟩ := R j
    rw [hj, j3] at hM
    have hy : y = 10 := by rw [hτ, hj, upd_eq] at j4; exact j4
    have qM := hashMark hM hy
    rw [qM, M_12_8] at hM
    simp only [Option.some.injEq, Prod.mk.injEq] at hM
    obtain ⟨_, rfl, hq1⟩ := hM
    simp only [Bool.false_eq_true, ite_false, hj] at hh
    have := trap j (by omega) hj (by rw [hh]; rfl) hq1.symm n (by omega)
    omega
  · exact ⟨T2, fun n hn e0 e14 e10 => absurd ⟨n, hn, e0, e14, e10⟩ exd⟩

theorem leftG0 (R : Run q h τ) (hC : HC q h τ) (hp : ∀ n, τ n 0 = 8 ∨ τ n 0 = 10) {lam : Int} (hlam : lam ≤ 0)
    (h0 : h 0 = 0) (hs : ∀ x, x < lam → τ 0 x = 0) (nd0 : ∀ x, x < 0 → isDg (τ 0 x) = false) :
    ∃ m, ∀ n, m ≤ n → h n = 0 → q n = 14 → τ n 0 = 10 → Clean (τ n) := by
  have hI := inv_allG R hC hp hlam h0 hs
  have zone : ∀ n, h n < 0 → inZoneG (q n) (τ n (h n)) = true := fun n e => zone_of_StG ((hI n).2 e) e
    (fun e9 => ⟨fun e3 => hC n e9 e (.inl e3), fun e4 => hC n e9 e (.inr e4)⟩)
  have rkst : ∀ n x, x < 0 → rkD (τ n x) ≤ rkD (τ (n + 1) x) := by
    intro n x hx
    by_cases e : x = h n
    · subst e
      obtain ⟨y, d, hM, hτ, _⟩ := R n
      rw [hτ, upd_eq]; exact (rkG_mono (zone n hx) hM).1
    · rw [unch R e]; exact Nat.le_refl _
  have ndall : ∀ k x, x < 0 → isDg (τ k x) = false := by
    intro k
    induction k with
    | zero => exact nd0
    | succ k ih =>
      intro x hx
      by_cases e : x = h k
      · subst e
        obtain ⟨y, d, hM, hτ, _⟩ := R k
        rw [hτ, upd_eq]
        cases dy : isDg y
        · rfl
        · have := (rkG_mono (zone k hx) hM).2.1 dy; rw [ih _ hx] at this; cases this
      · rw [unch R e]; exact ih x hx
  obtain ⟨T, -, hT⟩ := freeze (fun n x => rkD (τ n x)) 4 (fun n x => rkD_le _) 0 lam (fun n x _ _ hx => rkst n x hx)
  exact left_posH ⟨R, hC, hI, hT, hlam⟩ hp (fun x _ hx => ndall T x hx)

theorem hc_wall (hC : HC q h τ) {T0 : Nat} {w : Int} (hw : ∀ n, T0 ≤ n → w < h n) :
    HC (fun n => q (n + T0)) (fun n => h (n + T0)) (wallAt τ T0 w) := by
  intro n e1 e2 e3
  have hn := hw (n + T0) (by omega)
  simp only at e1 e2 e3
  rw [wall_hi hn] at e3
  exact hC (n + T0) e1 e2 e3

theorem contactG (R : Run q h τ) (hC : HC q h τ) (NL : NoLoop2 q h τ) {T0 : Nat} (hp : ∀ n, T0 ≤ n → τ n 0 = 8 ∨ τ n 0 = 10)
    (h0 : h T0 = 0) {w : Int} (hw0 : w < 0)
    (hzd : ∀ x, w < x → x < 0 → isDg (τ T0 x) = false) (hw : ∀ n, T0 ≤ n → w < h n) :
    ∃ m, ∀ n, m ≤ n → ¬ (h n = 0 ∧ q n = 14 ∧ τ n 0 = 10) := by
  obtain ⟨m, hm⟩ := leftG0 (run_wall R hw) (hc_wall hC hw)
    (fun n => by rw [wall_hi hw0]; exact hp (n + T0) (by omega)) (lam := w) (by omega) (by simpa using h0)
    (fun x hx => by simp [wallAt, hx])
    (fun x hx => by
      simp only [wallAt]
      by_cases a : x < w
      · simp [a]; rfl
      · by_cases b : x = w
        · simp [a, b]; rfl
        · simp [a, b]; exact hzd x (by omega) hx)
  refine ⟨m + T0, fun n hn ⟨e1, e2, e3⟩ => ?_⟩
  obtain ⟨e, he, h1, h2⟩ := hm (n - T0) (by omega) (by rw [Nat.sub_add_cancel (by omega)]; exact e1)
    (by show q (n - T0 + T0) = 14; rw [Nat.sub_add_cancel (by omega)]; exact e2)
    (by rw [wall_hi hw0, Nat.sub_add_cancel (by omega)]; exact e3)
  by_cases a : e ≤ w
  · have := h1 w a hw0; simp [wallAt] at this; exact absurd this (by decide)
  · have := h2 w (by omega); simp [wallAt] at this
end
end M16x12All
