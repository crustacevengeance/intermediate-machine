import IntermediateMachine.M16x12.DigitInvariant
/-! Table facts and the sweeping lemma for the class with digits. -/

namespace M16x12Digit
open M16x12Left

def isDg (s : Fin 12) : Bool := s == 1 || s == 2

def rkD (s : Fin 12) : Nat := if isRu s = true then 2 else if isDg s = true then 3 else if s = 10 then 4 else if isCJ s = true then 0 else 1
theorem rkD_le (s : Fin 12) : rkD s ≤ 4 := by revert s; decide
theorem rkD_ru' : ∀ s : Fin 12, rkD s = 2 → isRu s = true := by decide
theorem rkD_ru {s : Fin 12} (h : rkD s = 2) : isRu s = true := rkD_ru' s h
theorem rkD_of_ru' : ∀ s : Fin 12, isRu s = true → rkD s = 2 := by decide
theorem rkD_of_ru {s : Fin 12} (h : isRu s = true) : rkD s = 2 := rkD_of_ru' s h
theorem rkD_dg' : ∀ s : Fin 12, rkD s = 3 → isDg s = true := by decide
theorem rkD_dg {s : Fin 12} (h : rkD s = 3) : isDg s = true := rkD_dg' s h
theorem rkD_of_dg : ∀ s : Fin 12, isDg s = true → rkD s = 3 := by decide
theorem rkD_cj' : ∀ s : Fin 12, rkD s = 0 → isCJ s = true := by decide
theorem rkD_cj {s : Fin 12} (h : rkD s = 0) : isCJ s = true := rkD_cj' s h
theorem rkD_of_cj : ∀ s : Fin 12, isCJ s = true → rkD s = 0 := by decide
theorem K_of_KD : ∀ s : Fin 12, isKD s = true → isDg s = false → s ≠ 10 → isK s = true := by decide
theorem dg_not_ru : ∀ s : Fin 12, isDg s = true → isRu s = false := by decide
theorem GS_not_dg : ∀ s : Fin 12, isGS s = true → isDg s = false := by decide
theorem G_not_dg : ∀ s : Fin 12, isG s = true → isDg s = false := by decide

def inZoneD (q : Fin 16) (s : Fin 12) : Bool :=
  ((q == 11 || q == 6 || q == 9 || q == 8) && isKD s) || (q == 1 && isGS s) || (q == 12 && isSD s)

theorem zone_of_StD {q t p} (hs : StD q t p) (hp : p < 0) : inZoneD q (t p) = true := by
  rcases hs with ⟨rfl, z, _⟩ | ⟨rfl, _, sg⟩ | ⟨rfl, z, _⟩ | ⟨e, z, _⟩ | ⟨rfl, _, sg⟩
  · have := z p hp; simp [inZoneD, this]
  · have := sg p (Int.le_refl _) hp; simp [inZoneD, this]
  · have := z p hp; simp [inZoneD, this]
  · have := ZbD_head z hp; rcases e with rfl | rfl <;> simp [inZoneD, this]
  · have := sg p (Int.le_refl _) hp; simp [inZoneD, this]

def okRkD (q : Fin 16) (s : Fin 12) : Bool :=
  match M q s with | some (y, _, _) => decide (rkD s ≤ rkD y) && (!isDg y || isDg s) && (!(y == 10) || s == 10) | none => true
theorem rkD_chk : ∀ q s, inZoneD q s = true → okRkD q s = true := by decide

theorem rkD_mono {q s y d q'} (hz : inZoneD q s = true) (hM : M q s = some (y, d, q')) :
    rkD s ≤ rkD y ∧ (isDg y = true → isDg s = true) ∧ (y = 10 → s = 10) := by
  have := rkD_chk q s hz; simp only [okRkD, hM, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨a1, a2⟩, a3⟩ := this
  refine ⟨a1, fun e => ?_, fun e => ?_⟩
  · simp [e] at a2; exact a2
  · subst e; simpa using a3

def okID (q : Fin 16) (s : Fin 12) : Bool := match M q s with | some (y, _, _) => !(y == 8 && s != 8) || q == 8 | none => true
theorem ID_chk : ∀ q s, inZoneD q s = true → okID q s = true := by decide
theorem i_by_ID {q s y d q'} (hz : inZoneD q s = true) (hM : M q s = some (y, d, q')) (hy : y = 8) (hs : s ≠ 8) : q = 8 := by
  have := ID_chk q s hz; simp only [okID, hM] at this; subst hy; simpa [hs] using this

def okLeft (q : Fin 16) (s : Fin 12) : Bool := match M q s with | some (_, false, q') => q' == 11 || q' == 6 || q' == 9 || q' == 8 | _ => true
theorem left_chk : ∀ q s, inZoneD q s = true → okLeft q s = true := by decide

theorem left_states {q s y q'} (hz : inZoneD q s = true) (hM : M q s = some (y, false, q')) :
    q' = 11 ∨ q' = 6 ∨ q' = 9 ∨ q' = 8 := by
  have := left_chk q s hz; simp only [okLeft, hM] at this; simpa [or_assoc] using this

theorem dg_read : ∀ q s, isDg s = true → (q = 11 ∨ q = 6 ∨ q = 9 ∨ q = 8) →
    M q s = none ∨ (q = 9 ∧ M q s = some (s, false, 9)) := by decide
theorem I_dg : ∀ s, isDg s = true → M 8 s = none := by decide
theorem ru_cases : ∀ s : Fin 12, s = 0 ∨ isRu s = true → s = 0 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 11 := by decide
theorem J_nrD : ∀ s, isKD s = true → isRu s = false → isDg s = false → s = 0 ∨ isCJ s = true ∨ s = 10 := by decide
theorem GS_ruD : ∀ s : Fin 12, isGS s = true → isRu s = true := by decide
theorem rk2 : ∀ y : Fin 12, 2 ≤ rkD y → isDg y = false → y ≠ 10 → isRu y = true := by decide
theorem I_rightH : ∀ s y : Fin 12, M 8 s = some (y, true, 8) → isRu y = true := by decide
theorem GH_rk0 : ∀ s : Fin 12, isGH s = true → rkD s ≠ 0 := by decide
theorem GH_not_dg : ∀ s : Fin 12, isGH s = true → isDg s = false := by decide
theorem rk34 : ∀ y : Fin 12, 3 ≤ rkD y → isDg y = false → y = 10 := by decide
theorem M_cjD : ∀ s, isCJ s = true → M 12 s = some (0, true, 12) := by decide
theorem M_dg : ∀ s, isDg s = true → M 12 s = some (s, true, 12) := by decide

def okRtD (q : Fin 16) (s : Fin 12) : Bool := match M q s with | some (_, true, q') => q' == 8 || q' == 12 | _ => true
theorem RtD_chk : ∀ q s, inZoneD q s = true → (q = 9 ∨ q = 8 ∨ q = 12) → okRtD q s = true := by decide
theorem right_JIMD {q s y q'} (hz : inZoneD q s = true) (hq : q = 9 ∨ q = 8 ∨ q = 12) (hM : M q s = some (y, true, q')) :
    q' = 8 ∨ q' = 12 := by
  have := RtD_chk q s hz hq; simp only [okRtD, hM] at this; simpa using this

section
variable {q : Nat → Fin 16} {h : Nat → Int} {τ : Nat → Int → Fin 12}

theorem sweep (R : Run q h τ) {a : Int} : ∀ k : Nat, ∀ t x, (a - x).toNat = k → x < a → q t = 8 → h t = x →
    (∀ y, x ≤ y → y < a → τ t y = 0 ∨ isRu (τ t y) = true) → isDg (τ t a) = true → False := by
  intro k
  induction k with
  | zero => intro t x hk hx; omega
  | succ k ih =>
    intro t x hk hx hq hh hc hd
    obtain ⟨y, d, hM, hτ, hh1⟩ := R t
    rw [hq, hh] at hM
    have hs := ru_cases _ (hc x (Int.le_refl _) hx)
    have step : y = 8 ∨ y = 11 → d = true → q (t + 1) = 8 → False := by
      intro hy hd1 hq1
      subst hd1
      simp only [ite_true] at hh1
      rw [hh] at hh1
      have ea : τ (t + 1) a = τ t a := by rw [hτ, upd_ne _ _ (by omega)]
      by_cases e : x + 1 = a
      · obtain ⟨y2, d2, hM2, _, _⟩ := R (t + 1)
        rw [hq1, hh1, e, ea, I_dg _ hd] at hM2; cases hM2
      · refine ih (t + 1) (x + 1) (by omega) (by omega) hq1 hh1 (fun z h1 h2 => ?_) (by rw [ea]; exact hd)
        rw [hτ, upd_ne _ _ (by omega)]; exact hc z (by omega) h2
    rcases hs with e | e | e | e | e <;> rw [e] at hM <;> simp at hM
    · obtain ⟨rfl, rfl, hq1⟩ := hM; exact step (.inl rfl) rfl hq1.symm
    · obtain ⟨rfl, rfl, hq1⟩ := hM; exact step (.inl rfl) rfl hq1.symm
    · obtain ⟨rfl, rfl, hq1⟩ := hM; exact step (.inr rfl) rfl hq1.symm
end
end M16x12Digit
