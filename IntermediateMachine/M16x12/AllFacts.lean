import IntermediateMachine.M16x12.AllInvariant
/-! Table facts for this case. -/

namespace M16x12All
open M16x12Left
open M16x12Digit hiding seg

def inZoneG (q : Fin 16) (s : Fin 12) : Bool :=
  (q == 11 || q == 6 || q == 8) || (q == 9 && !(s == 3 || s == 4)) || (q == 1 && isGS s) || (q == 12 && isSG s)

theorem zone_of_StG {q t p} (hs : StG q t p) (hp : p < 0) (hj : q = 9 → t p ≠ 3 ∧ t p ≠ 4) : inZoneG q (t p) = true := by
  rcases hs with ⟨rfl, _⟩ | ⟨rfl, sg⟩ | ⟨rfl, _⟩ | ⟨e, _⟩ | ⟨rfl, sg⟩
  · rfl
  · have := sg p (Int.le_refl _) hp; simp [inZoneG, this]
  · rfl
  · rcases e with rfl | rfl
    · obtain ⟨a, b⟩ := hj rfl; simp [inZoneG, a, b]
    · rfl
  · have := sg p (Int.le_refl _) hp; simp [inZoneG, this]

def okRkG (q : Fin 16) (s : Fin 12) : Bool :=
  match M q s with | some (y, _, _) => decide (rkD s ≤ rkD y) && (!isDg y || isDg s) && (!(y == 10) || s == 10) | none => true
theorem rkG_chk : ∀ q s, inZoneG q s = true → okRkG q s = true := by decide
theorem rkG_mono {q s y d q'} (hz : inZoneG q s = true) (hM : M q s = some (y, d, q')) :
    rkD s ≤ rkD y ∧ (isDg y = true → isDg s = true) ∧ (y = 10 → s = 10) := by
  have := rkG_chk q s hz; simp only [okRkG, hM, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨a1, a2⟩, a3⟩ := this
  refine ⟨a1, fun e => ?_, fun e => ?_⟩
  · simp [e] at a2; exact a2
  · subst e; simpa using a3

def okIG (q : Fin 16) (s : Fin 12) : Bool := match M q s with | some (y, _, _) => !(y == 8 && s != 8) || q == 8 | none => true
theorem IG_chk : ∀ q s, inZoneG q s = true → okIG q s = true := by decide
theorem i_by_IG {q s y d q'} (hz : inZoneG q s = true) (hM : M q s = some (y, d, q')) (hy : y = 8) (hs : s ≠ 8) : q = 8 := by
  have := IG_chk q s hz; simp only [okIG, hM] at this; subst hy; simpa [hs] using this

theorem left_chkG : ∀ q s, inZoneG q s = true → okLeft q s = true := by decide
theorem left_statesG {q s y q'} (hz : inZoneG q s = true) (hM : M q s = some (y, false, q')) :
    q' = 11 ∨ q' = 6 ∨ q' = 9 ∨ q' = 8 := by
  have := left_chkG q s hz; simp only [okLeft, hM] at this; simpa [or_assoc] using this

theorem RtG_chk : ∀ q s, inZoneG q s = true → (q = 9 ∨ q = 8 ∨ q = 12) → okRtD q s = true := by decide
theorem right_JIMG {q s y q'} (hz : inZoneG q s = true) (hq : q = 9 ∨ q = 8 ∨ q = 12) (hM : M q s = some (y, true, q')) :
    q' = 8 ∨ q' = 12 := by
  have := RtG_chk q s hz hq; simp only [okRtD, hM] at this; simpa using this

theorem inZoneG_q : ∀ q s, inZoneG q s = true → q = 11 ∨ q = 6 ∨ q = 8 ∨ q = 9 ∨ q = 1 ∨ q = 12 := by decide
theorem inZoneG_B : ∀ s, inZoneG 1 s = true → isGS s = true := by decide
theorem J_nrG : ∀ s : Fin 12, isRu s = false → isDg s = false → s ≠ 3 → s ≠ 4 → s = 0 ∨ isCJ s = true ∨ s = 10 := by decide
end M16x12All
