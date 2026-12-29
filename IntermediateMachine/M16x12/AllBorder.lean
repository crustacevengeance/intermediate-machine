import IntermediateMachine.M16x12.AllMain
/-! What is needed for the border to be fixed. -/

namespace M16x12All
open M16x12Left
open M16x12Digit hiding seg

def okB (q : Fin 16) (s : Fin 12) : Bool :=
  match M q s with | some (y, _, _) => (y == 8 || y == 10) || (q == 9 && s == 8) | none => true
theorem okB_chk : ∀ q s, (s = 8 ∨ s = 10) → okB q s = true := by decide

section
variable {q : Nat → Fin 16} {h : Nat → Int} {τ : Nat → Int → Fin 12}

theorem border_stable (R : Run q h τ) {T0 : Nat} {p : Int} (h0 : τ T0 p = 8 ∨ τ T0 p = 10)
    (hA1 : ∀ n, T0 ≤ n → h n = p → q n = 9 → τ n p = 8 → False) : ∀ k, τ (T0 + k) p = 8 ∨ τ (T0 + k) p = 10 := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    rw [← Nat.add_assoc]
    obtain ⟨y, d, hM, hτ, _⟩ := R (T0 + k)
    by_cases e : h (T0 + k) = p
    · rw [hτ, e, upd_eq]
      rw [e] at hM
      have := okB_chk (q (T0 + k)) _ ih
      simp only [okB, hM, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at this
      rcases this with (e1 | e1) | ⟨e2, e3⟩
      · exact .inl e1
      · exact .inr e1
      · exact absurd (hA1 _ (by omega) e e2 e3) id
    · rw [hτ, upd_ne _ _ (Ne.symm e)]; exact ih

theorem no_O_left (R : Run q h τ) (hC : HC q h τ) (hp : ∀ n, τ n 0 = 8 ∨ τ n 0 = 10) {lam : Int} (hlam : lam ≤ 0)
    (h0 : h 0 = 0) (hs : ∀ x, x < lam → τ 0 x = 0) : ∀ n, h n < 0 → q n ≠ 14 := by
  intro n hn e
  rcases ((inv_allG R hC hp hlam h0 hs) n).2 hn with ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1 | e1, _⟩ | ⟨e1, _⟩ <;>
    rw [e1] at e <;> exact absurd e (by decide)
end
end M16x12All
