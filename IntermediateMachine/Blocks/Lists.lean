import IntermediateMachine.Blocks.Basic
/-! List facts for block codes. -/
namespace IntermediateMachine.Blocks

theorem getD_flatMap {S α : Type} (f : α → List S) (x0 : α) (d : S) (B : ℕ) (hf : ∀ x, (f x).length = B)
    (h0 : ∀ i, (f x0).getD i d = d) : ∀ (l : List α) (j i : ℕ), i < B →
    (l.flatMap f).getD (B * j + i) d = (f (l.getD j x0)).getD i d
  | [], j, i, _ => by have := h0 i; simp only [List.getD_eq_getElem?_getD] at this; simp [this]
  | x :: l, 0, i, hi => by
    rw [List.flatMap_cons, List.getD_append _ _ _ _ (by rw [hf]; omega)]; simp
  | x :: l, j + 1, i, hi => by
    rw [List.flatMap_cons, List.getD_append_right _ _ _ _ (by rw [hf, Nat.mul_succ]; omega), hf,
      show B * (j + 1) + i - B = B * j + i by rw [Nat.mul_succ]; omega]
    exact getD_flatMap f x0 d B hf h0 l j i hi

theorem getD_reverse' {S : Type} (l : List S) (d : S) {B i : ℕ} (hl : l.length = B) (hi : i < B) :
    l.reverse.getD (B - 1 - i) d = l.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_reverse (show B - 1 - i < l.length by omega)]
  congr 2; omega

theorem getD_map_range {S : Type} (m : ℕ) (f : ℕ → S) (d : S) (j : ℕ) :
    ((List.range m).map f).getD j d = if j < m then f j else d := by
  split
  · simp [List.getD_eq_getElem?_getD, *]
  · simp [List.getD_eq_getElem?_getD, *]


end IntermediateMachine.Blocks
