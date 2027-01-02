import IntermediateMachine.Blocks.Local
import IntermediateMachine.Blocks.Lists
/-! From a configuration of `M` to a configuration of `N`: write the block of every cell. -/
namespace IntermediateMachine.Blocks

variable {a b n k : ℕ}

section
variable (enc : Fin (b + 1) → List (Fin (k + 1))) (start : Fin a → Fin n × Bool)

/-- the encoding of a configuration; the head is put on the entry cell of its block -/
def encC (c : Cfg a b) : Cfg n k :=
  bif (start c.1).2 then
    ((start c.1).1, (enc c.2.2.1).reverse.tail ++ c.2.1.flatMap (fun x => (enc x).reverse), (enc c.2.2.1).reverse.headI,
      c.2.2.2.flatMap enc)
  else ((start c.1).1, c.2.1.flatMap (fun x => (enc x).reverse), (enc c.2.2.1).headI,
      (enc c.2.2.1).tail ++ c.2.2.2.flatMap enc)

theorem headI_tail {S : Type} [Inhabited S] {l : List S} (h : l ≠ []) (X : List S) : l.headI :: (l.tail ++ X) = l ++ X := by
  cases l with
  | nil => exact absurd rfl h
  | cons => rfl

variable {enc start} {B : ℕ} (hB : 0 < B) (hE : ∀ s, (enc s).length = B) (hE0 : enc 0 = List.replicate B 0)
include hB hE hE0

theorem cell_encC (c : Cfg a b) (j : ℤ) (i : ℕ) (hi : i < B) :
    cell (encC enc start c) (-((posN B (start c.1).2 : ℕ) : ℤ) + B * j + i) = (enc (cell c j)).getD i 0 := by
  obtain ⟨q, L, s, R⟩ := c
  have hne : ∀ s, enc s ≠ [] := fun s h => by have := hE s; rw [h] at this; simp at this; omega
  have hg : ∀ i, (enc 0).getD i 0 = 0 := fun i => by rw [hE0]; simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  have hgr : ∀ i, (enc 0).reverse.getD i 0 = 0 := fun i => by rw [hE0, List.reverse_replicate]; rw [← hE0]; exact hg i
  have hEr : ∀ s, (enc s).reverse.length = B := fun s => by rw [List.length_reverse, hE]
  have FR := getD_flatMap enc 0 0 B hE hg
  have FL := getD_flatMap (fun x => (enc x).reverse) 0 0 B hEr hgr
  have hrev : ∀ s, (enc s).reverse.getD (B - 1 - i) 0 = (enc s).getD i 0 := fun s => getD_reverse' _ _ (hE s) hi
  simp only
  generalize hu : (-((posN B (start q).2 : ℕ) : ℤ) + B * j + i) = u
  cases hs : (start q).2 with
  | false =>
    simp only [encC, hs, Bool.cond_false]
    simp only [posN, hs, Bool.false_eq_true, ite_false, Nat.cast_zero, neg_zero, zero_add] at hu
    rcases j with jn | jn
    · simp only [Int.ofNat_eq_natCast] at hu ⊢
      have e1 : ((B * jn : ℕ) : ℤ) = B * jn := by simp
      rw [cellR _ (by omega), cellR _ (by omega), headI_tail (hne s)]
      simp only
      rw [show u.toNat = B * jn + i by omega, show (jn : ℤ).toNat = jn by omega]
      exact FR (s :: R) jn i hi
    · have e1 : ((B * jn : ℕ) : ℤ) = B * jn := by simp
      have e2 : (B : ℤ) * Int.negSucc jn = -(B * jn) - B := by rw [Int.negSucc_eq, Int.mul_neg, Int.mul_add, Int.mul_one]; omega
      rw [e2] at hu
      rw [cellL _ (by omega), cellL _ (by omega)]
      rw [show (-u).toNat = (B * jn + (B - 1 - i)) + 1 by omega, show (-Int.negSucc jn).toNat = jn + 1 by omega]
      simp only [List.getD_cons_succ]
      rw [FL L jn (B - 1 - i) (by omega), hrev]
  | true =>
    simp only [encC, hs, Bool.cond_true]
    simp only [posN, hs, ite_true] at hu
    have hB1 : ((B - 1 : ℕ) : ℤ) = B - 1 := by omega
    have hl : (enc s).reverse.headI :: ((enc s).reverse.tail ++ L.flatMap fun x => (enc x).reverse) =
        (s :: L).flatMap fun x => (enc x).reverse := by
      rw [headI_tail (by simpa using hne s)]; rfl
    rcases j with (_ | jn) | jn
    · simp only [Int.ofNat_eq_natCast, Nat.cast_zero, mul_zero, add_zero] at hu ⊢
      rw [cellL _ (by omega), cellL _ (by omega), hl]
      rw [show (-u).toNat = B * 0 + (B - 1 - i) by omega, show (-((0 : ℕ) : ℤ)).toNat = 0 by omega]
      simp only
      rw [FL (s :: L) 0 (B - 1 - i) (by omega), hrev]
    · simp only [Int.ofNat_eq_natCast] at hu ⊢
      have e1 : ((B * jn : ℕ) : ℤ) = B * jn := by simp
      have e2 : (B : ℤ) * ((jn + 1 : ℕ) : ℤ) = B * jn + B := by simp [Int.mul_add]
      rw [e2] at hu
      rw [cellR _ (by omega), cellR _ (by omega)]
      rw [show u.toNat = (B * jn + i) + 1 by omega, show (((jn + 1 : ℕ) : ℤ)).toNat = jn + 1 by omega]
      simp only [List.getD_cons_succ]
      exact FR R jn i hi
    · have e1 : ((B * jn : ℕ) : ℤ) = B * jn := by simp
      have e2 : (B : ℤ) * Int.negSucc jn = -(B * jn) - B := by rw [Int.negSucc_eq, Int.mul_neg, Int.mul_add, Int.mul_one]; omega
      rw [e2] at hu
      rw [cellL _ (by omega), cellL _ (by omega), hl]
      have e3 : B * (jn + 1) = B * jn + B := Nat.mul_succ B jn
      rw [show (-u).toNat = B * (jn + 1) + (B - 1 - i) by omega, show (-Int.negSucc jn).toNat = jn + 1 by omega]
      rw [FL (s :: L) (jn + 1) (B - 1 - i) (by omega), hrev]

theorem blk_encC (c : Cfg a b) (j : ℤ) :
    blk B (cell (encC enc start c)) (-((posN B (start c.1).2 : ℕ) : ℤ) + B * j) = enc (cell c j) := by
  apply List.ext_getElem (by rw [blk_length, hE])
  intro i h1 _
  rw [blk_length] at h1
  have := cell_encC (start := start) hB hE hE0 c j i h1
  simp only [blk, List.getElem_map, List.getElem_range]
  rw [this, List.getD_eq_getElem _ _ (by rw [hE]; exact h1)]

end

end IntermediateMachine.Blocks
