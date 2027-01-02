import IntermediateMachine.Blocks.Basic
/-! A machine run inside one block of `B` cells, and the simulation of a machine by blocks. -/
namespace IntermediateMachine.Blocks
open Function

variable {n k : ℕ}

/-- the block of `B` cells starting at `o` -/
def blk {S : Type} (B : ℕ) (T : ℤ → S) (o : ℤ) : List S := (List.range B).map fun i : ℕ => T (o + (i : ℤ))

theorem blk_length {S : Type} (B : ℕ) (T : ℤ → S) (o : ℤ) : (blk B T o).length = B := by simp [blk]

theorem blk_getD {B : ℕ} {T : ℤ → Fin (k + 1)} {o : ℤ} {p : ℕ} (hp : p < B) : (blk B T o).getD p 0 = T (o + p) := by
  simp [blk, List.getD_eq_getElem?_getD, hp]

theorem blk_update {B : ℕ} {T : ℤ → Fin (k + 1)} {o : ℤ} {p : ℕ} (hp : p < B) (y : Fin (k + 1)) :
    blk B (update T (o + p) y) o = (blk B T o).set p y := by
  apply List.ext_getElem (by simp [blk])
  intro i h1 h2
  simp only [blk, List.length_map, List.length_range] at h1
  simp only [blk, List.getElem_map, List.getElem_range, List.getElem_set]
  by_cases hi : p = i
  · subst hi; simp
  · rw [ite_eq_right hi, update_of_ne (by omega)]

theorem blk_congr {S : Type} {B : ℕ} {T T' : ℤ → S} {o : ℤ} (h : ∀ i, o ≤ i → i < o + B → T i = T' i) :
    blk B T o = blk B T' o := by
  unfold blk
  refine List.map_congr_left fun i hi => h _ (by omega) ?_
  simp at hi; omega

/-- cell of the block where the head enters: side `false` = leftmost, `true` = rightmost -/
def posN (B : ℕ) (side : Bool) : ℕ := if side then B - 1 else 0

/-- result of a run inside a block -/
inductive LR (S Q : Type)
  | halt
  | exit (d : Bool) (w : List S) (z : Q)
  | stuck

/-- run of `N` on the word `w` (a block), head at `p`, at most `f` steps -/
def lrun (N : TM n k) (B : ℕ) : ℕ → Fin n → List (Fin (k + 1)) → ℕ → LR (Fin (k + 1)) (Fin n)
  | 0, _, _, _ => .stuck
  | f + 1, s, w, p =>
    match N s (w.getD p 0) with
    | none => .halt
    | some (y, d, z) =>
      if d then (if p + 1 < B then lrun N B f z (w.set p y) (p + 1) else .exit true (w.set p y) z)
      else (if p = 0 then .exit false (w.set p y) z else lrun N B f z (w.set p y) (p - 1))

/-- what a local run says about the global run -/
def Spec (N : TM n k) (B : ℕ) (f : ℕ) (o : ℤ) (s : Fin n) (p : ℕ) (T : ℤ → Fin (k + 1)) :
    LR (Fin (k + 1)) (Fin n) → Prop
  | .halt => ∃ t y, t ≤ f ∧ Reach (fstep N) t ⟨s, o + p, T⟩ y ∧ fstep N y = none
  | .exit d w z => ∃ t T', 1 ≤ t ∧ t ≤ f ∧ Reach (fstep N) t ⟨s, o + p, T⟩ ⟨z, if d then o + B else o - 1, T'⟩ ∧
      blk B T' o = w ∧ ∀ i, (i < o ∨ o + B ≤ i) → T' i = T i
  | .stuck => True

theorem lrun_spec (N : TM n k) (B : ℕ) : ∀ f s p (o : ℤ) (T : ℤ → Fin (k + 1)), p < B →
    Spec N B f o s p T (lrun N B f s (blk B T o) p) := by
  intro f
  induction f with
  | zero => intro s p o T _; trivial
  | succ f ih =>
    intro s p o T hp
    have hr : (blk B T o).getD p 0 = T (o + p) := blk_getD hp
    unfold lrun
    rw [hr]
    cases hN : N s (T (o + p)) with
    | none => exact ⟨0, _, by omega, .zero, by simp [fstep, hN]⟩
    | some v =>
      obtain ⟨y, d, z⟩ := v
      have hs : fstep N ⟨s, o + p, T⟩ = some ⟨z, if d then o + p + 1 else o + p - 1, update T (o + p) y⟩ := by
        simp [fstep, hN]
      have hb := blk_update (T := T) (o := o) hp y
      have hout : ∀ i, (i < o ∨ o + B ≤ i) → update T (o + p) y i = T i := fun i hi =>
        update_of_ne (by omega) _ _
      cases d with
      | true =>
        simp only [ite_true] at hs ⊢
        by_cases hp1 : p + 1 < B
        · rw [ite_eq_left hp1, ← hb]
          have := ih z (p + 1) o (update T (o + p) y) hp1
          generalize lrun N B f z (blk B (update T (o + p) y) o) (p + 1) = r at this
          cases r with
          | halt =>
            obtain ⟨t, y', ht, h1, h2⟩ := this
            exact ⟨t + 1, y', by omega, .succ hs (by push_cast at h1 ⊢; rwa [← add_assoc] at h1), h2⟩
          | exit d' w' z' =>
            obtain ⟨t, T', ht1, ht2, h1, h2, h3⟩ := this
            refine ⟨t + 1, T', by omega, by omega, .succ hs (by push_cast at h1; rwa [← add_assoc] at h1), h2,
              fun i hi => (h3 i hi).trans (hout i hi)⟩
          | stuck => trivial
        · rw [ite_eq_right hp1]
          refine ⟨1, _, le_rfl, by omega, .succ hs (by rw [show o + p + 1 = o + B by omega]; exact .zero), hb, hout⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hs ⊢
        by_cases hp0 : p = 0
        · rw [ite_eq_left hp0]
          subst hp0
          refine ⟨1, _, le_rfl, by omega, .succ hs (by convert (Reach.zero (σ := fstep N)) using 3; simp), ?_, hout⟩
          simpa using hb
        · rw [ite_eq_right hp0, ← hb]
          have := ih z (p - 1) o (update T (o + p) y) (by omega)
          have e : o + p - 1 = o + ((p - 1 : ℕ) : ℤ) := by omega
          generalize lrun N B f z (blk B (update T (o + p) y) o) (p - 1) = r at this
          cases r with
          | halt =>
            obtain ⟨t, y', ht, h1, h2⟩ := this
            exact ⟨t + 1, y', by omega, .succ hs (by rw [e]; exact h1), h2⟩
          | exit d' w' z' =>
            obtain ⟨t, T', ht1, ht2, h1, h2, h3⟩ := this
            refine ⟨t + 1, T', by omega, by omega, .succ hs (by rw [e]; exact h1), h2,
              fun i hi => (h3 i hi).trans (hout i hi)⟩
          | stuck => trivial

end IntermediateMachine.Blocks
