import IntermediateMachine.Blocks.Local
import IntermediateMachine.Blocks.Lists
/-! From any configuration of `N` in an entry state to a configuration of `M`: cut the tape into blocks so that
the head is on the entry cell of its block, and decode every block. -/
namespace IntermediateMachine.Blocks

variable {a b n k : ℕ}

section
variable (dec : List (Fin (k + 1)) → Fin (b + 1)) (B : ℕ)

/-- block number `j` of `l`, read forwards -/
def fw (l : List (Fin (k + 1))) (j : ℕ) : List (Fin (k + 1)) := (List.range B).map fun i => l.getD (B * j + i) 0
/-- block number `j` of `l`, read backwards (for the left part of a tape) -/
def bw (l : List (Fin (k + 1))) (j : ℕ) : List (Fin (k + 1)) := (List.range B).map fun i => l.getD (B * j + (B - 1 - i)) 0

/-- decoding with the head on the entry cell `side` of its block, in source state `q` -/
def decSide (q : Fin a) (side : Bool) (c : Cfg n k) : Cfg a b :=
  bif side then
    (q, (List.range c.2.1.length).map (fun j => dec (bw B (c.2.2.1 :: c.2.1) (j + 1))), dec (bw B (c.2.2.1 :: c.2.1) 0),
      (List.range c.2.2.2.length).map (fun j => dec (fw B c.2.2.2 j)))
  else (q, (List.range c.2.1.length).map (fun j => dec (bw B c.2.1 j)), dec (fw B (c.2.2.1 :: c.2.2.2) 0),
      (List.range c.2.2.2.length).map (fun j => dec (fw B (c.2.2.1 :: c.2.2.2) (j + 1))))

variable {dec B}

theorem fw_zero {l : List (Fin (k + 1))} {j : ℕ} (h : l.length ≤ B * j) : fw B l j = List.replicate B 0 := by
  apply List.ext_getElem (by simp [fw])
  intro i h1 _
  simp only [fw, List.getElem_map, List.getElem_range, List.getElem_replicate]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show l.length ≤ B * j + i by omega)]

theorem bw_zero {l : List (Fin (k + 1))} {j : ℕ} (h : l.length ≤ B * j) : bw B l j = List.replicate B 0 := by
  apply List.ext_getElem (by simp [bw])
  intro i h1 _
  simp only [bw, List.getElem_map, List.getElem_range, List.getElem_replicate]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show l.length ≤ B * j + (B - 1 - i) by omega)]

theorem getD_map_range_of {S : Type} {m : ℕ} {f : ℕ → S} {d : S} (h : ∀ j, m ≤ j → f j = d) (j : ℕ) :
    ((List.range m).map f).getD j d = f j := by
  rw [getD_map_range]; split
  · rfl
  · exact (h j (by omega)).symm

variable (hB : 0 < B) (hdec0 : dec (List.replicate B 0) = 0)
include hB hdec0

theorem blk_decSide (q : Fin a) (side : Bool) (c : Cfg n k) (j : ℤ) :
    dec (blk B (cell c) (-((posN B side : ℕ) : ℤ) + B * j)) = cell (decSide dec B q side c) j := by
  obtain ⟨z, L, s, R⟩ := c
  have le_mul : ∀ m, m ≤ B * m := fun m => Nat.le_mul_of_pos_left m hB
  generalize ho : (-((posN B side : ℕ) : ℤ) + B * j) = o
  cases side with
  | false =>
    simp only [decSide, Bool.cond_false]
    simp only [posN, Bool.false_eq_true, ite_false] at ho
    rcases j with jn | jn
    · simp only [Int.ofNat_eq_natCast] at ho ⊢
      have e : blk B (cell (z, L, s, R)) (B * jn) = fw B (s :: R) jn := by
        refine List.map_congr_left fun i hi => ?_
        rw [List.mem_range] at hi
        have e1 : ((B * jn : ℕ) : ℤ) = B * jn := by simp
        rw [cellR _ (by omega)]
        simp only
        rw [show (↑B * ↑jn + (i : ℤ)).toNat = B * jn + i by omega]
      rw [show o = B * (jn : ℤ) by omega, e, cellR _ (by omega), show (jn : ℤ).toNat = jn by omega]
      cases jn with
      | zero => rfl
      | succ m =>
        simp only [List.getD_cons_succ]
        rw [getD_map_range_of]
        intro j hj
        rw [fw_zero (by simp; have := le_mul (j + 1); omega), hdec0]
    · have e2 : (B : ℤ) * Int.negSucc jn = -(B * jn) - B := by
        rw [Int.negSucc_eq, Int.mul_neg, Int.mul_add, Int.mul_one]; omega
      have e1 : ((B * jn : ℕ) : ℤ) = B * jn := by simp
      rw [e2] at ho
      have e : blk B (cell (z, L, s, R)) (-(↑B * ↑jn) - ↑B) = bw B L jn := by
        refine List.map_congr_left fun i hi => ?_
        rw [List.mem_range] at hi
        rw [cellL _ (by omega)]
        simp only
        rw [show (-(-(↑B * ↑jn) - ↑B + (i : ℤ))).toNat = (B * jn + (B - 1 - i)) + 1 by omega]
        rfl
      rw [show o = -(↑B * ↑jn) - ↑B by omega, e, cellL _ (by omega), show (-Int.negSucc jn).toNat = jn + 1 by omega]
      simp only [List.getD_cons_succ]
      rw [getD_map_range_of]
      intro j hj
      rw [bw_zero (by have := le_mul j; omega), hdec0]
  | true =>
    simp only [decSide, Bool.cond_true]
    simp only [posN, ite_true] at ho
    have hB1 : ((B - 1 : ℕ) : ℤ) = B - 1 := by omega
    rcases j with (_ | m) | jn
    · simp at ho
      have e : blk B (cell (z, L, s, R)) (-((B - 1 : ℕ) : ℤ)) = bw B (s :: L) 0 := by
        refine List.map_congr_left fun i hi => ?_
        rw [List.mem_range] at hi
        rw [cellL _ (by omega)]
        simp only
        rw [show (-(-((B - 1 : ℕ) : ℤ) + (i : ℤ))).toNat = B * 0 + (B - 1 - i) by omega]
      rw [show o = -((B - 1 : ℕ) : ℤ) by omega, e, cellL (x := Int.ofNat 0) _ (Int.le_refl 0)]
      rfl
    · simp only [Int.ofNat_eq_natCast] at ho ⊢
      have e1 : ((B * m : ℕ) : ℤ) = B * m := by simp
      have e2 : (B : ℤ) * ((m + 1 : ℕ) : ℤ) = B * m + B := by simp [Int.mul_add]
      rw [e2] at ho
      have e : blk B (cell (z, L, s, R)) (-((B - 1 : ℕ) : ℤ) + (↑B * ↑m + ↑B)) = fw B R m := by
        refine List.map_congr_left fun i hi => ?_
        rw [List.mem_range] at hi
        rw [cellR _ (by omega)]
        simp only
        rw [show (-((B - 1 : ℕ) : ℤ) + (↑B * ↑m + ↑B) + (i : ℤ)).toNat = (B * m + i) + 1 by omega]
        rfl
      rw [show o = -((B - 1 : ℕ) : ℤ) + (↑B * ↑m + ↑B) by omega, e, cellR _ (by omega),
        show (((m + 1 : ℕ) : ℤ)).toNat = m + 1 by omega]
      simp only [List.getD_cons_succ]
      rw [getD_map_range_of]
      intro j hj
      rw [fw_zero (by have := le_mul j; omega), hdec0]
    · have e2 : (B : ℤ) * Int.negSucc jn = -(B * jn) - B := by
        rw [Int.negSucc_eq, Int.mul_neg, Int.mul_add, Int.mul_one]; omega
      have e1 : ((B * jn : ℕ) : ℤ) = B * jn := by simp
      have e3 : B * (jn + 1) = B * jn + B := Nat.mul_succ B jn
      rw [e2] at ho
      have e : blk B (cell (z, L, s, R)) (-((B - 1 : ℕ) : ℤ) + (-(↑B * ↑jn) - ↑B)) = bw B (s :: L) (jn + 1) := by
        refine List.map_congr_left fun i hi => ?_
        rw [List.mem_range] at hi
        rw [cellL _ (by omega)]
        simp only
        rw [show (-(-((B - 1 : ℕ) : ℤ) + (-(↑B * ↑jn) - ↑B) + (i : ℤ))).toNat = B * (jn + 1) + (B - 1 - i) by omega]
      rw [show o = -((B - 1 : ℕ) : ℤ) + (-(↑B * ↑jn) - ↑B) by omega, e, cellL _ (by omega),
        show (-Int.negSucc jn).toNat = jn + 1 by omega]
      simp only [List.getD_cons_succ]
      rw [getD_map_range_of]
      intro j hj
      rw [bw_zero (by simp; have := le_mul (j + 1); omega), hdec0]

end

end IntermediateMachine.Blocks
