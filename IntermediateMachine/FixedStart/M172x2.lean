import IntermediateMachine.FixedStart.M172x2Table
/-! # The 172-state, 2-symbol machine on all words over `{0, 1}`, fixed start state

Only check 1 (simulation) is needed: whatever the input word is, its blocks of 4 cells decode to a word for the 16 x 12
machine. The same table, with a separate blank symbol that is read as `0` and never written, is a 3-symbol machine. -/
namespace IntermediateMachine.M172x2
open Blocks FixedStart

theorem cell_wordCfg {a b : ℕ} (q : Fin a) (w : List (Fin (b + 1))) (i : ℤ) :
    cell (wordCfg q w) i = if 0 ≤ i then w.getD i.toNat 0 else 0 := by
  by_cases h : 0 ≤ i
  · rw [ite_eq_left h, cellR _ h]
    cases w with
    | nil => cases i.toNat <;> simp [wordCfg, List.headI] <;> rfl
    | cons s w => simp [wordCfg, List.headI]
  · rw [ite_eq_right h, cellL _ (by omega)]
    obtain ⟨k, hk⟩ : ∃ k, (-i).toNat = k + 1 := ⟨(-i).toNat - 1, by omega⟩
    rw [hk]; simp [wordCfg]

def g (x : Fin 2 × Fin 2 × Fin 2 × Fin 2) : Fin 12 := M187x2.dec [x.1, x.2.1, x.2.2.1, x.2.2.2]
/-- the word of the 16 x 12 machine read in `w` -/
def chunk (w : List (Fin 2)) : List (Fin 12) :=
  (List.range (w.length + 1)).map fun i =>
    g (w.getD (4 * i) 0, w.getD (4 * i + 1) 0, w.getD (4 * i + 2) 0, w.getD (4 * i + 3) 0)

theorem getD_ge (w : List (Fin 2)) {i : ℕ} (h : w.length ≤ i) : w.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem chunk_getD (w : List (Fin 2)) (i : ℕ) : (chunk w).getD i 0 =
    g (w.getD (4 * i) 0, w.getD (4 * i + 1) 0, w.getD (4 * i + 2) 0, w.getD (4 * i + 3) 0) := by
  by_cases h : i < w.length + 1
  · simp only [chunk, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h, Option.map_some, Option.getD_some]
  · rw [getD_ge w (by omega), getD_ge w (by omega), getD_ge w (by omega), getD_ge w (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [chunk]; omega)]
    decide +kernel

theorem words_iff (w : List (Fin 2)) : Halts N (wordCfg q0 w) ↔ Halts M16x12.M (wordCfg 8 (chunk w)) := by
  have r : Blocks.Rel 4 M187x2.dec ent ⟨8, 0, cell (wordCfg (8 : Fin 16) (chunk w))⟩ ⟨q0, 0, cell (wordCfg q0 w)⟩ := by
    refine ⟨0, false, (by decide +kernel : ent 8 false = some q0), by simp [posN], fun j => ?_⟩
    have hb : blk 4 (cell (wordCfg q0 w)) (0 + (4 : ℕ) * j) = [cell (wordCfg q0 w) (4 * j), cell (wordCfg q0 w) (4 * j + 1),
        cell (wordCfg q0 w) (4 * j + 2), cell (wordCfg q0 w) (4 * j + 3)] := by
      simp [blk, List.range_succ]
    show M187x2.dec (blk 4 (cell (wordCfg q0 w)) (0 + (4 : ℕ) * j)) = cell (wordCfg 8 (chunk w)) j
    rw [hb]
    simp only [cell_wordCfg]
    by_cases h : 0 ≤ j
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
      rw [ite_eq_left h, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      rw [show ((n : ℤ)).toNat = n by omega, chunk_getD, show (4 * (n : ℤ)).toNat = 4 * n by omega,
        show (4 * (n : ℤ) + 1).toNat = 4 * n + 1 by omega, show (4 * (n : ℤ) + 2).toNat = 4 * n + 2 by omega,
        show (4 * (n : ℤ) + 3).toNat = 4 * n + 3 by omega]
      rfl
    · rw [ite_eq_right h, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      decide +kernel
  exact (rel0_halts _ (rel0_view _)).trans ((rel_hal (by decide) check1_ok r).symm.trans (rel0_halts M16x12.M (rel0_view (wordCfg (8 : Fin 16) (chunk w)))).symm)

/-- the code of a word, and its decoding gives the word back followed by blanks -/
theorem getD_code : ∀ (v : List (Fin 12)) (i : ℕ), g ((word187 v).getD (4 * i) 0, (word187 v).getD (4 * i + 1) 0,
    (word187 v).getD (4 * i + 2) 0, (word187 v).getD (4 * i + 3) 0) = v.getD i 0
  | [], i => by simp only [word187, List.flatMap_nil, List.getD_nil]; decide +kernel
  | s :: v, i => by
    have hl : ∀ s : Fin 12, M187x2.enc s = [(M187x2.enc s).getD 0 0, (M187x2.enc s).getD 1 0, (M187x2.enc s).getD 2 0, (M187x2.enc s).getD 3 0] := by
      decide +kernel
    have hd : ∀ s : Fin 12, g ((M187x2.enc s).getD 0 0, (M187x2.enc s).getD 1 0, (M187x2.enc s).getD 2 0, (M187x2.enc s).getD 3 0) = s := by
      decide +kernel
    have e : word187 (s :: v) = (M187x2.enc s).getD 0 0 :: (M187x2.enc s).getD 1 0 :: (M187x2.enc s).getD 2 0 ::
        (M187x2.enc s).getD 3 0 :: word187 v := by
      show M187x2.enc s ++ word187 v = _
      conv_lhs => rw [hl s]
      rfl
    cases i with
    | zero => rw [e]; exact hd s
    | succ i =>
      rw [e, show 4 * (i + 1) = 4 * i + 1 + 1 + 1 + 1 by ring]
      exact getD_code v i

theorem code_iff (v : List (Fin 12)) : Halts N (wordCfg q0 (word187 v)) ↔ Halts M16x12.M (wordCfg 8 v) := by
  rw [words_iff, rel0_halts M16x12.M (rel0_view _), rel0_halts M16x12.M (rel0_view (wordCfg (8 : Fin 16) v))]
  have : cell (wordCfg (8 : Fin 16) (chunk (word187 v))) = cell (wordCfg (8 : Fin 16) v) := by
    funext i
    rw [cell_wordCfg, cell_wordCfg, chunk_getD, getD_code]
  rw [this]; rfl

theorem wordCfg_prim {a b : ℕ} (q : Fin a) : Primrec fun w : List (Fin (b + 1)) => wordCfg q w :=
  (Primrec.const _).pair ((Primrec.const _).pair ((Primrec.list_headI.of_eq fun l => by cases l <;> rfl).pair Primrec.list_tail))

theorem chunk_prim : Primrec chunk := by
  have hg : ∀ c : ℕ, Primrec fun x : List (Fin 2) × ℕ => x.1.getD (4 * x.2 + c) 0 := fun c =>
    (Primrec.list_getD (0 : Fin 2)).comp Primrec.fst
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd) (Primrec.const c))
  exact Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.list_length))
    ((Primrec.dom_finite g).comp ((hg 0).pair ((hg 1).pair ((hg 2).pair (hg 3))))).to₂

theorem main {P : List (Fin 2) → Prop} (hP : ∀ w, P w ↔ Halts N (wordCfg q0 w)) :
    Intermediate {n : ℕ | ∃ w, Encodable.decode (α := List (Fin 2)) n = some w ∧ P w} := by
  refine intermediate_between ?_ ?_
  · obtain ⟨x0, hx0⟩ := exists_not_halts16
    refine code_le (α := List (Fin 2)) (P := P) ?_ x0 hx0
    refine ManyOneReducible.trans ⟨fun w => wordCfg 8 (chunk w), ((wordCfg_prim 8).comp chunk_prim).to_comp, fun w => ?_⟩
      (to_code (Halts M16x12.M))
    exact (hP w).trans (words_iff w)
  · refine ManyOneReducible.trans ?_ (to_code P)
    refine ⟨fun x => word187 (word16 x.unpair.2 (x.unpair.1 - 1)), Primrec.to_comp ?_, fun x => ?_⟩
    · have h1 : Primrec fun x : ℕ => word16 x.unpair.2 (x.unpair.1 - 1) :=
        Primrec.list_cons.comp (Primrec.const _) (Primrec.list_append.comp
          ((rep_prim 6).comp (Primrec.snd.comp Primrec.unpair)) (Primrec.list_cons.comp (Primrec.const _)
          ((rep_prim 2).comp (Primrec.succ.comp (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 1))))))
      exact Primrec.list_flatMap h1 ((Primrec.dom_finite M187x2.enc).comp Primrec.snd).to₂
    · show M22x18.A x.unpair ↔ P _
      rw [hP, code_iff, word16_iff]
      exact (A_pred _ _).symm

/-! ### a separate blank: tape symbols 0 = blank, 1 = `0`, 2 = `1` -/
def pi (s : Fin 3) : Fin 2 := if s = 2 then 1 else 0
def up (s : Fin 2) : Fin 3 := if s = 1 then 2 else 1
/-- the 3-symbol machine: the blank is read as `0` -/
def N3 : TM 172 2 := fun q s => (N q (pi s)).map fun x => (up x.1, x.2)
/-- it never writes the blank -/
theorem N3_never_blank : ∀ q s x, N3 q s = some x → x.1 ≠ 0 := by
  intro q s x h
  obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.1 h
  show up y.1 ≠ 0
  generalize y.1 = z
  revert z; decide

def R3 (x : FC (Fin 172) (Fin 3)) (y : FC (Fin 172) (Fin 2)) : Prop := x.q = y.q ∧ x.p = y.p ∧ ∀ i, pi (x.T i) = y.T i

theorem words3_iff (w : List (Fin 2)) : Halts N3 (wordCfg q0 (w.map up)) ↔ Halts N (wordCfg q0 w) := by
  rw [rel0_halts N3 (rel0_view _), rel0_halts N (rel0_view _)]
  have pu : ∀ s, pi (up s) = s := by decide
  have st : ∀ x y, R3 x y → (fstep N3 x = none ∧ fstep N y = none) ∨
      ∃ x' y', fstep N3 x = some x' ∧ fstep N y = some y' ∧ R3 x' y' := by
    rintro ⟨q, p, T⟩ ⟨q', p', T'⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    subst h1 h2
    cases h : N q (T' p) with
    | none => left; simp [fstep, N3, h3, h]
    | some z =>
      right
      obtain ⟨y, d, r⟩ := z
      refine ⟨_, _, by simp only [fstep, N3, h3, h, Option.map_some]; rfl, by simp only [fstep, h]; rfl, rfl, rfl, fun i => ?_⟩
      simp only [Function.update_apply]
      split
      · exact pu y
      · exact h3 i
  refine exists_congr fun m => haltsIn_iff_of_bisim R3 (fun c f r => ?_) (fun c f c' r s => ?_) (fun c f f' r s => ?_) m _ _
    ⟨rfl, rfl, fun i => ?_⟩
  · rcases st _ _ r with ⟨h1, h2⟩ | ⟨c', f', h1, h2, _⟩ <;> simp [h1, h2]
  · rcases st _ _ r with ⟨h1, h2⟩ | ⟨c'', f', h1, h2, h3⟩
    · rw [h1] at s; cases s
    · rw [h1] at s; cases s; exact ⟨f', h2, h3⟩
  · rcases st _ _ r with ⟨h1, h2⟩ | ⟨c', f'', h1, h2, h3⟩
    · rw [h2] at s; cases s
    · rw [h2] at s; cases s; exact ⟨c', h1, h3⟩
  · show pi (cell (wordCfg q0 (w.map up)) i) = cell (wordCfg q0 w) i
    rw [cell_wordCfg, cell_wordCfg]
    split
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases w[i.toNat]? with
      | none => rfl
      | some s => exact pu s
    · rfl

end M172x2

/-- **172 states, tape symbols 0 (blank) and 1, inputs: all words over `{0, 1}`, fixed start state.** -/
theorem machine172x2_words_intermediate : Intermediate (WordSet M172x2.N M172x2.q0) := M172x2.main fun _ => Iff.rfl

/-- **172 states, input symbols 0 and 1, and a separate blank that is never written, fixed start state.** -/
theorem machine172_separate_blank_intermediate : Intermediate {n : ℕ | ∃ w : List (Fin 2),
    Encodable.decode n = some w ∧ Halts M172x2.N3 (wordCfg M172x2.q0 (w.map M172x2.up))} :=
  M172x2.main M172x2.words3_iff

end IntermediateMachine
