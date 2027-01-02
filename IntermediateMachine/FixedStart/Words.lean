import IntermediateMachine.FewSymbols.Main
/-! # Fixed start state, inputs = finite words

The machine is started in ONE fixed state, head on the first cell of the input word, all other cells blank.
For the 187-state, 2-symbol machine, started in state 116, the set of words that lead to halting has intermediate
degree. -/
namespace IntermediateMachine
open Blocks M16x12
open M22x18 (A ASet)

/-- start configuration on a word: state `q`, head on the first cell, blanks elsewhere -/
def wordCfg {a b : ℕ} (q : Fin a) (w : List (Fin (b + 1))) : Cfg a b := (q, [], w.headD 0, w.tail)

/-- the (codes of the) finite words from which `M`, started in state `q`, halts -/
def WordSet {a b : ℕ} (M : TM a b) (q : Fin a) : Set ℕ :=
  {x | ∃ w : List (Fin (b + 1)), Encodable.decode x = some w ∧ Halts M (wordCfg q w)}

namespace FixedStart
section sweep
variable {a b : ℕ}
/-- head on the first letter of `W`, `L` on the left (nearest first) -/
def cR (q : Fin a) (L W : List (Fin (b + 1))) : Cfg a b := (q, L, W.headD 0, W.tail)
/-- head on the first letter of `W`, which is read leftwards; `R` on the right -/
def cL (q : Fin a) (W R : List (Fin (b + 1))) : Cfg a b := (q, W.tail, W.headD 0, R)

variable {M : TM a b} {q q' : Fin a} {x y : Fin (b + 1)}
theorem rr (h : M q x = some (y, true, q')) (L W) : Reach (step M) 1 (cR q L (x :: W)) (cR q' (y :: L) W) :=
  .succ (by simp [step, cR, h]) .zero
theorem rl (h : M q x = some (y, false, q')) (L W) : Reach (step M) 1 (cR q L (x :: W)) (cL q' L (y :: W)) :=
  .succ (by simp [step, cR, cL, h]) .zero
theorem lr (h : M q x = some (y, true, q')) (L W) : Reach (step M) 1 (cL q (x :: L) W) (cR q' (y :: L) W) :=
  .succ (by simp [step, cR, cL, h]) .zero
theorem ll (h : M q x = some (y, false, q')) (L W) : Reach (step M) 1 (cL q (x :: L) W) (cL q' L (y :: W)) :=
  .succ (by simp [step, cL, h]) .zero

theorem rep_cons (n : ℕ) (y : Fin (b + 1)) (L) : List.replicate n y ++ y :: L = List.replicate (n + 1) y ++ L := by
  rw [List.replicate_succ', List.append_assoc]; rfl

theorem sR (h : M q x = some (y, true, q)) (W) : ∀ n L,
    Reach (step M) n (cR q L (List.replicate n x ++ W)) (cR q (List.replicate n y ++ L) W)
  | 0, L => .zero
  | n + 1, L => by
    have := (rr h L (List.replicate n x ++ W)).trans (sR h W n (y :: L))
    rw [rep_cons, Nat.add_comm] at this
    exact this
theorem sL (h : M q x = some (y, false, q)) (L) : ∀ n W,
    Reach (step M) n (cL q (List.replicate n x ++ L) W) (cL q L (List.replicate n y ++ W))
  | 0, W => .zero
  | n + 1, W => by
    have := (ll h (List.replicate n x ++ L) W).trans (sL h L n (y :: W))
    rw [rep_cons, Nat.add_comm] at this
    exact this

/-- some number of steps -/
def Rch (M : TM a b) (c d : Cfg a b) : Prop := ∃ t, Reach (step M) t c d
theorem Rch.trans {c d e : Cfg a b} (h : Rch M c d) (h' : Rch M d e) : Rch M c e :=
  let ⟨_, h⟩ := h; let ⟨_, h'⟩ := h'; ⟨_, h.trans h'⟩
theorem Rch.iff {c d : Cfg a b} (h : Rch M c d) : Halts M c ↔ Halts M d := let ⟨_, h⟩ := h; h.hal_iff
end sweep

/-- the 16 x 12 machine in state 14 at the right end of `* i^m # 1^n f^c` -/
def cfg16 (s : ℕ × ℕ × ℕ) : Cfg 16 11 :=
  cL 14 (List.replicate s.2.2 6 ++ (List.replicate s.2.1 2 ++ (10 :: (List.replicate s.1 8 ++ [11])))) [0]

theorem findIdx_rep (m : ℕ) : (List.replicate m false ++ [true]).findIdx id = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, List.cons_append, List.findIdx_cons, ih]; rfl

theorem cfg16_iff (m k c : ℕ) : Halts M16x12.M (cfg16 (m, k + 1, c)) ↔ A (k + 1, m) := by
  have h : Rch M16x12.M (cfg16 (m, k + 1, c)) (startCfg (List.replicate m false ++ [true]) k c 0 1) := by
    have h1 := Reach.trans (sL (M := M16x12.M) (q := 14) (x := 6) (y := 6) rfl
      (List.replicate (k + 1) 2 ++ (10 :: (List.replicate m 8 ++ [11]))) c [0])
      ((sL (M := M16x12.M) (q := 14) (x := 2) (y := 1) rfl (10 :: (List.replicate m 8 ++ [11])) (k + 1) _).trans
      (lr (M := M16x12.M) (q := 14) (x := 10) (y := 8) (q' := 0) rfl _ _))
    have e : cR 0 (8 :: (List.replicate m 8 ++ [11])) (List.replicate (k + 1) 1 ++ (List.replicate c 6 ++ [0])) =
        startCfg (List.replicate m false ++ [true]) k c 0 1 := by simp [startCfg, cR, List.replicate_succ]
    exact e ▸ ⟨_, h1⟩
  rw [h.iff, M16x12Half.followsTable _ _ _ _ _ (by simp), findIdx_rep]

/-- the word `* f^m # 1^(k+1)` -/
def word16 (m k : ℕ) : List (Fin 12) := 11 :: (List.replicate m 6 ++ (10 :: List.replicate (k + 1) 2))

theorem word16_iff (m k : ℕ) : Halts M16x12.M (wordCfg 8 (word16 m k)) ↔ A (k + 1, m) := by
  rw [← cfg16_iff m k 0]
  have h := (rr (M := M16x12.M) (q := 8) (x := 11) (y := 11) (q' := 8) rfl [] (List.replicate m 6 ++ (10 :: List.replicate (k + 1) 2))).trans
    ((sR (M := M16x12.M) (q := 8) (x := 6) (y := 8) rfl (10 :: List.replicate (k + 1) 2) m [11]).trans
    ((rr (M := M16x12.M) (q := 8) (x := 10) (y := 10) (q' := 12) rfl _ (List.replicate (k + 1) 2)).trans
    (((List.append_nil (List.replicate (k + 1) (2 : Fin 12))) ▸ sR (M := M16x12.M) (q := 12) (x := 2) (y := 2) rfl [] (k + 1)
      (10 :: (List.replicate m 8 ++ [11]))).trans
    (rl (M := M16x12.M) (q := 12) (x := 0) (y := 0) (q' := 14) rfl _ []))))
  exact Rch.iff ⟨_, h⟩

theorem A_zero (m : ℕ) : ¬ A (0, m) := fun h => by have := h.1; simp at this
theorem A_one (m : ℕ) : ¬ A (1, m) := fun h => by have := h.1; simp at this
theorem A_pred (n m : ℕ) : A (n - 1 + 1, m) ↔ A (n, m) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; exact ⟨fun h => (A_one m h).elim, fun h => (A_zero m h).elim⟩
  · rw [Nat.sub_add_cancel h]

theorem rep_prim {σ : Type} [Primcodable σ] (s : σ) : Primrec fun m : ℕ => List.replicate m s :=
  (Primrec.list_map Primrec.list_range (Primrec.const s).to₂).of_eq fun m => by simp

/-- The set A, and that the halting set of the 16 x 12 machine reduces to it. -/
theorem haltSet16_le_A : (· ∈ HaltSet M16x12.M) ≤₀ (· ∈ ASet) := by
  have hd := M22x18.degreA_of_univ M22x18.univ
  have hnc := hd.2.1
  have e1 : ∃ x, x ∈ ASet := by
    by_contra h
    push Not at h
    exact hnc ((ComputablePred.computable_iff.2 ⟨fun _ => false, Computable.const _, by funext x; simp [h x]⟩))
  have e0 : ∃ x, ¬ x ∈ ASet := by
    by_contra h
    push Not at h
    exact hnc ((ComputablePred.computable_iff.2 ⟨fun _ => true, Computable.const _, by funext x; simp [h x]⟩))
  obtain ⟨x1, hx1⟩ := e1
  obtain ⟨x0, hx0⟩ := e0
  exact Blocks.code_le (halts_le M16x12Half.followsTable sorting hx0 hx1) x0 hx0

/-- A set between A and the halting set of the 16 x 12 machine has intermediate degree. -/
theorem intermediate_between {S : Set ℕ} (h1 : (· ∈ S) ≤₀ (· ∈ HaltSet M16x12.M)) (h2 : (· ∈ ASet) ≤₀ (· ∈ S)) :
    Intermediate S :=
  intermediate_of_equiv machine16x12_intermediate h1 (haltSet16_le_A.trans h2)

theorem exists_not_halts16 : ∃ x0, x0 ∉ HaltSet M16x12.M := by
  by_contra h
  push Not at h
  exact machine16x12_intermediate.2.1
    (ComputablePred.computable_iff.2 ⟨fun _ => true, Computable.const _, by funext x; simp [h x]⟩)

/-! ### the 187-state machine on words -/
/-- the block code of a word -/
def word187 (w : List (Fin 12)) : List (Fin 2) := w.flatMap M187x2.enc

theorem enc_word (w : List (Fin 12)) (hw : w ≠ []) :
    encC M187x2.enc M187x2.start (wordCfg (b := 11) 8 w) = wordCfg (b := 1) 116 (word187 w) := by
  cases w with
  | nil => exact absurd rfl hw
  | cons s w =>
    have h : ∀ s : Fin 12, M187x2.enc s ≠ [] := by decide +kernel
    obtain ⟨u, v, e⟩ := List.exists_cons_of_ne_nil (h s)
    simp [encC, wordCfg, word187, e, show M187x2.start 8 = (116, false) from rfl, List.headI]

end FixedStart
open FixedStart

/-- **The 187-state, 2-symbol machine, started in the fixed state 116 with its head on the first cell of the input word:
the set of words on which it halts has a degree strictly between `0` and `0'`.** -/
theorem machine187x2_words_intermediate : Intermediate (WordSet M187x2.N 116) := by
  refine intermediate_between ?_ ?_
  · obtain ⟨x0, hx0⟩ := exists_not_halts16
    refine code_le (α := List (Fin 2)) (P := fun w => Halts M187x2.N (wordCfg 116 w)) ?_ x0 hx0
    refine ManyOneReducible.trans ?_ ((halts_m2 M187x2.valid).trans (to_code (Halts M16x12.M)))
    refine ⟨fun w => wordCfg 116 w, Primrec.to_comp ?_, fun _ => Iff.rfl⟩
    exact (Primrec.const _).pair ((Primrec.const _).pair ((Primrec.list_headI.of_eq fun l => by cases l <;> rfl).pair Primrec.list_tail))
  · refine ManyOneReducible.trans ?_ (to_code (fun w : List (Fin 2) => Halts M187x2.N (wordCfg 116 w)))
    refine ⟨fun x => word187 (word16 x.unpair.2 (x.unpair.1 - 1)), Primrec.to_comp ?_, fun x => ?_⟩
    · have h1 : Primrec fun x : ℕ => word16 x.unpair.2 (x.unpair.1 - 1) :=
        Primrec.list_cons.comp (Primrec.const _) (Primrec.list_append.comp
          ((rep_prim 6).comp (Primrec.snd.comp Primrec.unpair)) (Primrec.list_cons.comp (Primrec.const _)
          ((rep_prim 2).comp (Primrec.succ.comp (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 1))))))
      exact Primrec.list_flatMap h1 ((Primrec.dom_finite M187x2.enc).comp Primrec.snd).to₂
    · show A x.unpair ↔ Halts M187x2.N _
      have h : Halts M16x12.M (wordCfg 8 (word16 x.unpair.2 (x.unpair.1 - 1))) ↔
          Halts M187x2.N (encC M187x2.enc M187x2.start (wordCfg 8 (word16 x.unpair.2 (x.unpair.1 - 1)))) :=
        halts_encC M187x2.valid _
      rw [← enc_word _ (by simp [word16])]
      exact ((A_pred _ _).symm.trans (word16_iff _ _).symm).trans h

end IntermediateMachine
