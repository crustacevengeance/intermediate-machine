import IntermediateMachine.M22x18.Term.MainLoop
import IntermediateMachine.A3.Term.Main
/-! # The 1375-bit lambda term computes the set `A` of the 22 x 18 machine
The main theorem `term_computes_A` is at the end of this file. Review `Definitions.lean` and `M22x18/SetA.lean` first. -/
namespace M22x18.Term
open A3.Term
open M22x18 (Cell Cmd haltsBy runGo parse round text X S Mprice xRun finalRun acts inp)

/-! ### Small facts on the definition of `A` -/
/-- A round with a token in the queue does not halt. -/
theorem round_tok : ∀ (cs : List Cmd) (q : List Cell) (u : ℕ), Cell.tok ∈ q → round cs q u ≠ none
  | [], q, u, _ => by simp [M22x18.round]
  | _ :: _, [], _, h => by cases h
  | Cmd.del :: cs, c :: q, u, h => by
    rw [M22x18.round]; split
    · simp
    · rename_i hc
      rcases List.mem_cons.1 h with h | h
      · exact absurd h.symm hc
      · exact round_tok cs q (u + 1) h
  | Cmd.app x :: cs, c :: q, u, h => by
    rw [M22x18.round]; apply round_tok
    split
    · exact List.mem_append_left _ h
    · exact h
/-- Budget 1 (where the definition gives one token) never acts; the term starts at budget 2. -/
theorem not_acts_one (n : ℕ) : ¬ acts n 1 := by
  unfold acts finalRun haltsBy
  rw [runGo]
  have h := round_tok (parse (text n)) (Cell.spec :: List.replicate (inp 1 n) Cell.tok) 0 (by simp [inp])
  split
  · rename_i e; exact absurd e h
  · simp [runGo]
/-- Rows 0 and 1 never act. -/
theorem not_acts_row_zero (t : ℕ) : ¬ acts 0 t := by
  unfold acts finalRun; rw [text_zero, haltsBy_nil]; simp
theorem runGo_row_one : ∀ (f : ℕ) (q : List Cell) (u T : ℕ), runGo [Cmd.app false] (Cell.spec :: q) u T f = none
  | 0, _, _, _ => rfl
  | f + 1, q, u, T => by rw [runGo]; exact runGo_row_one f _ u (T + 1)
theorem not_acts_row_one (t : ℕ) : ¬ acts 1 t := by
  unfold acts finalRun haltsBy; rw [text_one, show parse [true] = [Cmd.app false] from rfl, runGo_row_one]; simp
theorem acts_iff_of_two_le {n t} (h : 2 ≤ t) : acts n t ↔ (finalRun n (S t n) t).isSome = true := by
  unfold acts inp; rw [ite_eq_right (by omega)]

theorem runGo_mono {cs p} : ∀ {f f' q u T}, f ≤ f' → runGo cs q u T f = some p → runGo cs q u T f' = some p := by
  intro f
  induction f with
  | zero => intro f' q u T _ h; cases h
  | succ f ih =>
    intro f' q u T hf h
    obtain ⟨f', rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
    rw [runGo] at h ⊢
    split at h
    · exact h
    · exact ih (by omega) h
theorem Mprice_mono (n) {t t'} (h : t ≤ t') : Mprice t n ≤ Mprice t' n := by
  unfold Mprice
  refine Finset.sup_mono_fun fun x _ => ?_
  cases e : xRun x t with
  | none => simp
  | some p => rw [show xRun x t' = some p from runGo_mono h e]

/-! ### The loop -/
theorem atBudget_not_final {n k f A} (h : AtBudget n k f A) : ¬ Final A := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
  rintro ⟨b, e, hb⟩; cases hb
theorem mem_of_halts {n k} : ∀ i f A, 2 ≤ f → AtBudget n k f A → (∀ t', 1 ≤ t' → t' < f → ¬ acts n t') → Final (run i A) →
    ∃ t, 1 ≤ t ∧ acts n t ∧ (∀ t', 1 ≤ t' → t' < t → ¬ acts n t') ∧ Mprice t n < k + 1 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro f A hf h hb hi
    obtain ⟨_, h2, h3⟩ := budget_step h
    by_cases hp : Mprice f n ≤ k
    · by_cases ha : acts n f
      · exact ⟨f, by omega, ha, hb, by omega⟩
      · obtain ⟨j, hj⟩ := h2 hp (by rw [acts_iff_of_two_le hf] at ha; simpa using ha)
        cases i with
        | zero => exact absurd hi (atBudget_not_final h)
        | succ i =>
          refine ih (i + 1 - (j + 1)) (by omega) (f + 1) _ (by omega) hj (fun t' h1 h2 => ?_) (final_sub hi)
          by_cases e : t' = f
          · exact e ▸ ha
          · exact hb t' h1 (by omega)
    · exact absurd ⟨i, hi⟩ (h3 hp)
theorem halts_of_mem_budget {n k} : ∀ d f A, 2 ≤ f → AtBudget n k f A → acts n (f + d) → Mprice (f + d) n ≤ k → Halts A := by
  intro d
  induction d with
  | zero => intro f A hf h ha hp; exact (budget_step h).1 hp ((acts_iff_of_two_le hf).1 ha)
  | succ d ih =>
    intro f A hf h ha hp
    have hp0 := (Mprice_mono n (show f ≤ f + (d + 1) by omega)).trans hp
    by_cases h0 : acts n f
    · exact (budget_step h).1 hp0 ((acts_iff_of_two_le hf).1 h0)
    · obtain ⟨i, hi⟩ := (budget_step h).2.1 hp0 (by rw [acts_iff_of_two_le hf] at h0; simpa using h0)
      rw [show f + (d + 1) = f + 1 + d by omega] at ha hp
      obtain ⟨j, hj⟩ := ih (f + 1) _ (by omega) hi ha hp
      exact ⟨i + 1 + j, by rwa [run_add]⟩

/-- `mainTerm` applied to `0^n 1 0^k` has a weak head normal form iff `(n, k+1) ∈ A`. -/
theorem mainTerm_computes (n k : ℕ) : HasWHNF (.app mainTerm (listTerm (inputPair n k))) ↔ M22x18.A (n, k + 1) := by
  rw [halts_app mainTerm_closed (listTerm_closed _)]
  obtain ⟨i, hi⟩ := start n k
  rw [Fut.halts_iff ⟨i, rfl⟩]
  unfold M22x18.A
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨t, h1, h2, h3, h4⟩ := mem_of_halts j 2 _ le_rfl hi (fun t' a b => by
      obtain rfl : t' = 1 := by omega
      exact not_acts_one n) hj
    refine ⟨?_, t, h1, h2, h3, h4⟩
    show 2 ≤ n
    match n, h2 with
    | 0, h2 => exact absurd h2 (not_acts_row_zero t)
    | 1, h2 => exact absurd h2 (not_acts_row_one t)
    | n + 2, _ => omega
  · rintro ⟨_, t, h1, h2, _, h4⟩
    have ht : t ≠ 1 := by rintro rfl; exact not_acts_one n h2
    obtain ⟨d, rfl⟩ : ∃ d, t = 2 + d := ⟨t - 2, by omega⟩
    exact halts_of_mem_budget d 2 _ le_rfl hi h2 (Nat.lt_succ_iff.1 h4)

/-- MAIN THEOREM. The string `termString` has 1375 characters and is the code of a closed term `t`. For all `n` and `k`,
`t` applied to the list `0^n 1 0^k` has a weak head normal form iff `(n, k+1) ∈ M22x18.A`. This says nothing about
the bit strings that are not of the form `0^n 1 0^k`. -/
theorem term_computes_A : termString.toList.length = 1375 ∧ ∃ t, IsCode termString t ∧ FreeBelow 0 t ∧
    ∀ n k : ℕ, HasWHNF (.app t (listTerm (List.replicate n false ++ true :: List.replicate k false))) ↔ M22x18.A (n, k + 1) :=
  ⟨termString_length, mainTerm, parse_termString, mainTerm_closed, mainTerm_computes⟩
/-- The same with the set of numbers `{x | A x.unpair}`, which is `M22x18.ASet`. -/
theorem mainTerm_computes_set (n k : ℕ) :
    HasWHNF (.app mainTerm (listTerm (inputPair n k))) ↔ Nat.pair n (k + 1) ∈ {x : ℕ | M22x18.A x.unpair} := by
  rw [mainTerm_computes, Set.mem_ofPred_eq, Nat.unpair_pair]
/-- The pairs `(n, 0)`, which have no input, are not in the set. -/
theorem not_A_zero (n : ℕ) : ¬ M22x18.A (n, 0) := fun ⟨_, _, _, _, _, h⟩ => Nat.not_lt_zero _ h
end M22x18.Term
