import IntermediateMachine.A3.Term.RowLoop
/-! # The 1010-bit lambda term computes `A₃`
The main theorem `term_computes_A₃` is at the end of this file. Its definitions are in `Definitions.lean`
(review that file first), `A3/Machine.lean` and `A3/Rows.lean`. -/
namespace A3.Term
open A3 (Tm State HaltsWithin read mach A₃)
open A3.Rows (cnt price chg acts)
open PoC (lg)

theorem rowNumber_surj : ∀ N x, 2 ^ N ≤ x → x < 2 ^ (N + 1) → ∃ c : List Bool, c.length = N ∧ rowNumber c = x := by
  intro N
  induction N with
  | zero => intro x h1 h2; exact ⟨[], rfl, by simp at h1 h2; simp [rowNumber]; omega⟩
  | succ N ih =>
    intro x h1 h2
    rw [pow_succ] at h1 h2
    obtain ⟨c, h, e⟩ := ih (x / 2) (by omega) (by omega)
    refine ⟨c ++ [decide (x % 2 = 1)], by simp [h], ?_⟩
    unfold rowNumber at e ⊢
    rw [List.foldl_append, e]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h] <;> omega
theorem rowNumber_bounds (c : List Bool) : 2 ^ c.length ≤ rowNumber c ∧ rowNumber c < 2 ^ (c.length + 1) := by
  obtain ⟨r, h, e⟩ := foldl_bits c
  unfold rowNumber; rw [e, pow_succ]; omega

theorem changes_iff (n : List Bool) (k : ℕ) : changes (2 ^ n.length) k ↔ chg mach (rowNumber n) k := by
  have key : ∀ x, StopsAt (read x, []) k ↔ mach.hx x k = true ∧ ∀ t' < k, mach.hx x t' = false := by
    intro x; simp [StopsAt, mach]
  unfold changes chg Rows.D
  rw [lg_rowNumber]
  constructor
  · rintro ⟨c, h, a⟩
    have := rowNumber_bounds c
    rw [h] at this
    exact ⟨rowNumber c, this.2, this.1, (key _).1 a⟩
  · rintro ⟨x, h2, h1, a⟩
    obtain ⟨c, h, rfl⟩ := rowNumber_surj _ x h1 h2
    exact ⟨c, h, (key _).2 a⟩

theorem price_le (x t) : price mach x t ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => rw [price]; split <;> omega
theorem price_mono (x) {t t'} (h : t ≤ t') : price mach x t ≤ price mach x t' := by
  induction t', h using Nat.le_induction with
  | base => exact le_rfl
  | succ t' _ ih =>
    refine ih.trans ?_
    rw [price]; split
    · exact (price_le x t').trans (Nat.le_succ _)
    · exact le_rfl

/-- The state of the loop at tick `t`, for the row `x` and the number `m`. -/
def AtTick (x m t : ℕ) (A : St) : Prop :=
  ∃ st, (∀ s, HaltsWithin st s ↔ HaltsWithin (read x, [.num (cnt mach x t)]) (t - price mach x t + s)) ∧
    Loop (read x) st (cnt mach x t) (m - t) (fun i => chg mach x (t + i)) A

theorem atTick_step {x m t A} (h : AtTick x m t A) (hp : price mach x t ≤ m) :
    (acts mach x t → Halts A) ∧ (¬ acts mach x t →
      (price mach x (t + 1) ≤ m → Fut1 A (AtTick x m (t + 1))) ∧ (¬ price mach x (t + 1) ≤ m → ¬ Halts A)) := by
  obtain ⟨st, h1, h2⟩ := h
  have ha : acts mach x t ↔ HaltsWithin st 0 := by
    rw [h1]; simp [acts, mach]
  rw [ha]
  refine ⟨loop_halts h2, fun h0 => ?_⟩
  obtain ⟨st', h3, h4, h5, h6⟩ := loop_tick h2 h0
  have hg : (fun i => chg mach x (t + (i + 1))) = fun i => chg mach x (t + 1 + i) := by
    funext i; rw [show t + (i + 1) = t + 1 + i by omega]
  have hle := price_le x t
  by_cases hc : chg mach x t
  · have e1 : price mach x (t + 1) = t + 1 := by rw [price, ite_eq_left hc]
    have e2 : cnt mach x (t + 1) = cnt mach x t + 1 := by rw [cnt, ite_eq_left hc]
    rw [e1]
    refine ⟨fun hm => ?_, fun hm => h6 hc (by omega)⟩
    obtain ⟨n, hn⟩ := h5 hc (by omega)
    refine ⟨n, (read x, [.num (cnt mach x t + 1)]), fun s => ?_, ?_⟩
    rotate_left
    · rw [e2, ← hg, show m - (t + 1) = m - t - 1 by omega]; exact hn
    · rw [e1, e2]; simp
  · have e1 : price mach x (t + 1) = price mach x t := by rw [price, ite_eq_right hc]
    have e2 : cnt mach x (t + 1) = cnt mach x t := by rw [cnt, ite_eq_right hc]
    rw [e1]
    refine ⟨fun _ => ?_, fun hm => absurd hp hm⟩
    obtain ⟨n, hn⟩ := h4 hc
    refine ⟨n, st', fun s => ?_, ?_⟩
    · rw [← h3, h1, e1, e2, show t + 1 - price mach x t + s = t - price mach x t + (s + 1) by omega]
    · rw [e2, ← hg, show m - (t + 1) = m - t - 1 by omega]; exact hn

theorem acts_of_halts {x m} : ∀ n t A, AtTick x m t A → price mach x t ≤ m → Final (run n A) →
    ∃ t', acts mach x t' ∧ price mach x t' ≤ m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t A h hp hn
    by_cases ha : acts mach x t
    · exact ⟨t, ha, hp⟩
    · have k := (atTick_step h hp).2 ha
      by_cases hp' : price mach x (t + 1) ≤ m
      · obtain ⟨i, hi⟩ := k.1 hp'
        cases n with
        | zero =>
          -- a final state stays final: the loop would never be in a final state
          exfalso
          obtain ⟨_, _, l, pre, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
          obtain ⟨b, e, hb⟩ := hn
          simp [run] at hb
        | succ n => exact ih (n + 1 - (i + 1)) (by omega) _ _ hi hp' (final_sub hn)
      · exact absurd ⟨n, hn⟩ (k.2 hp')

theorem halts_of_acts {x m} : ∀ d t A, AtTick x m t A → acts mach x (t + d) → price mach x (t + d) ≤ m → Halts A := by
  intro d
  induction d with
  | zero => intro t A h ha hp; exact (atTick_step h hp).1 ha
  | succ d ih =>
    intro t A h ha hp
    have hp0 := (price_mono x (show t ≤ t + (d + 1) by omega)).trans hp
    have hp1 := (price_mono x (show t + 1 ≤ t + (d + 1) by omega)).trans hp
    by_cases h0 : acts mach x t
    · exact (atTick_step h hp0).1 h0
    · obtain ⟨i, hi⟩ := ((atTick_step h hp0).2 h0).1 hp1
      rw [show t + (d + 1) = t + 1 + d by omega] at ha hp
      obtain ⟨n, hn⟩ := ih (t + 1) _ hi ha hp
      exact ⟨i + 1 + n, by rwa [run_add]⟩

theorem listTerm_closed : ∀ l, FreeBelow 0 (listTerm l)
  | [] => by decide
  | b :: l => by
    refine ⟨⟨Nat.zero_lt_one, ?_⟩, (listTerm_closed l).mono (Nat.zero_le _)⟩
    cases b <;> decide

/-- `mainTerm`, applied to the input of the word `n` and the word `q`, has a weak head normal form iff
`(rowNumber n, |q|) ∈ A₃`. -/
theorem mainTerm_computes (n q : List Bool) :
    HasWHNF (.app mainTerm (listTerm (input n q))) ↔ Nat.pair (rowNumber n) q.length ∈ A₃ := by
  rw [halts_app mainTerm_closed (listTerm_closed _)]
  obtain ⟨i, hi⟩ := loop_start n q
  have h0 : AtTick (rowNumber n) q.length 0 (run i (.mk mainTerm [], [.mk (listTerm (input n q)) []])) := by
    refine ⟨(read (rowNumber n), [.num 0]), fun s => ?_, ?_⟩
    rotate_left
    · have : (fun i => chg mach (rowNumber n) (0 + i)) = changes (2 ^ n.length) := by
        funext i; rw [Nat.zero_add]; exact (propext (changes_iff n i)).symm
      rw [this]; exact hi
    · simp [cnt, price]
  rw [Fut.halts_iff ⟨i, rfl⟩]
  unfold A₃ Rows.ASet
  rw [Set.mem_ofPred_eq, Nat.unpair_pair]
  constructor
  · rintro ⟨k, hk⟩; exact acts_of_halts k 0 _ h0 (Nat.zero_le _) hk
  · rintro ⟨t, ha, hp⟩; exact halts_of_acts t 0 _ h0 (by rwa [Nat.zero_add]) (by rwa [Nat.zero_add])

/-- MAIN THEOREM. The string `termString` has 1010 characters and is the code of a closed term `t`. For every word `n`
and every word `q` of `m` bits, `t` applied to the input has a weak head normal form iff `(rowNumber n, m) ∈ A₃`. -/
theorem term_computes_A₃ : termString.toList.length = 1010 ∧ ∃ t, IsCode termString t ∧ FreeBelow 0 t ∧
    ∀ n q : List Bool, HasWHNF (.app t (listTerm (input n q))) ↔ Nat.pair (rowNumber n) q.length ∈ A₃ :=
  ⟨termString_length, mainTerm, parse_termString, mainTerm_closed, mainTerm_computes⟩
end A3.Term
