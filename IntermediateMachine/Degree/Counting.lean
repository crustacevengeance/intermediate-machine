import Mathlib.Computability.Halting
import Mathlib.Data.Nat.Count
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
/-! Small tools: bounded quantifiers, counting, division by powers of 2. -/
namespace PoC

theorem prim_exists_lt {α : Type*} [Primcodable α] {P : α → ℕ → Prop} {f : α → ℕ}
    (hP : PrimrecPred fun p : α × ℕ => P p.1 p.2) (hf : Primrec f) :
    PrimrecPred fun a => ∃ x < f a, P a x := by
  have h : PrimrecRel fun (x : ℕ) (a : α) => P a x := hP.comp (Primrec.snd.pair Primrec.fst)
  exact (h.exists_mem_list.comp (Primrec.list_range.comp hf) Primrec.id).of_eq (by simp)

theorem prim_count {α : Type*} [Primcodable α] {P : α → ℕ → Prop} [∀ a, DecidablePred (P a)]
    (hP : PrimrecPred fun p : α × ℕ => P p.1 p.2) :
    Primrec₂ fun (a : α) (n : ℕ) => Nat.count (P a) n := by
  have step : Primrec₂ fun (a : α) (q : ℕ × ℕ) => if P a q.1 then q.2 + 1 else q.2 :=
    Primrec.ite (hP.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  refine (Primrec.nat_rec (f := fun _ : α => 0) (Primrec.const 0) step).of_eq fun a n => ?_
  induction n with
  | zero => simp
  | succ n ih =>
    simp only at ih ⊢
    rw [ih, Nat.count_succ]; split <;> rfl

theorem prim_pow (b : ℕ) : Primrec fun n : ℕ => b ^ n := by
  refine (Primrec.nat_rec₁ 1 (f := fun _ r => r * b)
    ((Primrec.nat_mul.comp Primrec.snd (Primrec.const b)))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [pow_succ] at *; rw [← ih]

theorem div_pow_div (b : ℕ) {i r s t : ℕ} (h1 : t ≤ r) (h2 : r ≤ s) :
    i / b ^ (s - r) / b ^ (r - t) = i / b ^ (s - t) := by
  rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega

theorem count_block (P : ℕ → Prop) [DecidablePred P] {d : ℕ} (hd : 0 < d) (n : ℕ) :
    Nat.count (fun i => P (i / d)) (n * d) = Nat.count P n * d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Nat.count_add, ih, Nat.count_succ]
    have key : ∀ k < d, (n * d + k) / d = n := fun k hk => by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hk, zero_add]
    by_cases h : P n
    · have : Nat.count (fun k => P ((n * d + k) / d)) d = d :=
        Nat.count_of_forall fun k hk => by rw [key k hk]; exact h
      rw [this]; simp [h, add_mul]
    · have : Nat.count (fun k => P ((n * d + k) / d)) d = 0 :=
        Nat.count_of_forall_not fun k hk => by rw [key k hk]; exact h
      rw [this]; simp [h]

theorem count_or_le (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q]
    [DecidablePred fun i => p i ∨ q i] (n : ℕ) :
    Nat.count (fun i => p i ∨ q i) n ≤ Nat.count p n + Nat.count q n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Nat.count_succ]; by_cases p n <;> by_cases q n <;> simp [*] <;> omega

theorem count_exists_le (Q : ℕ → ℕ → Prop) [∀ e, DecidablePred (Q e)] (m n : ℕ)
    [∀ m, DecidablePred fun i => ∃ e < m, Q e i] :
    Nat.count (fun i => ∃ e < m, Q e i) n ≤ ∑ e ∈ Finset.range m, Nat.count (Q e) n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    refine le_trans (le_trans (Nat.count_mono_left (q := fun i => (∃ e < m, Q e i) ∨ Q m i) ?_)
      (count_or_le _ _ n)) (Nat.add_le_add_right ih _)
    rintro i _ ⟨e, he, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 he with h' | rfl
    · exact Or.inl ⟨e, h', h⟩
    · exact Or.inr h

/-- Geometric sum, without fractions. -/
theorem geo {c : ℕ → ℕ} {T : ℕ} (h : ∀ e, c e * 2 ^ (e + 2) ≤ T) (m : ℕ) :
    (∑ e ∈ Finset.range m, c e) * 2 ^ (m + 1) + T ≤ T * 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul]
    have := h m
    have e1 : (∑ e ∈ Finset.range m, c e) * 2 ^ (m + 1 + 1)
      = 2 * ((∑ e ∈ Finset.range m, c e) * 2 ^ (m + 1)) := by ring
    have e2 : T * 2 ^ (m + 1) = 2 * (T * 2 ^ m) := by ring
    have e3 : c m * 2 ^ (m + 1 + 1) = c m * 2 ^ (m + 2) := rfl
    omega

theorem geo' {c : ℕ → ℕ} {T : ℕ} (h : ∀ e, c e * 2 ^ (e + 2) ≤ T) (m : ℕ) :
    2 * (∑ e ∈ Finset.range m, c e) ≤ T := by
  have h1 := geo h m
  have h2 : (2 * ∑ e ∈ Finset.range m, c e) * 2 ^ m ≤ T * 2 ^ m := by
    have : (2 * ∑ e ∈ Finset.range m, c e) * 2 ^ m
      = (∑ e ∈ Finset.range m, c e) * 2 ^ (m + 1) := by ring
    omega
  exact Nat.le_of_mul_le_mul_right h2 (by positivity)

theorem prim_forall_lt {α : Type*} [Primcodable α] {P : α → ℕ → Prop} {f : α → ℕ}
    (hP : PrimrecPred fun p : α × ℕ => P p.1 p.2) (hf : Primrec f) :
    PrimrecPred fun a => ∀ x < f a, P a x := by
  classical
  exact (prim_exists_lt (P := fun a x => ¬ P a x) hP.not hf).not.of_eq fun a => by
    simp only [not_exists, not_and, not_not]

theorem re_exists {α : Type*} [Primcodable α] {P : α → ℕ → Prop}
    (hP : PrimrecPred fun p : α × ℕ => P p.1 p.2) : REPred fun a => ∃ t, P a t := by
  classical
  have hd : Computable₂ fun (a : α) (t : ℕ) => decide (P a t) := hP.decide.to_comp
  refine (Partrec.rfind hd.partrec₂).dom_re.of_eq fun a => ?_
  rw [Nat.rfind_dom']
  simp

end PoC
