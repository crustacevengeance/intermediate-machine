import Mathlib.Computability.Halting
/-!
The set `A`: it is c.e. and not computable.
Programs are Mathlib's (`Nat.Partrec.Code`), run with a budget `t` (`evaln t`).
No hypothesis: everything is concrete.
-/
open Nat.Partrec Nat.Partrec.Code
namespace PoC

/-- Program number `c` halts on `y` within budget `t`. -/
def halts (c y t : ℕ) : Prop := (evaln t (Denumerable.ofNat Code c) y).isSome = true
instance (c y t : ℕ) : Decidable (halts c y t) := inferInstanceAs (Decidable (_ = _))

/-- A new halt at time `t+1`: some program `c < n`, on some input `y < n^4`, has just halted. -/
def New (n t : ℕ) : Prop := ∃ c < n, ∃ y < n ^ 4, halts c y (t + 1) ∧ ¬ halts c y t
instance (n t : ℕ) : Decidable (New n t) := inferInstanceAs (Decidable (∃ c < n, _))

/-- The price: the time of the last new halt seen before `t`. -/
def price (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if New n t then t + 1 else price n t

/-- `(n,m) ∈ A`: at some time, program `n` halts on the current price, and this price is `≤ m`. -/
def A (p : ℕ × ℕ) : Prop := ∃ t, halts p.1 (price p.1 t) t ∧ price p.1 t ≤ p.2

theorem halts_mono {c y t t' : ℕ} (h : t ≤ t') (H : halts c y t) : halts c y t' := by
  unfold halts at *
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 H
  exact Option.isSome_iff_exists.2 ⟨x, evaln_mono h hx⟩

theorem dom_iff (c y : ℕ) : (eval (Denumerable.ofNat Code c) y).Dom ↔ ∃ t, halts c y t := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := evaln_complete.1 (Part.get_mem h)
    exact ⟨k, Option.isSome_iff_exists.2 ⟨_, hk⟩⟩
  · rintro ⟨t, ht⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ht
    exact Part.dom_iff_mem.2 ⟨x, evaln_sound hx⟩

/-- After some time there is no new halt. -/
theorem no_new (n : ℕ) : ∃ t₀, ∀ t, t₀ ≤ t → ¬ New n t := by
  classical
  have key : ∀ c y, ∃ T, ∀ t, T ≤ t → ¬ (halts c y (t + 1) ∧ ¬ halts c y t) := by
    intro c y
    by_cases h : ∃ t, halts c y t
    · obtain ⟨T, hT⟩ := h
      exact ⟨T, fun t ht hh => hh.2 (halts_mono ht hT)⟩
    · exact ⟨0, fun t _ hh => h ⟨_, hh.1⟩⟩
  choose T hT using key
  refine ⟨(Finset.range n).sup fun c => (Finset.range (n ^ 4)).sup fun y => T c y, ?_⟩
  rintro t ht ⟨c, hc, y, hy, hh⟩
  refine hT c y t (le_trans ?_ ht) hh
  exact le_trans (Finset.le_sup (f := fun y => T c y) (Finset.mem_range.2 hy))
    (Finset.le_sup (f := fun c => (Finset.range (n ^ 4)).sup fun y => T c y) (Finset.mem_range.2 hc))

theorem price_limit (n : ℕ) : ∃ t₀, ∀ t, t₀ ≤ t → price n t = price n t₀ := by
  obtain ⟨t₀, h⟩ := no_new n
  refine ⟨t₀, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih => simp only [price, ite_eq_right (h t ht), ih]

theorem halts_prim : PrimrecPred fun q : (ℕ × ℕ) × ℕ => halts q.1.1 q.1.2 q.2 := by
  have h : Primrec fun q : (ℕ × ℕ) × ℕ =>
      (evaln q.2 (Denumerable.ofNat Code q.1.1) q.1.2).isSome :=
    Primrec.option_isSome.comp (primrec_evaln.comp
      (((Primrec.snd).pair ((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.fst))).pair
        (Primrec.snd.comp Primrec.fst)))
  exact Primrec.eq.comp h (Primrec.const true)

theorem new_prim : PrimrecRel New := by
  have h1 : PrimrecRel fun (y : ℕ) (q : ℕ × ℕ) => halts q.1 y (q.2 + 1) ∧ ¬ halts q.1 y q.2 := by
    have a : PrimrecPred fun z : ℕ × (ℕ × ℕ) => halts z.2.1 z.1 (z.2.2 + 1) :=
      halts_prim.comp (((Primrec.fst.comp Primrec.snd).pair Primrec.fst).pair
        (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)))
    have b : PrimrecPred fun z : ℕ × (ℕ × ℕ) => halts z.2.1 z.1 z.2.2 :=
      halts_prim.comp (((Primrec.fst.comp Primrec.snd).pair Primrec.fst).pair
        (Primrec.snd.comp Primrec.snd))
    exact a.and b.not
  have cube : Primrec fun n : ℕ => n ^ 4 :=
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp Primrec.id Primrec.id) Primrec.id) Primrec.id).of_eq
      fun n => by simp [pow_succ]
  have h2 : PrimrecRel fun (N : ℕ) (q : ℕ × ℕ) =>
      ∃ y < N, halts q.1 y (q.2 + 1) ∧ ¬ halts q.1 y q.2 :=
    (h1.exists_mem_list.comp (Primrec.list_range.comp Primrec.fst) Primrec.snd).of_eq (by simp)
  have h3 : PrimrecRel fun (c : ℕ) (q : ℕ × ℕ) =>
      ∃ y < q.1 ^ 4, halts c y (q.2 + 1) ∧ ¬ halts c y q.2 :=
    h2.comp (cube.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))
  exact (h3.exists_mem_list.comp (Primrec.list_range.comp Primrec.fst)
    (Primrec.fst.pair Primrec.snd)).of_eq (by simp [New])

theorem price_prim : Primrec₂ price := by
  have step : Primrec₂ fun (n : ℕ) (q : ℕ × ℕ) => if New n q.1 then q.1 + 1 else q.2 :=
    Primrec.ite (new_prim.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  refine (Primrec.nat_rec (f := fun _ : ℕ => 0) (Primrec.const 0) step).of_eq fun n t => ?_
  induction t with
  | zero => rfl
  | succ t ih => simp only [price] at *; rw [← ih]

/-- `A` is computably enumerable. -/
theorem A_re : REPred A := by
  have p : Primrec fun z : (ℕ × ℕ) × ℕ => price z.1.1 z.2 :=
    price_prim.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have h : PrimrecPred fun z : (ℕ × ℕ) × ℕ =>
      halts z.1.1 (price z.1.1 z.2) z.2 ∧ price z.1.1 z.2 ≤ z.1.2 :=
    (halts_prim.comp (((Primrec.fst.comp Primrec.fst).pair p).pair Primrec.snd)).and
      (Primrec.nat_le.comp p (Primrec.snd.comp Primrec.fst))
  have hd : Computable₂ fun (a : ℕ × ℕ) (t : ℕ) =>
      decide (halts a.1 (price a.1 t) t ∧ price a.1 t ≤ a.2) := h.decide.to_comp
  refine (Partrec.rfind hd.partrec₂).dom_re.of_eq fun a => ?_
  rw [Nat.rfind_dom']
  simp [A]

/-- Fixed point: every c.e. set `R` is realised by a program that knows its own number. -/
theorem fixed {R : ℕ × ℕ → Prop} (hR : REPred R) :
    ∃ e, ∀ s, (∃ t, halts e s t) ↔ R (e, s) := by
  have hf : Partrec₂ fun (c : Code) (s : ℕ) =>
      (Part.assert (R (Encodable.encode c, s)) fun _ => Part.some ()).map fun _ => 0 :=
    (Partrec.comp hR ((Computable.encode.comp Computable.fst).pair Computable.snd)).map
      (Computable.const 0).to₂
  obtain ⟨c, hc⟩ := fixed_point₂ hf
  refine ⟨Encodable.encode c, fun s => ?_⟩
  rw [← dom_iff, Denumerable.ofNat_encode, hc]
  simp [Part.assert]

/-- `A` is not computable. -/
theorem A_not_computable : ¬ ComputablePred A := by
  intro hA
  obtain ⟨e, he⟩ := fixed hA.not.to_re
  obtain ⟨t₀, hr⟩ := price_limit e
  by_cases h : ∃ t, halts e (price e t₀) t
  · obtain ⟨t, ht⟩ := h
    refine (he _).1 ⟨t, ht⟩ ⟨max t t₀, ?_, ?_⟩
    · simpa [hr _ (le_max_right t t₀)] using halts_mono (le_max_left t t₀) ht
    · simp [hr _ (le_max_right t t₀)]
  · have hin : A (e, price e t₀) := by
      by_contra hn; exact h ((he _).2 hn)
    obtain ⟨t, h1, _⟩ := hin
    exact (he (price e t)).1 ⟨t, h1⟩ ⟨t, h1, le_refl _⟩

end PoC
