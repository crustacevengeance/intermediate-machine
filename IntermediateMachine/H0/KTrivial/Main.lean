import IntermediateMachine.H0.KTrivial.Defs
import IntermediateMachine.H0.KTrivial.Prim
import IntermediateMachine.H0.NotComputable
/-! The set of `H0` is K-trivial (construction of Downey, Hirschfeldt, Nies and Stephan).

Requests: for each description `σ` of a word of length `n`, visible at stage `t`, the word of the first `n` values of the
approximation of the set at stage `t`, with the length `|σ| + C`. The first request of each `σ` costs at most `1` in total
(Kraft). Another request comes from a row `p` that chooses a number `m < n` at this stage: the condition `Cheap` says that
the sum of `2^-|σ|` over these `σ` is at most `2^|P| 4^-|p|`. -/
namespace H0.KT
open Computability PoC
open A3.Term (rowNumber bitsOf bitsOf_prim)
open Nat.Partrec (Code)
open scoped ENNReal

/-! ### Descriptions -/
/-- `σ` describes a word of length `n`, for the universal prefix-free machine. -/
def Desc (σ : List Bool) (n : ℕ) : Prop := ∃ x ∈ univPrefixMachine σ [], x.length = n

theorem Desc.unique {σ n n'} (h : Desc σ n) (h' : Desc σ n') : n = n' := by
  obtain ⟨x, h1, rfl⟩ := h
  obtain ⟨y, h2, rfl⟩ := h'
  rw [Part.mem_unique h1 h2]
theorem Desc.dom {σ n} (h : Desc σ n) : (univPrefixMachine σ []).Dom := Part.dom_iff_mem.2 ⟨h.choose, h.choose_spec.1⟩
theorem Desc.prefix {σ τ n n'} (h : Desc σ n) (h' : Desc τ n') (k : σ <+: τ) : σ = τ :=
  isPrefixFreeMachine_univPrefixMachine.2 [] σ h.dom τ h'.dom k

theorem desc_code : ∃ e : Code, ∀ σ n, n ∈ e.eval (Encodable.encode σ) ↔ Desc σ n := by
  have h : Partrec fun σ : List Bool => (univPrefixMachine σ []).map List.length :=
    (Partrec₂.comp (show Partrec₂ univPrefixMachine from isPrefixFreeMachine_univPrefixMachine.1)
      Computable.id (Computable.const [])).map (Computable.list_length.comp Computable.snd).to₂
  obtain ⟨e, he⟩ := Nat.Partrec.Code.exists_code.1 h
  refine ⟨e, fun σ n => ?_⟩
  rw [he]
  simp [Desc, Encodable.encodek]

/-- The test: a prefix of `h` describes, within `|h|` steps, a word of length at most `|h|`. -/
def tst (e : Code) (h : List Bool) : Prop :=
  ∃ i < h.length + 1, ∃ n < h.length + 1, e.evaln h.length (Encodable.encode (h.take i)) = some n

theorem evaln_prim {α : Type*} [Primcodable α] (e : Code) {k : α → ℕ} {x : α → List Bool} {n : α → ℕ} (hk : Primrec k)
    (hx : Primrec x) (hn : Primrec n) : PrimrecPred fun a => e.evaln (k a) (Encodable.encode (x a)) = some (n a) :=
  Primrec.eq.comp (Nat.Partrec.Code.primrec_evaln.comp ((hk.pair (Primrec.const e)).pair (Primrec.encode.comp hx)))
    (Primrec.option_some.comp hn)

theorem tst_prim (e : Code) : PrimrecPred (tst e) := by
  have L : Primrec fun h : List Bool => h.length + 1 := Primrec.succ.comp Primrec.list_length
  refine prim_exists_lt (P := fun (h : List Bool) i => ∃ n < h.length + 1,
    e.evaln h.length (Encodable.encode (h.take i)) = some n) ?_ L
  refine prim_exists_lt (P := fun (q : List Bool × ℕ) n => e.evaln q.1.length (Encodable.encode (q.1.take q.2)) = some n) ?_
    (L.comp Primrec.fst)
  exact evaln_prim e (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.list_take.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst)) Primrec.snd

theorem tests_code (e : Code) : ∃ c, Tests c (tst e) := by
  classical
  have f : Primrec fun N : ℕ => if tst e (bitsOf N) then 0 else N + 1 :=
    Primrec.ite ((tst_prim e).comp bitsOf_prim) (Primrec.const 0) Primrec.succ
  obtain ⟨c, hc⟩ := Turing.ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 f.to_comp.partrec)
  refine ⟨c, fun h => ?_⟩
  have := hc ⟨[rowNumber h], rfl⟩
  simp only at this
  rw [this]
  simp [List.Vector.head, bitsOf_rowNumber]

theorem vis_eventually {e c} (he : ∀ σ n, n ∈ e.eval (Encodable.encode σ) ↔ Desc σ n) (hc : Tests c (tst e)) {σ n}
    (h : Desc σ n) : ∃ t, Vis c t n σ := by
  obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.1 ((he σ n).2 h)
  suffices H : Dens (st c) σ.length n σ from H.imp fun t0 ht => ht t0 le_rfl
  refine prog_dens hc (K := max k n) ?_ ?_
  · rintro w ⟨i, _, n', hn', hev⟩ hcomp
    have h1 := (he _ _).1 (Nat.Partrec.Code.evaln_sound hev)
    have h2 : w.take i = σ := by
      have p := List.take_prefix i w
      rcases hcomp with q | q
      · exact h1.prefix h (p.trans q)
      · rcases List.prefix_or_prefix_of_prefix p q with r | r
        · exact h1.prefix h r
        · exact (h.prefix h1 r).symm
    rw [h2] at h1
    exact ⟨h2 ▸ List.take_prefix i w, by rw [h.unique h1]; omega⟩
  · intro w hw hp
    refine ⟨σ.length, by have := hp.length_le; omega, n, by omega, ?_⟩
    rw [← List.prefix_iff_eq_take.1 hp]
    exact Nat.Partrec.Code.evaln_mono (by omega) hk

/-! ### The approximation of the set -/
/-- `x` is in the set at stage `a + t`. -/
def InB (a t x : ℕ) : Prop := ∃ t' < a + t + 1, Chooses (bitsOf x.unpair.1) t' ∧ tried (bitsOf x.unpair.1) t' < x.unpair.2
open Classical in
noncomputable def word (a t n : ℕ) : List Bool := prefixWord (fun x => decide (InB a t x)) n

theorem InB.mono {a t t' x} (h : InB a t x) (ht : t ≤ t') : InB a t' x := by
  obtain ⟨u, hu, k⟩ := h; exact ⟨u, by omega, k⟩
theorem inB_prim (a : ℕ) : PrimrecPred fun q : ℕ × ℕ => InB a q.1 q.2 := by
  have p : Primrec fun q : (ℕ × ℕ) × ℕ => bitsOf q.1.2.unpair.1 :=
    bitsOf_prim.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst)))
  exact prim_exists_lt (P := fun (q : ℕ × ℕ) t' => Chooses (bitsOf q.2.unpair.1) t' ∧ tried (bitsOf q.2.unpair.1) t' < q.2.unpair.2)
    (((chooses_prim E_prim).comp (p.pair Primrec.snd)).and (Primrec.nat_lt.comp ((tried_prim E_prim).comp p Primrec.snd)
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst)))))
    (Primrec.succ.comp (Primrec.nat_add.comp (Primrec.const a) Primrec.fst))
theorem word_prim (a : ℕ) : Primrec₂ (word a) := by
  classical
  have h : PrimrecPred fun q : (ℕ × ℕ) × ℕ => InB a q.1.1 q.2 :=
    (inB_prim a).comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  have d : Primrec₂ fun (q : ℕ × ℕ) (x : ℕ) => decide (InB a q.1 x) := h.decide
  exact (Primrec.list_map (Primrec.list_range.comp Primrec.snd) d).of_eq fun q => by
    unfold word prefixWord; congr! 2
theorem word_congr {a t t' n} (h : ∀ x < n, InB a t x ↔ InB a t' x) : word a t n = word a t' n := by
  classical
  unfold word prefixWord
  exact List.map_congr_left fun x hx => by simp only [h x (List.mem_range.1 hx)]

open Classical in
theorem word_limit (a n : ℕ) : ∃ T, ∀ t ≥ T, word a t n = prefixWord (fun x => decide (x ∈ Dnum)) n := by
  have key : ∀ n, ∃ T, ∀ t ≥ T, ∀ x < n, InB a t x ↔ x ∈ Dnum := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨T, hT⟩ := ih
      by_cases h : n ∈ Dnum
      · obtain ⟨u, h1, h2⟩ := h
        refine ⟨max T u, fun t ht x hx => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hx with k | rfl
        · exact hT t (by omega) x k
        · exact ⟨fun _ => ⟨u, h1, h2⟩, fun _ => ⟨u, by omega, h1, h2⟩⟩
      · refine ⟨T, fun t ht x hx => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hx with k | rfl
        · exact hT t ht x k
        · exact ⟨fun ⟨u, _, k⟩ => ⟨u, k⟩, fun k => absurd k h⟩
  obtain ⟨T, hT⟩ := key n
  refine ⟨T, fun t ht => ?_⟩
  unfold word prefixWord
  exact List.map_congr_left fun x hx => by simp only [hT t ht x (List.mem_range.1 hx)]

/-- If the approximation changes before `n`, some row makes its first choice at this stage, and chooses `m < n`. -/
theorem change {a t n} (h : word a t n ≠ word a (t + 1) n) : ∃ p, First p (a + (t + 1)) ∧ tried p (a + (t + 1)) < n := by
  by_contra hc
  refine h (word_congr fun x hx => ⟨fun k => k.mono (by omega), fun ⟨u, h1, h2, h3⟩ => ?_⟩)
  by_contra hn
  have hu : u = a + (t + 1) := by
    by_contra hne
    exact hn ⟨u, by omega, h2, h3⟩
  subst hu
  refine hc ⟨_, ⟨h2, fun u' hu' k => hn ⟨u', by omega, k, (tried_mono _ hu'.le).trans_lt h3⟩⟩, h3.trans_le ?_⟩
  exact (Nat.unpair_right_le x).trans hx.le

/-! ### The requests -/
/-- length of the text of the program -/
def len (c : Turing.ToPartrec.Code) : ℕ := (text (prog c)).length
def Req (c : Turing.ToPartrec.Code) : Set (ℕ × List Bool) :=
  {q | ∃ σ n t, Desc σ n ∧ Vis c t n σ ∧ q = (σ.length + (len c + 2), word (len c) t n)}

theorem req_re {e : Code} (he : ∀ σ n, n ∈ e.eval (Encodable.encode σ) ↔ Desc σ n) (c) : REPred (· ∈ Req c) := by
  let s : ℕ → List Bool := fun z => bitsOf z.unpair.1.unpair.1
  let n : ℕ → ℕ := fun z => z.unpair.1.unpair.2
  let t : ℕ → ℕ := fun z => z.unpair.2.unpair.1
  let k : ℕ → ℕ := fun z => z.unpair.2.unpair.2
  have u1 : Primrec fun z : ℕ => z.unpair.1 := Primrec.fst.comp Primrec.unpair
  have u2 : Primrec fun z : ℕ => z.unpair.2 := Primrec.snd.comp Primrec.unpair
  have hs : Primrec s := bitsOf_prim.comp (u1.comp u1)
  have hn : Primrec n := u2.comp u1
  have ht : Primrec t := u1.comp u2
  have hk : Primrec k := u2.comp u2
  have z : Primrec fun q : (ℕ × List Bool) × ℕ => q.2 := Primrec.snd
  refine (re_exists (P := fun (q : ℕ × List Bool) z => e.evaln (k z) (Encodable.encode (s z)) = some (n z) ∧
    Vis c (t z) (n z) (s z) ∧ q = ((s z).length + (len c + 2), word (len c) (t z) (n z))) ?_).of_eq fun q => ?_
  · refine ((evaln_prim e hk hs hn).comp z).and ((((vis_prim c).comp (ht.pair (hn.pair hs))).comp z).and ?_)
    exact Primrec.eq.comp Primrec.fst (((Primrec.nat_add.comp (Primrec.list_length.comp hs) (Primrec.const _)).pair
      ((word_prim _).comp ht hn)).comp z)
  · constructor
    · rintro ⟨z, h1, h2, h3⟩
      exact ⟨s z, n z, t z, (he _ _).1 (Nat.Partrec.Code.evaln_sound h1), h2, h3⟩
    · rintro ⟨σ, m, u, h1, h2, h3⟩
      obtain ⟨j, hj⟩ := Nat.Partrec.Code.evaln_complete.1 ((he σ m).2 h1)
      refine ⟨Nat.pair (Nat.pair (rowNumber σ) m) (Nat.pair u j), ?_⟩
      simp only [s, n, t, k, Nat.unpair_pair, bitsOf_rowNumber]
      exact ⟨hj, h2, h3⟩

/-! ### The Kraft sum -/
/-- `σ` gets a new request because of the row `p`. -/
def Hit (c : Turing.ToPartrec.Code) (p σ : List Bool) : Prop :=
  ∃ n s, Desc σ n ∧ Vis c s n σ ∧ First p (len c + s) ∧ tried p (len c + s) < n

theorem hit_finite (c) (p : List Bool) (T : Finset (List Bool)) (hT : ∀ σ ∈ T, Hit c p σ) :
    ∑ σ ∈ T, (2⁻¹ : ℝ≥0∞) ^ σ.length ≤ 2 ^ len c * 4⁻¹ ^ p.length := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨σ0, h0⟩
  · simp
  obtain ⟨n0, s, _, _, hf, _⟩ := hT σ0 h0
  have H : ∀ σ ∈ T, ∃ n, Desc σ n ∧ Vis c s n σ ∧ tried p (len c + s) < n := by
    intro σ hσ
    obtain ⟨n, s', h1, h2, h3, h4⟩ := hT σ hσ
    obtain rfl : s = s' := by have := first_unique hf h3; omega
    exact ⟨n, h1, h2, h4⟩
  choose! N hN using H
  have h1 := (cnt_sum s (st c) N T fun σ hσ τ hτ k => (hN σ hσ).1.prefix (hN τ hτ).1 k).trans
    (cnt_G_late c N T (tried p (len c + s)) s fun σ hσ => (hN σ hσ).2.2)
  have h2 : (∑ σ ∈ T, cnt s (G (st c) (N σ) σ)) * 4 ^ p.length ≤ 2 ^ len c * 2 ^ s := by
    rw [← pow_add]
    exact (Nat.mul_le_mul_right _ h1).trans (le_of_lt hf.1.2)
  have h3 : ∀ σ ∈ T, (2⁻¹ : ℝ≥0∞) ^ σ.length ≤ cnt s (G (st c) (N σ) σ) * 2⁻¹ ^ s := by
    intro σ hσ
    have h := (hN σ hσ).2.1
    unfold Vis at h
    have h' : (2 : ℝ≥0∞) ^ s ≤ 2 ^ σ.length * cnt s (G (st c) (N σ) σ) := by exact_mod_cast h
    rw [← ENNReal.inv_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (by simp) (by simp),
      mul_comm, ← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul' h'
  refine (Finset.sum_le_sum h3).trans ?_
  rw [← Finset.sum_mul, ← ENNReal.inv_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul ?_
  rw [← ENNReal.mul_div_right_comm, ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  exact_mod_cast h2

open Classical in
/-- Cost of the requests indexed by `σ` and by a row, or by no row for the first request of `σ`. -/
noncomputable def cost (c : Turing.ToPartrec.Code) (i : List Bool × Option (List Bool)) : ℝ≥0∞ :=
  match i.2 with
  | none => if ∃ n, Desc i.1 n then 2⁻¹ ^ i.1.length else 0
  | some p => if Hit c p i.1 then 2⁻¹ ^ i.1.length else 0

theorem tsum_four : ∑' p : List Bool, (4⁻¹ : ℝ≥0∞) ^ p.length = 2 := by
  rw [← (Equiv.sigmaFiberEquiv (List.length : List Bool → ℕ)).tsum_eq, tsum_sigma']
  have h : ∀ n : ℕ, ∑' p : {p : List Bool // p.length = n}, (4⁻¹ : ℝ≥0∞) ^
      ((Equiv.sigmaFiberEquiv (List.length : List Bool → ℕ)) ⟨n, p⟩).length = 2⁻¹ ^ n := by
    intro n
    have e : ∀ p : {p : List Bool // p.length = n}, (4⁻¹ : ℝ≥0∞) ^
      ((Equiv.sigmaFiberEquiv (List.length : List Bool → ℕ)) ⟨n, p⟩).length = 4⁻¹ ^ n := fun p => by
        show (4⁻¹ : ℝ≥0∞) ^ p.1.length = _
        rw [p.2]
    have : Fintype {p : List Bool // p.length = n} := inferInstanceAs (Fintype (List.Vector Bool n))
    have hc : Fintype.card {p : List Bool // p.length = n} = 2 ^ n := by
      have := card_vector (α := Bool) n
      rw [Fintype.card_bool] at this
      rw [← this]; exact Fintype.card_congr (Equiv.refl _)
    simp only [e]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul, Nat.cast_pow, ← mul_pow]
    congr 1
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc]
    push_cast
    rw [ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  simp only [h]
  rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

theorem tsum_opt {α : Type*} (f : Option α → ℝ≥0∞) : ∑' o, f o = f none + ∑' a, f (some a) := by
  rw [← (Equiv.optionEquivSumPUnit.{0} α).symm.tsum_eq, Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable, add_comm]
  simp

theorem cost_sum (c) : ∑' i, cost c i ≤ 1 + 2 ^ len c * 2 := by
  classical
  rw [tsum_prod', tsum_comm, tsum_opt]
  refine add_le_add ?_ ?_
  · have h := InformationTheory.IsPrefixFree.tsum_ennreal_two_inv_pow_length_le_one (S := {σ | ∃ n, Desc σ n})
      fun σ hσ τ hτ k => hσ.choose_spec.prefix hτ.choose_spec k
    rw [tsum_subtype {σ | ∃ n, Desc σ n} fun σ => (2⁻¹ : ℝ≥0∞) ^ σ.length] at h
    refine le_trans (le_of_eq (tsum_congr fun σ => ?_)) h
    simp [cost, Set.indicator]
  · rw [show (2 : ℝ≥0∞) ^ len c * 2 = 2 ^ len c * ∑' p : List Bool, (4⁻¹ : ℝ≥0∞) ^ p.length by rw [tsum_four],
      ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun p => ?_
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun T => ?_
    have := hit_finite c p (T.filter (Hit c p)) fun σ hσ => (Finset.mem_filter.1 hσ).2
    rw [Finset.sum_filter] at this
    exact this

/-- The request `q` has the index `i`. -/
def Idx (c : Turing.ToPartrec.Code) (q : ℕ × List Bool) (i : List Bool × Option (List Bool)) : Prop :=
  match i.2 with
  | none => ∃ n t, Desc i.1 n ∧ Vis c t n i.1 ∧ (∀ t' < t, ¬ Vis c t' n i.1) ∧
      q = (i.1.length + (len c + 2), word (len c) t n)
  | some p => ∃ n s, Desc i.1 n ∧ Vis c s n i.1 ∧ First p (len c + s) ∧ tried p (len c + s) < n ∧
      q = (i.1.length + (len c + 2), word (len c) s n)

theorem idx_exists {c q} (h : q ∈ Req c) : ∃ i, Idx c q i := by
  classical
  obtain ⟨σ, n, t, h1, h2, h3⟩ := h
  have hex : ∃ t, Vis c t n σ ∧ q = (σ.length + (len c + 2), word (len c) t n) := ⟨t, h2, h3⟩
  obtain ⟨k1, k2⟩ := Nat.find_spec hex
  have hmin := fun t' (ht : t' < Nat.find hex) => Nat.find_min hex ht
  generalize Nat.find hex = u at k1 k2 hmin
  by_cases hf : ∀ t' < u, ¬ Vis c t' n σ
  · exact ⟨(σ, none), n, u, h1, k1, hf, k2⟩
  · push Not at hf
    obtain ⟨t', ht', hv⟩ := hf
    obtain ⟨u, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
    have hv' : Vis c u n σ := hv.mono (by omega)
    obtain ⟨p, hp1, hp2⟩ := change (a := len c) (t := u) (n := n) fun e => hmin u (by omega) ⟨hv', by rw [e]; exact k2⟩
    exact ⟨(σ, some p), n, u + 1, h1, k1, hp1, hp2, k2⟩
theorem idx_inj {c q q' i} (h : Idx c q i) (h' : Idx c q' i) : q = q' := by
  obtain ⟨σ, _ | p⟩ := i
  · obtain ⟨n, t, h1, h2, h3, rfl⟩ := h
    obtain ⟨n', t', h1', h2', h3', rfl⟩ := h'
    obtain rfl := h1.unique h1'
    obtain rfl : t = t' := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with k | k
      · exact h3' _ k h2
      · exact h3 _ k h2'
    rfl
  · obtain ⟨n, t, h1, h2, h3, _, rfl⟩ := h
    obtain ⟨n', t', h1', h2', h3', _, rfl⟩ := h'
    obtain rfl := h1.unique h1'
    obtain rfl : t = t' := by have := first_unique h3 h3'; omega
    rfl
theorem idx_cost {c q i} (h : Idx c q i) : (2⁻¹ : ℝ≥0∞) ^ q.1 = cost c i * 2⁻¹ ^ (len c + 2) := by
  classical
  obtain ⟨σ, _ | p⟩ := i
  · obtain ⟨n, t, h1, h2, h3, rfl⟩ := h
    simp only [cost]
    rw [ite_eq_left ⟨n, h1⟩, pow_add]
  · obtain ⟨n, t, h1, h2, h3, h4, rfl⟩ := h
    simp only [cost]
    rw [ite_eq_left ⟨n, t, h1, h2, h3, h4⟩, pow_add]

theorem kraft (c) : (∑' q : Req c, (2 : ℝ≥0∞)⁻¹ ^ q.val.1) ≤ 1 := by
  choose f hf using fun q : Req c => idx_exists q.2
  have inj : Function.Injective f := fun q q' e => Subtype.ext (idx_inj (hf q) (e ▸ hf q'))
  calc (∑' q : Req c, (2 : ℝ≥0∞)⁻¹ ^ q.val.1) = ∑' q : Req c, cost c (f q) * 2⁻¹ ^ (len c + 2) :=
        tsum_congr fun q => idx_cost (hf q)
    _ = (∑' q : Req c, cost c (f q)) * 2⁻¹ ^ (len c + 2) := ENNReal.tsum_mul_right
    _ ≤ (1 + 2 ^ len c * 2) * 2⁻¹ ^ (len c + 2) := by
        gcongr
        exact (tsum_comp_le_tsum_of_injective inj _).trans (cost_sum c)
    _ ≤ 1 := by
        rw [← ENNReal.inv_pow, ← div_eq_mul_inv]
        refine ENNReal.div_le_of_le_mul ?_
        rw [one_mul]
        have : 1 + 2 ^ len c * 2 ≤ 2 ^ (len c + 2) := by
          rw [pow_add]; have := Nat.one_le_two_pow (n := len c); omega
        exact_mod_cast this

/-- THE RESULT: the set of the pairs `(p, n)`, coded by numbers, is K-trivial. -/
theorem Dnum_KTrivial : SetKTrivial Dnum := by
  classical
  obtain ⟨e, he⟩ := desc_code
  obtain ⟨c, hc⟩ := tests_code e
  obtain ⟨k, hk⟩ := exists_prefixComplexity_le_of_rePred_kraft (req_re he c) (kraft c)
  refine ⟨len c + 2 + k, fun ℓ => ?_⟩
  obtain ⟨σ, h1, h2⟩ := exists_prog_prefixComplexity (List.replicate ℓ false)
  have hd : Desc σ ℓ := ⟨_, h2, by simp⟩
  obtain ⟨t, ht⟩ := vis_eventually he hc hd
  obtain ⟨T, hT⟩ := word_limit (len c) ℓ
  have := hk _ _ ⟨σ, ℓ, max t T, hd, ht.mono (le_max_left _ _), rfl⟩
  rw [hT _ (le_max_right _ _), h1] at this
  convert this using 1
  omega

/-- The set is K-trivial and has intermediate degree. -/
theorem Dnum_KTrivial_intermediate : SetKTrivial Dnum ∧ IntermediateMachine.Intermediate Dnum :=
  ⟨Dnum_KTrivial, Dnum_intermediate⟩
end H0.KT
