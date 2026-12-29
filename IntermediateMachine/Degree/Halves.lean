import IntermediateMachine.Degree.OmegaCe
import OracleComputability
/-! The two halves of Omega. A digit in base 4 is two bits: the high bit goes to `ev`, the low bit to `od`. -/
open OracleComputability
namespace PoC

def ev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | l + 1, i => ev l i + i / 4 ^ l % 4 / 2 * 2 ^ l
def od : ℕ → ℕ → ℕ
  | 0, _ => 0
  | l + 1, i => od l i + i / 4 ^ l % 2 * 2 ^ l

theorem ev_succ (l i : ℕ) : ev (l + 1) i = 2 * ev l (i / 4) + i % 4 / 2 := by
  induction l with
  | zero => simp [ev]
  | succ l ih =>
    have : i / 4 ^ (l + 1) = i / 4 / 4 ^ l := by rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [ev, ih, this, ev]; ring
theorem od_succ (l i : ℕ) : od (l + 1) i = 2 * od l (i / 4) + i % 2 := by
  induction l with
  | zero => simp [od]
  | succ l ih =>
    have : i / 4 ^ (l + 1) = i / 4 / 4 ^ l := by rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [od, ih, this, od]; ring

theorem ev_lt (l i : ℕ) : ev l i < 2 ^ l := by
  induction l generalizing i with
  | zero => simp [ev]
  | succ l ih => rw [ev_succ, pow_succ]; have := ih (i / 4); omega
theorem od_lt (l i : ℕ) : od l i < 2 ^ l := by
  induction l generalizing i with
  | zero => simp [od]
  | succ l ih => rw [od_succ, pow_succ]; have := ih (i / 4); omega

theorem ev_prefix {r s : ℕ} (h : r ≤ s) (i : ℕ) :
    ev r (i / 4 ^ (s - r)) = ev s i / 2 ^ (s - r) := by
  induction s, h using Nat.le_induction generalizing i with
  | base => simp
  | succ s h ih =>
    rw [show s + 1 - r = (s - r) + 1 by omega, pow_succ', pow_succ', ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, ih, ev_succ]
    congr 1; omega
theorem od_prefix {r s : ℕ} (h : r ≤ s) (i : ℕ) :
    od r (i / 4 ^ (s - r)) = od s i / 2 ^ (s - r) := by
  induction s, h using Nat.le_induction generalizing i with
  | base => simp
  | succ s h ih =>
    rw [show s + 1 - r = (s - r) + 1 by omega, pow_succ', pow_succ', ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, ih, od_succ]
    congr 1; omega

theorem ev_od_inj (l : ℕ) {i j : ℕ} (hi : i < 4 ^ l) (hj : j < 4 ^ l)
    (h1 : ev l i = ev l j) (h2 : od l i = od l j) : i = j := by
  induction l generalizing i j with
  | zero => simp at hi hj; omega
  | succ l ih =>
    rw [ev_succ, ev_succ] at h1
    rw [od_succ, od_succ] at h2
    rw [pow_succ] at hi hj
    have := ih (i := i / 4) (j := j / 4) (by omega) (by omega) (by omega) (by omega)
    omega

theorem ev_prim : Primrec₂ ev := by
  have step : Primrec₂ fun (i : ℕ) (q : ℕ × ℕ) => q.2 + i / 4 ^ q.1 % 4 / 2 * 2 ^ q.1 := by
    have l : Primrec fun p : ℕ × (ℕ × ℕ) => p.2.1 := Primrec.fst.comp Primrec.snd
    exact Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.nat_mul.comp
      (Primrec.nat_div.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.fst
        ((prim_pow 4).comp l)) (Primrec.const 4)) (Primrec.const 2)) ((prim_pow 2).comp l))
  have h : Primrec₂ fun i l => ev l i :=
    (Primrec.nat_rec (f := fun _ : ℕ => 0) (Primrec.const 0) step).of_eq fun i l => by
      induction l with
      | zero => rfl
      | succ l ih => simp only [ev] at *; rw [← ih]
  exact h.comp Primrec.snd Primrec.fst
theorem od_prim : Primrec₂ od := by
  have step : Primrec₂ fun (i : ℕ) (q : ℕ × ℕ) => q.2 + i / 4 ^ q.1 % 2 * 2 ^ q.1 := by
    have l : Primrec fun p : ℕ × (ℕ × ℕ) => p.2.1 := Primrec.fst.comp Primrec.snd
    exact Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.nat_mul.comp
      (Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.fst
        ((prim_pow 4).comp l)) (Primrec.const 2)) ((prim_pow 2).comp l))
  have h : Primrec₂ fun i l => od l i :=
    (Primrec.nat_rec (f := fun _ : ℕ => 0) (Primrec.const 0) step).of_eq fun i l => by
      induction l with
      | zero => rfl
      | succ l ih => simp only [od] at *; rw [← ih]
  exact h.comp Primrec.snd Primrec.fst

/-- Bit number `x` of a word `b` of length `l`. -/
def bit (l b x : ℕ) : ℕ := b / 2 ^ (l - 1 - x) % 2
def word (l b : ℕ) : List Bool := (List.range l).map fun x => decide (bit l b x = 1)

theorem bit_prefix {r s x : ℕ} (hx : x < r) (h : r ≤ s) (b : ℕ) :
    bit r (b / 2 ^ (s - r)) x = bit s b x := by
  unfold bit
  rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 3; omega

/-- Two words with the same first `n` bits have the same prefix. -/
theorem eq_of_bits {s b b' : ℕ} (hb : b < 2 ^ s) (hb' : b' < 2 ^ s) :
    ∀ n ≤ s, (∀ x < n, bit s b x = bit s b' x) → b / 2 ^ (s - n) = b' / 2 ^ (s - n) := by
  intro n
  induction n with
  | zero => intro _ _; simp [Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hb']
  | succ n ih =>
    intro hn h
    have h1 := ih (by omega) fun x hx => h x (by omega)
    have h2 := h n (by omega)
    unfold bit at h2
    rw [show s - n = (s - (n + 1)) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul] at h1
    rw [show s - 1 - n = s - (n + 1) by omega] at h2
    omega

/-- The halves, as sets of numbers. -/
def Y0 : Set ℕ := {x | ev (x + 1) (om (x + 1)) % 2 = 1}
def Y1 : Set ℕ := {x | od (x + 1) (om (x + 1)) % 2 = 1}

theorem bit_Y0 {l x : ℕ} (hx : x < l) : bit l (ev l (om l)) x = 1 ↔ x ∈ Y0 := by
  have := ev_prefix (r := x + 1) hx (om l)
  rw [om_prefix hx] at this
  show _ ↔ ev (x + 1) (om (x + 1)) % 2 = 1
  rw [this, bit, show l - 1 - x = l - (x + 1) by omega]
theorem bit_Y1 {l x : ℕ} (hx : x < l) : bit l (od l (om l)) x = 1 ↔ x ∈ Y1 := by
  have := od_prefix (r := x + 1) hx (om l)
  rw [om_prefix hx] at this
  show _ ↔ od (x + 1) (om (x + 1)) % 2 = 1
  rw [this, bit, show l - 1 - x = l - (x + 1) by omega]

/-- The test built from a reduction `c`: at level `n`, the words whose low half
is predicted by `c` on the first `n` bits, with the high half as oracle. -/
def Red (c : ℕ) (q : ℕ × ℕ × ℕ) : Prop :=
  q.1 ≤ q.2.1 ∧ ∀ x < q.1,
    2 ≤ nrun q.2.1 (word q.2.1 (ev q.2.1 q.2.2)) c x ∧
    (nrun q.2.1 (word q.2.1 (ev q.2.1 q.2.2)) c x - 2).unpair.1 = bit q.2.1 (od q.2.1 q.2.2) x

theorem bit_prim : Primrec fun q : (ℕ × ℕ) × ℕ => bit q.1.1 q.1.2 q.2 :=
  Primrec.nat_mod.comp (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst)
    ((prim_pow 2).comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.const 1)) Primrec.snd))) (Primrec.const 2)

theorem word_prim : Primrec₂ word := by
  refine Primrec.list_map (Primrec.list_range.comp Primrec.fst) ?_
  exact (Primrec.eq.comp bit_prim (Primrec.const 1)).decide

theorem red_prim (c : ℕ) : PrimrecPred (Red c) := by
  have n : Primrec fun q : ℕ × ℕ × ℕ => q.1 := Primrec.fst
  have r : Primrec fun q : ℕ × ℕ × ℕ => q.2.1 := Primrec.fst.comp Primrec.snd
  have i : Primrec fun q : ℕ × ℕ × ℕ => q.2.2 := Primrec.snd.comp Primrec.snd
  have run : Primrec fun p : (ℕ × ℕ × ℕ) × ℕ =>
      nrun p.1.2.1 (word p.1.2.1 (ev p.1.2.1 p.1.2.2)) c p.2 :=
    nrun_primrec.comp ((((r.comp Primrec.fst).pair (word_prim.comp (r.comp Primrec.fst)
      (ev_prim.comp (r.comp Primrec.fst) (i.comp Primrec.fst)))).pair (Primrec.const c)).pair
      Primrec.snd)
  have b : Primrec fun p : (ℕ × ℕ × ℕ) × ℕ => bit p.1.2.1 (od p.1.2.1 p.1.2.2) p.2 :=
    bit_prim.comp (((r.comp Primrec.fst).pair (od_prim.comp (r.comp Primrec.fst)
      (i.comp Primrec.fst))).pair Primrec.snd)
  exact (Primrec.nat_le.comp n r).and (prim_forall_lt
    ((Primrec.nat_le.comp (Primrec.const 2) run).and (Primrec.eq.comp (Primrec.fst.comp
      (Primrec.unpair.comp (Primrec.nat_sub.comp run (Primrec.const 2)))) b)) n)

theorem prim_re {α : Type*} [Primcodable α] {P : α → Prop} (h : PrimrecPred P) : REPred P :=
  (re_exists (P := fun a _ => P a) (h.comp Primrec.fst)).of_eq fun a => by simp

/-- What a predicted word gives: the computation halts, with the right bit. -/
theorem red_run {c n r i x : ℕ} (h : Red c (n, r, i)) (hx : x < n) :
    ∃ d, run r (PartOracle.ofSnapshot (word r (ev r i))) (OracleCode.ofNatCode c) x = .halt d ∧
      d.output = bit r (od r i) x := by
  obtain ⟨h1, h2⟩ := h.2 x hx
  obtain ⟨d, hd⟩ := two_le_encodeResult_iff.1 h1
  refine ⟨d, hd, ?_⟩
  rw [← h2]; unfold nrun; rw [hd, encodeResult_halt_sub_unpair]

theorem word_get {l b x : ℕ} {v : Bool} :
    (word l b)[x]? = some v ↔ x < l ∧ v = decide (bit l b x = 1) := by
  unfold word
  by_cases h : x < l
  · simp [h, eq_comm]
  · simp [h]

/-- A short prefix reads the same thing as the long word. -/
theorem word_consistent {r s b : ℕ} (h : r ≤ s) :
    (PartOracle.ofSnapshot (word r (b / 2 ^ (s - r)))).Consistent
      fun x => decide (bit s b x = 1) := by
  intro x v hv
  rw [PartOracle.ofSnapshot_apply, word_get] at hv
  rw [hv.2, bit_prefix hv.1 h]

/-- Two predicted words with the same high half have the same first `n` low bits. -/
theorem red_agree {c n s r r' i i' : ℕ} (hr : r ≤ s) (hr' : r' ≤ s)
    (h : Red c (n, r, i / 4 ^ (s - r))) (h' : Red c (n, r', i' / 4 ^ (s - r')))
    (he : ev s i = ev s i') {x : ℕ} (hx : x < n) : bit s (od s i) x = bit s (od s i') x := by
  obtain ⟨d, hd, ho⟩ := red_run h hx
  obtain ⟨d', hd', ho'⟩ := red_run h' hx
  have hn : n ≤ r := h.1
  have hn' : n ≤ r' := h'.1
  rw [ev_prefix hr] at hd
  rw [ev_prefix hr', ← he] at hd'
  rw [od_prefix hr, bit_prefix (by omega) hr] at ho
  rw [od_prefix hr', bit_prefix (by omega) hr'] at ho'
  rw [← ho, ← ho', run_halt_unique (word_consistent hr) (word_consistent hr') hd hd']

open Classical in
theorem red_bound (c n s : ℕ) :
    Nat.count (fun i => ∃ r ≤ s, Red c (n, r, i / 4 ^ (s - r))) (4 ^ s) * 2 ^ n ≤ 4 ^ s := by
  by_cases hn : n ≤ s
  · rw [Nat.count_eq_card_filter_range]
    have : ((Finset.range (4 ^ s)).filter fun i => ∃ r ≤ s, Red c (n, r, i / 4 ^ (s - r))).card
        ≤ (Finset.range (2 ^ s) ×ˢ Finset.range (2 ^ (s - n))).card := by
      refine Finset.card_le_card_of_injOn (fun i => (ev s i, od s i % 2 ^ (s - n))) ?_ ?_
      · intro i _
        simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
        exact ⟨ev_lt s i, Nat.mod_lt _ (by positivity)⟩
      · intro i hi j hj hij
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
        simp only [Prod.mk.injEq] at hij
        obtain ⟨hi, r, hr, h⟩ := hi
        obtain ⟨hj, r', hr', h'⟩ := hj
        refine ev_od_inj s hi hj hij.1 ?_
        have := eq_of_bits (od_lt s i) (od_lt s j) n hn fun x hx =>
          red_agree hr hr' h h' hij.1 hx
        rw [← Nat.div_add_mod (od s i) (2 ^ (s - n)), this, hij.2, Nat.div_add_mod]
    refine le_trans (Nat.mul_le_mul_right _ this) (le_of_eq ?_)
    rw [Finset.card_product, Finset.card_range, Finset.card_range, mul_assoc, ← pow_add,
      Nat.sub_add_cancel hn, ← mul_pow]
    norm_num
  · have : Nat.count (fun i => ∃ r ≤ s, Red c (n, r, i / 4 ^ (s - r))) (4 ^ s) = 0 :=
      Nat.count_of_forall_not fun i _ ⟨r, hr, h⟩ => hn (le_trans h.1 hr)
    rw [this]; simp

/-- One half does not compute the other. -/
theorem Y1_not_le_Y0 : ¬ OracleComputability.TuringReducible Y1 Y0 := by
  rintro ⟨c, hc⟩
  obtain ⟨n, hn⟩ := om_random (prim_re (red_prim (OracleCode.encodeCode c)))
    (red_bound (OracleCode.encodeCode c))
  choose k d hk hd using hc
  let r := n + ∑ x ∈ Finset.range n, (k x + (d x).use)
  have big : ∀ x < n, k x + (d x).use ≤ r := fun x hx =>
    le_trans (Finset.single_le_sum (f := fun x => k x + (d x).use) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hx)) (Nat.le_add_left _ _)
  have hnr : n ≤ r := Nat.le_add_right _ _
  refine hn r ⟨hnr, fun x hx => ?_⟩
  have hb := big x hx
  have hrun : run r (PartOracle.ofSnapshot (word r (ev r (om r)))) c x = .halt (d x) := by
    refine run_halt_mono (by omega) (fun j hj b hbj => ?_) (hk x)
    rw [PartOracle.ofFun_apply] at hbj
    rw [PartOracle.ofSnapshot_apply, word_get]
    refine ⟨by omega, ?_⟩
    rw [← Option.some.inj hbj]
    unfold charFun
    exact decide_eq_decide.2 (bit_Y0 (by omega)).symm
  have he : nrun r (word r (ev r (om r))) (OracleCode.encodeCode c) x
      = encodeResult (.halt (d x)) := by
    unfold nrun; rw [OracleCode.ofNatCode_encodeCode, hrun]
  simp only [he]
  refine ⟨two_le_encodeResult_iff.2 ⟨_, rfl⟩, ?_⟩
  rw [encodeResult_halt_sub_unpair]
  show (d x).output = _
  rw [hd x]
  have hb1 := bit_Y1 (l := r) (x := x) (by omega)
  by_cases hy : x ∈ Y1
  · rw [hb1.2 hy, charFun_eq_true.2 hy]; rfl
  · have : bit r (od r (om r)) x < 2 := Nat.mod_lt _ (by norm_num)
    have h0 : bit r (od r (om r)) x ≠ 1 := fun h => hy (hb1.1 h)
    rw [charFun_eq_false.2 hy]
    show 0 = _
    omega

end PoC
