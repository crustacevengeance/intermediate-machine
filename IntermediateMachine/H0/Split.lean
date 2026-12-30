import IntermediateMachine.Degree.Incomplete
/-! An unbalanced splitting of the bits of Omega. Digits are in base 4 (two bits). Of each group of three digits, the
large part `ev` takes five bits and the small part `od` takes one bit (the low bit of the third digit).
Same proofs as in `Degree/Halves.lean`. The small part cannot be computed from the large part. -/
open OracleComputability
open PoC (om om_step om_prefix om_random bit word bit_prefix bit_prim word_prim word_get eq_of_bits word_consistent
  prim_re prim_forall_lt prim_pow chi ch rcomp rcompt rpair rprim rwith om_le_K)
namespace H0

/-- Number of bits of the large and of the small part of `l` digits. -/
def fo (l : ℕ) : ℕ := l / 3
def fe (l : ℕ) : ℕ := 2 * l - l / 3

def ev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | l + 1, i => if l % 3 = 2 then 2 * ev l (i / 4) + i % 4 / 2 else 4 * ev l (i / 4) + i % 4
def od : ℕ → ℕ → ℕ
  | 0, _ => 0
  | l + 1, i => if l % 3 = 2 then 2 * od l (i / 4) + i % 2 else od l (i / 4)

theorem fe_succ (l : ℕ) : fe (l + 1) = if l % 3 = 2 then fe l + 1 else fe l + 2 := by unfold fe; split <;> omega
theorem fo_succ (l : ℕ) : fo (l + 1) = if l % 3 = 2 then fo l + 1 else fo l := by unfold fo; split <;> omega
theorem fe_mono {r s : ℕ} (h : r ≤ s) : fe r ≤ fe s := by unfold fe; omega
theorem fo_mono {r s : ℕ} (h : r ≤ s) : fo r ≤ fo s := by unfold fo; omega
theorem fe_add_fo (l : ℕ) : fe l + fo l = 2 * l := by unfold fe fo; omega
theorem le_fe (l : ℕ) : l ≤ fe l := by unfold fe; omega

theorem ev_lt (l i : ℕ) : ev l i < 2 ^ fe l := by
  induction l generalizing i with
  | zero => simp [ev, fe]
  | succ l ih =>
    have := ih (i / 4)
    rw [ev, fe_succ]; split <;> rw [pow_add] <;> omega
theorem od_lt (l i : ℕ) : od l i < 2 ^ fo l := by
  induction l generalizing i with
  | zero => simp [od, fo]
  | succ l ih =>
    have := ih (i / 4)
    rw [od, fo_succ]; split
    · rw [pow_add]; omega
    · exact this

theorem ev_prefix {r s : ℕ} (h : r ≤ s) (i : ℕ) : ev r (i / 4 ^ (s - r)) = ev s i / 2 ^ (fe s - fe r) := by
  induction s, h using Nat.le_induction generalizing i with
  | base => simp
  | succ s h ih =>
    have hm := fe_mono h
    rw [show s + 1 - r = (s - r) + 1 by omega, pow_succ', ← Nat.div_div_eq_div_mul, ih, ev, fe_succ]
    split
    · rw [show fe s + 1 - fe r = (fe s - fe r) + 1 by omega, pow_succ' 2, ← Nat.div_div_eq_div_mul]
      congr 1; omega
    · rw [show fe s + 2 - fe r = 2 + (fe s - fe r) by omega, pow_add 2, ← Nat.div_div_eq_div_mul]
      congr 1; omega
theorem od_prefix {r s : ℕ} (h : r ≤ s) (i : ℕ) : od r (i / 4 ^ (s - r)) = od s i / 2 ^ (fo s - fo r) := by
  induction s, h using Nat.le_induction generalizing i with
  | base => simp
  | succ s h ih =>
    have hm := fo_mono h
    rw [show s + 1 - r = (s - r) + 1 by omega, pow_succ', ← Nat.div_div_eq_div_mul, ih, od, fo_succ]
    split
    · rw [show fo s + 1 - fo r = (fo s - fo r) + 1 by omega, pow_succ' 2, ← Nat.div_div_eq_div_mul]
      congr 1; omega
    · rfl

theorem ev_od_inj (l : ℕ) {i j : ℕ} (hi : i < 4 ^ l) (hj : j < 4 ^ l)
    (h1 : ev l i = ev l j) (h2 : od l i = od l j) : i = j := by
  induction l generalizing i j with
  | zero => simp at hi hj; omega
  | succ l ih =>
    rw [pow_succ] at hi hj
    rw [ev, ev] at h1; rw [od, od] at h2
    have := ih (i := i / 4) (j := j / 4) (by omega) (by omega)
    split at h1 <;> rename_i hl <;> simp only [hl, ite_true, ite_false] at h2
    · have := this (by omega) (by omega); omega
    · have := this (by omega) h2; omega

theorem iter_prim {F : ℕ × ℕ → ℕ → ℕ} (hF : Primrec₂ F) {g : ℕ → ℕ → ℕ} (h0 : ∀ i, g 0 i = 0)
    (hs : ∀ l i, g (l + 1) i = F (l, i) (g l (i / 4))) : Primrec₂ g := by
  have step : Primrec₂ fun (p : ℕ × ℕ) (q : ℕ × ℕ) => F (q.1, p.2 / 4 ^ (p.1 - 1 - q.1)) q.2 :=
    hF.comp ((Primrec.fst.comp Primrec.snd).pair (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst)
      ((prim_pow 4).comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.const 1)) (Primrec.fst.comp Primrec.snd))))) (Primrec.snd.comp Primrec.snd)
  have h := (Primrec.nat_rec (f := fun _ : ℕ × ℕ => 0) (Primrec.const 0) step).comp Primrec.id Primrec.fst
  refine h.of_eq fun ⟨l, i⟩ => ?_
  have key : ∀ k ≤ l, Nat.rec (motive := fun _ => ℕ) 0 (fun n m => F (n, i / 4 ^ (l - 1 - n)) m) k
      = g k (i / 4 ^ (l - k)) := by
    intro k
    induction k with
    | zero => intro _; exact (h0 _).symm
    | succ k ih =>
      intro hk
      simp only
      rw [ih (by omega), hs, Nat.div_div_eq_div_mul, ← pow_succ, show l - (k + 1) + 1 = l - k by omega,
        show l - 1 - k = l - (k + 1) by omega]
  have := key l le_rfl
  simpa using this

theorem mod3_prim : PrimrecPred fun p : (ℕ × ℕ) × ℕ => p.1.1 % 3 = 2 :=
  Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 3)) (Primrec.const 2)
theorem ev_prim : Primrec₂ ev := by
  have i : Primrec fun p : (ℕ × ℕ) × ℕ => p.1.2 := Primrec.snd.comp Primrec.fst
  have v : Primrec fun p : (ℕ × ℕ) × ℕ => p.2 := Primrec.snd
  have c := fun n : ℕ => Primrec.const (α := (ℕ × ℕ) × ℕ) n
  have d := Primrec.nat_mod.comp i (c 4)
  refine iter_prim (F := fun p v => if p.1 % 3 = 2 then 2 * v + p.2 % 4 / 2 else 4 * v + p.2 % 4) ?_
    (fun _ => rfl) fun _ _ => rfl
  exact Primrec.ite mod3_prim (Primrec.nat_add.comp (Primrec.nat_mul.comp (c 2) v) (Primrec.nat_div.comp d (c 2)))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (c 4) v) d)
theorem od_prim : Primrec₂ od := by
  have i : Primrec fun p : (ℕ × ℕ) × ℕ => p.1.2 := Primrec.snd.comp Primrec.fst
  have v : Primrec fun p : (ℕ × ℕ) × ℕ => p.2 := Primrec.snd
  have c := fun n : ℕ => Primrec.const (α := (ℕ × ℕ) × ℕ) n
  refine iter_prim (F := fun p v => if p.1 % 3 = 2 then 2 * v + p.2 % 2 else v) ?_ (fun _ => rfl) fun _ _ => rfl
  exact Primrec.ite mod3_prim (Primrec.nat_add.comp (Primrec.nat_mul.comp (c 2) v) (Primrec.nat_mod.comp i (c 2))) v
theorem fe_prim : Primrec fe := Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
  (Primrec.nat_div.comp Primrec.id (Primrec.const 3))
theorem fo_prim : Primrec fo := Primrec.nat_div.comp Primrec.id (Primrec.const 3)

/-- The two parts, as sets of numbers (positions of the bits `1`). -/
def Y0 : Set ℕ := {x | bit (fe (x + 1)) (ev (x + 1) (om (x + 1))) x = 1}
def Y1 : Set ℕ := {x | bit (fo (3 * (x + 1))) (od (3 * (x + 1)) (om (3 * (x + 1)))) x = 1}

theorem ev_om {r s : ℕ} (h : r ≤ s) : ev r (om r) = ev s (om s) / 2 ^ (fe s - fe r) := by
  rw [← ev_prefix h, om_prefix h]
theorem od_om {r s : ℕ} (h : r ≤ s) : od r (om r) = od s (om s) / 2 ^ (fo s - fo r) := by
  rw [← od_prefix h, om_prefix h]
theorem bit_ev {r s x : ℕ} (hr : x < fe r) (hs : x < fe s) : bit (fe r) (ev r (om r)) x = bit (fe s) (ev s (om s)) x := by
  rcases le_total r s with h | h
  · rw [ev_om h, bit_prefix hr (fe_mono h)]
  · rw [ev_om h, bit_prefix hs (fe_mono h)]
theorem bit_od {r s x : ℕ} (hr : x < fo r) (hs : x < fo s) : bit (fo r) (od r (om r)) x = bit (fo s) (od s (om s)) x := by
  rcases le_total r s with h | h
  · rw [od_om h, bit_prefix hr (fo_mono h)]
  · rw [od_om h, bit_prefix hs (fo_mono h)]
theorem bit_Y0 {l x : ℕ} (hx : x < fe l) : bit (fe l) (ev l (om l)) x = 1 ↔ x ∈ Y0 := by
  rw [bit_ev hx (s := x + 1) (le_fe (x + 1))]; rfl
theorem bit_Y1 {l x : ℕ} (hx : x < fo l) : bit (fo l) (od l (om l)) x = 1 ↔ x ∈ Y1 := by
  rw [bit_od hx (s := 3 * (x + 1)) (by unfold fo; omega)]; rfl

/-- The test built from a reduction `c`: at level `n`, the words whose small part is predicted by `c` on the first `n`
bits, with the large part as oracle. -/
def Red (c : ℕ) (q : ℕ × ℕ × ℕ) : Prop :=
  q.1 ≤ fo q.2.1 ∧ ∀ x < q.1,
    2 ≤ nrun q.2.1 (word (fe q.2.1) (ev q.2.1 q.2.2)) c x ∧
    (nrun q.2.1 (word (fe q.2.1) (ev q.2.1 q.2.2)) c x - 2).unpair.1 = bit (fo q.2.1) (od q.2.1 q.2.2) x

theorem red_prim (c : ℕ) : PrimrecPred (Red c) := by
  have n : Primrec fun q : ℕ × ℕ × ℕ => q.1 := Primrec.fst
  have r : Primrec fun q : ℕ × ℕ × ℕ => q.2.1 := Primrec.fst.comp Primrec.snd
  have i : Primrec fun q : ℕ × ℕ × ℕ => q.2.2 := Primrec.snd.comp Primrec.snd
  have run : Primrec fun p : (ℕ × ℕ × ℕ) × ℕ =>
      nrun p.1.2.1 (word (fe p.1.2.1) (ev p.1.2.1 p.1.2.2)) c p.2 :=
    nrun_primrec.comp ((((r.comp Primrec.fst).pair (word_prim.comp (fe_prim.comp (r.comp Primrec.fst))
      (ev_prim.comp (r.comp Primrec.fst) (i.comp Primrec.fst)))).pair (Primrec.const c)).pair Primrec.snd)
  have b : Primrec fun p : (ℕ × ℕ × ℕ) × ℕ => bit (fo p.1.2.1) (od p.1.2.1 p.1.2.2) p.2 :=
    bit_prim.comp (((fo_prim.comp (r.comp Primrec.fst)).pair (od_prim.comp (r.comp Primrec.fst)
      (i.comp Primrec.fst))).pair Primrec.snd)
  exact (Primrec.nat_le.comp n (fo_prim.comp r)).and (prim_forall_lt
    ((Primrec.nat_le.comp (Primrec.const 2) run).and (Primrec.eq.comp (Primrec.fst.comp
      (Primrec.unpair.comp (Primrec.nat_sub.comp run (Primrec.const 2)))) b)) n)

/-- What a predicted word gives: the computation halts, with the right bit. -/
theorem red_run {c n r i x : ℕ} (h : Red c (n, r, i)) (hx : x < n) :
    ∃ d, run r (PartOracle.ofSnapshot (word (fe r) (ev r i))) (OracleCode.ofNatCode c) x = .halt d ∧
      d.output = bit (fo r) (od r i) x := by
  obtain ⟨h1, h2⟩ := h.2 x hx
  obtain ⟨d, hd⟩ := two_le_encodeResult_iff.1 h1
  refine ⟨d, hd, ?_⟩
  rw [← h2]; unfold nrun; rw [hd, encodeResult_halt_sub_unpair]

/-- Two predicted words with the same large part have the same first `n` small bits. -/
theorem red_agree {c n s r r' i i' : ℕ} (hr : r ≤ s) (hr' : r' ≤ s)
    (h : Red c (n, r, i / 4 ^ (s - r))) (h' : Red c (n, r', i' / 4 ^ (s - r')))
    (he : ev s i = ev s i') {x : ℕ} (hx : x < n) : bit (fo s) (od s i) x = bit (fo s) (od s i') x := by
  obtain ⟨d, hd, ho⟩ := red_run h hx
  obtain ⟨d', hd', ho'⟩ := red_run h' hx
  have hn : n ≤ fo r := h.1
  have hn' : n ≤ fo r' := h'.1
  rw [ev_prefix hr] at hd
  rw [ev_prefix hr', ← he] at hd'
  rw [od_prefix hr, bit_prefix (by omega) (fo_mono hr)] at ho
  rw [od_prefix hr', bit_prefix (by omega) (fo_mono hr')] at ho'
  rw [← ho, ← ho', run_halt_unique (word_consistent (fe_mono hr)) (word_consistent (fe_mono hr')) hd hd']

open Classical in
theorem red_bound (c n s : ℕ) :
    Nat.count (fun i => ∃ r ≤ s, Red c (n, r, i / 4 ^ (s - r))) (4 ^ s) * 2 ^ n ≤ 4 ^ s := by
  by_cases hn : n ≤ fo s
  · rw [Nat.count_eq_card_filter_range]
    have : ((Finset.range (4 ^ s)).filter fun i => ∃ r ≤ s, Red c (n, r, i / 4 ^ (s - r))).card
        ≤ (Finset.range (2 ^ fe s) ×ˢ Finset.range (2 ^ (fo s - n))).card := by
      refine Finset.card_le_card_of_injOn (fun i => (ev s i, od s i % 2 ^ (fo s - n))) ?_ ?_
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
        rw [← Nat.div_add_mod (od s i) (2 ^ (fo s - n)), this, hij.2, Nat.div_add_mod]
    refine le_trans (Nat.mul_le_mul_right _ this) (le_of_eq ?_)
    rw [Finset.card_product, Finset.card_range, Finset.card_range, mul_assoc, ← pow_add,
      Nat.sub_add_cancel hn, ← pow_add, fe_add_fo, pow_mul]
    norm_num
  · have : Nat.count (fun i => ∃ r ≤ s, Red c (n, r, i / 4 ^ (s - r))) (4 ^ s) = 0 :=
      Nat.count_of_forall_not fun i _ ⟨r, hr, h⟩ => hn (le_trans h.1 (fo_mono hr))
    rw [this]; simp

/-- The large part does not compute the small part. -/
theorem Y1_not_le_Y0 : ¬ OracleComputability.TuringReducible Y1 Y0 := by
  rintro ⟨c, hc⟩
  obtain ⟨n, hn⟩ := om_random (prim_re (red_prim (OracleCode.encodeCode c)))
    (red_bound (OracleCode.encodeCode c))
  choose k d hk hd using hc
  let r := 3 * n + ∑ x ∈ Finset.range n, (k x + (d x).use)
  have big : ∀ x < n, k x + (d x).use ≤ r := fun x hx =>
    le_trans (Finset.single_le_sum (f := fun x => k x + (d x).use) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hx)) (Nat.le_add_left _ _)
  have hnr : 3 * n ≤ r := Nat.le_add_right _ _
  have hnf : n ≤ fo r := by unfold fo; omega
  refine hn r ⟨hnf, fun x hx => ?_⟩
  have hb := big x hx
  have hrf := le_fe r
  have hrun : run r (PartOracle.ofSnapshot (word (fe r) (ev r (om r)))) c x = .halt (d x) := by
    refine run_halt_mono (by omega) (fun j hj b hbj => ?_) (hk x)
    rw [PartOracle.ofFun_apply] at hbj
    rw [PartOracle.ofSnapshot_apply, word_get]
    refine ⟨by omega, ?_⟩
    rw [← Option.some.inj hbj]
    unfold charFun
    exact decide_eq_decide.2 (bit_Y0 (by omega)).symm
  have he : nrun r (word (fe r) (ev r (om r))) (OracleCode.encodeCode c) x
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
  · have : bit (fo r) (od r (om r)) x < 2 := Nat.mod_lt _ (by norm_num)
    have h0 : bit (fo r) (od r (om r)) x ≠ 1 := fun h => hy (hb1.1 h)
    rw [charFun_eq_false.2 hy]
    show 0 = _
    omega

/-- The prefixes of the large part are computable from `Y0`. -/
theorem prefix_Y0 : Nat.RecursiveIn {chi Y0} fun l => Part.some (ev l (om l)) := by
  have hY : Nat.RecursiveIn {chi Y0} fun n => Part.some (ch Y0 n) := .oracle _ rfl
  have u : Primrec fun q : ℕ => q.unpair.2 := Primrec.snd.comp Primrec.unpair
  have hstep : Nat.RecursiveIn {chi Y0} fun q : ℕ =>
      Part.some (2 * q.unpair.2.unpair.2 + ch Y0 q.unpair.2.unpair.1) :=
    rwith (F := fun q v => 2 * q.unpair.2.unpair.2 + v)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
        ((u.comp u).comp Primrec.fst)) Primrec.snd)
      (rcompt (ch Y0) hY (rprim (Primrec.fst.comp (Primrec.unpair.comp u)))) fun _ => rfl
  have h := rcomp (Nat.RecursiveIn.prec (rprim (Primrec.const 0)) hstep)
    (rprim (Primrec₂.natPair.comp (Primrec.const 0) fe_prim))
  refine h.of_eq fun l => ?_
  simp only [Nat.unpair_pair]
  have key : ∀ n ≤ fe l, (Nat.rec (Part.some 0) (fun y IH => IH >>= fun i => Part.some (2 * i + ch Y0 y)) n
        : Part ℕ) = Part.some (ev l (om l) / 2 ^ (fe l - n)) := by
    intro n
    induction n with
    | zero => intro _; rw [Nat.sub_zero, Nat.div_eq_of_lt (ev_lt _ _)]; rfl
    | succ n ih =>
      intro hn
      have hb := bit_Y0 (l := l) (x := n) (by omega)
      unfold bit at hb
      rw [show fe l - 1 - n = fe l - (n + 1) by omega] at hb
      have h2 := ih (by omega)
      rw [show fe l - n = (fe l - (n + 1)) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul] at h2
      show (Nat.rec (Part.some 0) (fun y IH => IH >>= fun i => Part.some (2 * i + ch Y0 y)) n : Part ℕ) >>= _ = _
      rw [h2, Part.bind_eq_bind, Part.bind_some, Part.some_inj]
      unfold ch
      split
      · next h => have := hb.2 h; omega
      · next h => have : ¬ _ := fun g => h (hb.1 g)
                  omega
  have := key (fe l) le_rfl
  rw [Nat.sub_self, pow_zero, Nat.div_one] at this
  exact this

theorem Y1_le_K : Nat.RecursiveIn {chi PoC.K} (chi Y1) := by
  have t : Primrec fun x : ℕ => 3 * (x + 1) := Primrec.nat_mul.comp (Primrec.const 3) Primrec.succ
  refine rwith (F := fun x v => bit (fo (3 * (x + 1))) (od (3 * (x + 1)) v) x)
    (bit_prim.comp (((fo_prim.comp (t.comp Primrec.fst)).pair (od_prim.comp (t.comp Primrec.fst) Primrec.snd)).pair
      Primrec.fst)) (rcompt om om_le_K (rprim t)) fun x => ?_
  have h : x ∈ Y1 ↔ bit (fo (3 * (x + 1))) (od (3 * (x + 1)) (om (3 * (x + 1)))) x = 1 := Iff.rfl
  have : bit (fo (3 * (x + 1))) (od (3 * (x + 1)) (om (3 * (x + 1)))) x < 2 := Nat.mod_lt _ (by norm_num)
  unfold ch
  split
  · next g => exact (h.1 g).symm
  · next g => have : ¬ _ := fun k => g (h.2 k)
              omega

/-- A set that can be computed from the large part does not compute the halting problem. -/
theorem incomplete_of_le_Y0 {S : Set ℕ} (hS : Nat.RecursiveIn {chi Y0} (chi S)) :
    ¬ _root_.TuringReducible (chi PoC.K) (chi S) := by
  intro h
  have h1 : _root_.TuringReducible (chi Y1) (chi Y0) :=
    _root_.TuringReducible.trans (_root_.TuringReducible.trans (RecursiveIn.iff_nat.2 Y1_le_K) h)
      (RecursiveIn.iff_nat.2 hS)
  have e : ∀ S : Set ℕ, OracleComputability.mathlibOracle (OracleComputability.charFun S) = chi S := by
    intro S; funext n
    unfold OracleComputability.mathlibOracle PoC.chi PoC.ch
    by_cases hn : n ∈ S
    · rw [OracleComputability.charFun_eq_true.2 hn]; simp [hn, OracleComputability.natOfBool]
    · rw [OracleComputability.charFun_eq_false.2 hn]; simp [hn, OracleComputability.natOfBool]
  refine Y1_not_le_Y0 (OracleComputability.turingReducible_of_mathlib ?_)
  unfold OracleComputability.MathlibTuringReducible
  rw [e, e]
  exact RecursiveIn.iff_nat.1 h1

end H0
