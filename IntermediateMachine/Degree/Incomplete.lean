import IntermediateMachine.Degree.Tail
import Mathlib.Computability.TuringDegree
/-! Assembly: `A` is c.e., not computable, and does not compute the halting problem. -/
open Nat.Partrec Nat.Partrec.Code
namespace PoC

/-- `A`, as a set of numbers. -/
def ASet : Set ℕ := {x | A x.unpair}
/-- The halting problem. -/
def K : Set ℕ := {x | (eval (Denumerable.ofNat Code x.unpair.1) x.unpair.2).Dom}
open Classical in
/-- Characteristic function. -/
noncomputable def ch (S : Set ℕ) (n : ℕ) : ℕ := if n ∈ S then 1 else 0
/-- The same, in Mathlib's format. -/
noncomputable def chi (S : Set ℕ) : ℕ →. ℕ := fun n => Part.some (ch S n)

section outils
variable {O : Set (ℕ →. ℕ)}
theorem rcomp {f : ℕ →. ℕ} {g : ℕ → ℕ} (hf : Nat.RecursiveIn O f)
    (hg : Nat.RecursiveIn O fun n => Part.some (g n)) : Nat.RecursiveIn O fun n => f (g n) :=
  (hf.comp hg).of_eq fun n => Part.bind_some (g n) f
theorem rcompt (f : ℕ → ℕ) {g : ℕ → ℕ} (hf : Nat.RecursiveIn O fun n => Part.some (f n))
    (hg : Nat.RecursiveIn O fun n => Part.some (g n)) :
    Nat.RecursiveIn O fun n => Part.some (f (g n)) :=
  rcomp (f := fun n => Part.some (f n)) hf hg
theorem rpair {f g : ℕ → ℕ} (hf : Nat.RecursiveIn O fun n => Part.some (f n))
    (hg : Nat.RecursiveIn O fun n => Part.some (g n)) :
    Nat.RecursiveIn O fun n => Part.some (Nat.pair (f n) (g n)) :=
  (hf.pair hg).of_eq fun n => by simp [Seq.seq]
theorem rprim {g : ℕ → ℕ} (hg : Primrec g) : Nat.RecursiveIn O fun n => Part.some (g n) :=
  (Primrec.nat_iff.1 hg).recursiveIn
/-- A primitive recursive function of the input and of a value computed with the oracle. -/
theorem rwith {f g : ℕ → ℕ} {F : ℕ → ℕ → ℕ} (hF : Primrec₂ F)
    (hf : Nat.RecursiveIn O fun n => Part.some (f n)) (H : ∀ n, g n = F n (f n)) :
    Nat.RecursiveIn O fun n => Part.some (g n) := by
  have hF' : Primrec fun p : ℕ => F p.unpair.1 p.unpair.2 :=
    hF.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
  exact (rcomp (rprim hF') (rpair (rprim Primrec.id) hf)).of_eq fun n => by simp [H]
end outils

/-- The prefixes of the high half are computable from `Y0`. -/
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
    (rprim (Primrec₂.natPair.comp (Primrec.const 0) Primrec.id))
  refine h.of_eq fun l => ?_
  simp only [id, Nat.unpair_pair]
  induction l with
  | zero => simp [ev]
  | succ l ih =>
    simp only [ih]
    simp only [Part.bind_eq_bind, Part.bind_some, Part.some_inj]
    have h1 := ev_succ l (om (l + 1))
    rw [om_step] at h1
    rw [h1]
    have hiff : l ∈ Y0 ↔ ev (l + 1) (om (l + 1)) % 2 = 1 := Iff.rfl
    rw [h1] at hiff
    unfold ch
    split
    · next h => have := hiff.1 h; omega
    · next h => have : ¬ _ := fun g => h (hiff.2 g)
                omega

/-- The observed value is eventually the true one. -/
theorem top_limit {c : ℕ} (hc : ∀ l i, i < 4 ^ l → ((∃ t, halts c (4 ^ l + i) t) ↔ i ≤ om l))
    (l : ℕ) : ∃ T, ∀ t ≥ T, top c l t = om l := by
  have h0 := om_lt l
  obtain ⟨T, hT⟩ := (hc l (om l) h0).2 le_rfl
  refine ⟨T, fun t ht => le_antisymm ?_ ?_⟩
  · have hp : 0 < 4 ^ l := by positivity
    by_cases hz : top c l t = 0
    · omega
    · have h1 : top c l t ≤ 4 ^ l - 1 := Nat.findGreatest_le _
      have h2 : halts c (4 ^ l + top c l t) t :=
        Nat.findGreatest_of_ne_zero (P := fun i => halts c (4 ^ l + i) t) rfl hz
      exact (hc l _ (by omega)).1 ⟨t, h2⟩
  · exact Nat.le_findGreatest (P := fun i => halts c (4 ^ l + i) t) (by omega) (halts_mono ht hT)

/-- Two times between which no watcher of the row halts see the same value. -/
theorem top_eq {c n m t₀ t : ℕ} (hc : c < n) (hn : 1 < n) (hm : m ≤ t₀) (ht : t₀ ≤ t)
    (hp : price n t ≤ m) : top c (len n) t = top c (len n) t₀ := by
  obtain ⟨h1, h2⟩ := lg_spec (show 0 < n by omega)
  have hl : 1 ≤ lg n := by
    rcases Nat.eq_zero_or_pos (lg n) with h | h
    · rw [h] at h2; omega
    · exact h
  have h4 : 2 * 4 ^ len n ≤ n ^ 4 := by
    calc 2 * 4 ^ len n ≤ 4 * 4 ^ len n := Nat.mul_le_mul_right _ (by norm_num)
      _ = 4 ^ (2 * lg n) := by rw [← pow_succ']; congr 1; unfold len; omega
      _ = (2 ^ lg n) ^ 4 := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ n ^ 4 := Nat.pow_le_pow_left h1 4
  have hp4 : 0 < 4 ^ len n := by positivity
  have key : ∀ s s', (∀ i < 4 ^ len n, halts c (4 ^ len n + i) s → halts c (4 ^ len n + i) s') →
      top c (len n) s ≤ top c (len n) s' := by
    intro s s' H
    by_cases hz : top c (len n) s = 0
    · omega
    · have h5 : top c (len n) s ≤ 4 ^ len n - 1 := Nat.findGreatest_le _
      have h6 : halts c (4 ^ len n + top c (len n) s) s :=
        Nat.findGreatest_of_ne_zero (P := fun i => halts c (4 ^ len n + i) s) rfl hz
      exact Nat.le_findGreatest (P := fun i => halts c (4 ^ len n + i) s') h5
        (H _ (by omega) h6)
  refine le_antisymm (key _ _ fun i hi h => ?_) (key _ _ fun i _ h => halts_mono ht h)
  exact halts_mono (hp.trans hm) (cover hc (by omega) h)

/-- `A` is computable from one half of Omega. -/
theorem A_le_Y0 : Nat.RecursiveIn {chi Y0} (chi ASet) := by
  obtain ⟨c, hc⟩ := watcher
  obtain ⟨N₀, hN₀⟩ := not_exceptional c
  set N := N₀ + c + 2 with hN
  -- the small rows: a finite table, summarised by one number `T`
  have hT : ∃ T, ∀ n < N, ∀ t, First n t → t ≤ T := by
    have : ∀ n, ∃ T, ∀ t, First n t → t ≤ T := fun n => by
      by_cases h : ∃ t, First n t
      · obtain ⟨t, ht⟩ := h
        exact ⟨t, fun t' h' => (first_unique h' ht).le⟩
      · exact ⟨0, fun t ht => absurd ⟨t, ht⟩ h⟩
    choose T hT using this
    exact ⟨(Finset.range N).sup T, fun n hn t ht =>
      (hT n t ht).trans (Finset.le_sup (f := T) (Finset.mem_range.2 hn))⟩
  obtain ⟨T, hT⟩ := hT
  -- `Stop`: the time at which one can answer; `Ans`: the answer
  let Stop : ℕ × ℕ → ℕ → Prop := fun q t => q.1.unpair.2 ≤ t ∧
    ((q.1.unpair.1 < N ∧ T ≤ t) ∨
      (N ≤ q.1.unpair.1 ∧ ev (len q.1.unpair.1) (top c (len q.1.unpair.1) t) = q.2))
  let Ans : ℕ × ℕ → ℕ → Prop := fun q t =>
    ∃ t' < t + 1, First q.1.unpair.1 t' ∧ price q.1.unpair.1 t' ≤ q.1.unpair.2
  have n : Primrec fun q : ℕ × ℕ => q.1.unpair.1 := Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
  have m : Primrec fun q : ℕ × ℕ => q.1.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
  have pStop : PrimrecPred fun p : (ℕ × ℕ) × ℕ => Stop p.1 p.2 := by
    have n' := n.comp (Primrec.fst (α := ℕ × ℕ) (β := ℕ))
    have m' := m.comp (Primrec.fst (α := ℕ × ℕ) (β := ℕ))
    exact (Primrec.nat_le.comp m' Primrec.snd).and
      (((Primrec.nat_lt.comp n' (Primrec.const N)).and
        (Primrec.nat_le.comp (Primrec.const T) Primrec.snd)).or
      ((Primrec.nat_le.comp (Primrec.const N) n').and
        (Primrec.eq.comp (ev_prim.comp (len_prim.comp n') ((top_prim c).comp
          ((len_prim.comp n').pair Primrec.snd))) (Primrec.snd.comp Primrec.fst))))
  have pAns : PrimrecPred fun p : (ℕ × ℕ) × ℕ => Ans p.1 p.2 := by
    have n' := n.comp (Primrec.fst.comp (Primrec.fst (α := (ℕ × ℕ) × ℕ) (β := ℕ)))
    have m' := m.comp (Primrec.fst.comp (Primrec.fst (α := (ℕ × ℕ) × ℕ) (β := ℕ)))
    exact prim_exists_lt (P := fun (p : (ℕ × ℕ) × ℕ) t' =>
        First p.1.1.unpair.1 t' ∧ price p.1.1.unpair.1 t' ≤ p.1.1.unpair.2)
      (f := fun p => p.2 + 1)
      ((first_prim.comp (n'.pair Primrec.snd)).and
        (Primrec.nat_le.comp (price_prim.comp n' Primrec.snd) m'))
      (Primrec.succ.comp Primrec.snd)
  classical
  let f : ℕ × ℕ →. ℕ := fun q =>
    (Nat.rfind fun t => Part.some (decide (Stop q t))).map fun t => if Ans q t then 1 else 0
  have hf : Partrec f := by
    have hd : Computable₂ fun (q : ℕ × ℕ) (t : ℕ) => decide (Stop q t) := pStop.decide.to_comp
    exact (Partrec.rfind hd.partrec₂).map
      (Primrec.ite pAns (Primrec.const 1) (Primrec.const 0)).to_comp.to₂
  have hf' : Nat.RecursiveIn {chi Y0} fun x : ℕ => f x.unpair :=
    (Partrec.nat_iff.1 (hf.comp Computable.unpair)).recursiveIn
  have hv : Nat.RecursiveIn {chi Y0} fun x : ℕ =>
      Part.some (ev (len x.unpair.1) (om (len x.unpair.1))) :=
    rcompt (fun l => ev l (om l)) prefix_Y0 (rprim (len_prim.comp (Primrec.fst.comp Primrec.unpair)))
  refine (rcomp hf' (rpair (rprim Primrec.id) hv)).of_eq fun x => ?_
  simp only [Nat.unpair_pair, id]
  set q : ℕ × ℕ := (x, ev (len x.unpair.1) (om (len x.unpair.1))) with hq
  -- the search ends
  have hex : ∃ t, Stop q t := by
    by_cases h : x.unpair.1 < N
    · exact ⟨max x.unpair.2 T, le_max_left _ _, Or.inl ⟨h, le_max_right _ _⟩⟩
    · obtain ⟨T', hT'⟩ := top_limit hc (len x.unpair.1)
      refine ⟨max x.unpair.2 T', le_max_left _ _, Or.inr ⟨not_lt.1 h, ?_⟩⟩
      show ev _ (top c (len x.unpair.1) _) = ev _ _
      rw [hT' _ (le_max_right _ _)]
  -- the answer is right
  have hans : ∀ t, Stop q t → (Ans q t ↔ x ∈ ASet) := by
    rintro t ⟨hmt, hs⟩
    show (∃ t' < t + 1, First x.unpair.1 t' ∧ price x.unpair.1 t' ≤ x.unpair.2) ↔
      A (x.unpair.1, x.unpair.2)
    rw [A_iff_first]
    constructor
    · rintro ⟨t', _, h⟩; exact ⟨t', h⟩
    · rintro ⟨t', h1, h2⟩
      refine ⟨t', ?_, h1, h2⟩
      by_contra hlt
      rcases hs with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · have := hT _ h3 t' h1; omega
      · have h3' : N ≤ x.unpair.1 := h3
        refine hN₀ x.unpair.1 (by omega) t' h1 ?_
        rw [top_eq (c := c) (m := x.unpair.2) (t₀ := t) (by omega) (by omega) hmt (by omega) h2]
        exact h4
  have hmem : Nat.find hex ∈ Nat.rfind fun t => Part.some (decide (Stop q t)) := by
    refine Nat.mem_rfind.2 ⟨?_, fun {k} hk => ?_⟩
    · exact Part.mem_some_iff.2 (decide_eq_true (Nat.find_spec hex)).symm
    · exact Part.mem_some_iff.2 (decide_eq_false (Nat.find_min hex hk)).symm
  show Part.map _ _ = Part.some (ch ASet x)
  rw [Part.eq_some_iff.2 hmem, Part.map_some]
  congr 1
  unfold ch
  simp only [hans _ (Nat.find_spec hex)]

/-- Omega is computable from the halting problem. -/
theorem om_le_K : Nat.RecursiveIn {chi K} fun l => Part.some (om l) := by
  obtain ⟨c, hc⟩ := watcher
  have hK : Nat.RecursiveIn {chi K} fun n => Part.some (ch K n) := .oracle _ rfl
  have l : Primrec fun q : ℕ => q.unpair.1 := Primrec.fst.comp Primrec.unpair
  have i : Primrec fun q : ℕ => q.unpair.2 := Primrec.snd.comp Primrec.unpair
  have w := (prim_pow 4).comp l
  have hq : Primrec fun q : ℕ => Nat.pair c (4 ^ q.unpair.1 + (q.unpair.2 + 1)) :=
    Primrec₂.natPair.comp (Primrec.const c) (Primrec.nat_add.comp w (Primrec.succ.comp i))
  have hg : Nat.RecursiveIn {chi K} fun q : ℕ => Part.some
      (if q.unpair.2 + 1 < 4 ^ q.unpair.1 then
        ch K (Nat.pair c (4 ^ q.unpair.1 + (q.unpair.2 + 1))) else 0) :=
    rwith (F := fun q v => if q.unpair.2 + 1 < 4 ^ q.unpair.1 then v else 0)
      (Primrec.ite (Primrec.nat_lt.comp (Primrec.succ.comp (i.comp Primrec.fst))
        (w.comp Primrec.fst)) Primrec.snd (Primrec.const 0)) (rcompt (ch K) hK (rprim hq)) fun _ => rfl
  refine (Nat.RecursiveIn.rfind hg).of_eq fun l => ?_
  have hlt := om_lt l
  have hval : ∀ n, (if n + 1 < 4 ^ l then ch K (Nat.pair c (4 ^ l + (n + 1))) else 0) = 0
      ↔ om l ≤ n := by
    intro n
    by_cases h : n + 1 < 4 ^ l
    · rw [ite_eq_left h]
      have h1 : Nat.pair c (4 ^ l + (n + 1)) ∈ K ↔ n + 1 ≤ om l := by
        rw [← hc l _ h, ← dom_iff]
        show (eval (Denumerable.ofNat Code (Nat.unpair _).1) (Nat.unpair _).2).Dom ↔ _
        rw [Nat.unpair_pair]
      unfold ch
      split
      · next h2 => have := h1.1 h2; omega
      · next h2 => have : ¬ _ := fun g => h2 (h1.2 g)
                   omega
    · rw [ite_eq_right h]; omega
  refine Part.eq_some_iff.2 (Nat.mem_rfind.2 ⟨?_, fun {k} hk => ?_⟩)
  · show true ∈ Part.map (fun m => decide (m = 0)) (Part.some _)
    rw [Part.map_some, Part.mem_some_iff]
    have h := (hval (om l)).2 le_rfl
    simp only [Nat.unpair_pair, h, decide_true]
  · have := mt (hval k).1 (by omega)
    simpa using this

theorem Y1_le_K : Nat.RecursiveIn {chi K} (chi Y1) := by
  refine rwith (F := fun x v => od (x + 1) v % 2)
    (Primrec.nat_mod.comp (od_prim.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)
      (Primrec.const 2)) (rcompt om om_le_K (rprim Primrec.succ)) fun x => ?_
  have h : x ∈ Y1 ↔ od (x + 1) (om (x + 1)) % 2 = 1 := Iff.rfl
  unfold ch
  split
  · next g => exact (h.1 g).symm
  · next g => have : ¬ _ := fun k => g (h.2 k)
              show 0 = od (x + 1) (om (x + 1)) % 2
              omega

/-- Every c.e. set is computable from the halting problem. -/
theorem re_le_K {S : Set ℕ} (hS : REPred (· ∈ S)) : Nat.RecursiveIn {chi K} (chi S) := by
  obtain ⟨e, he⟩ := re_code hS
  have hK : Nat.RecursiveIn {chi K} fun n => Part.some (ch K n) := .oracle _ rfl
  refine (rcompt (ch K) hK (rprim (Primrec₂.natPair.comp (Primrec.const e) Primrec.id))).of_eq fun x => ?_
  have h : Nat.pair e x ∈ K ↔ x ∈ S := by
    rw [he x, ← dom_iff]
    show (eval (Denumerable.ofNat Code (Nat.unpair _).1) (Nat.unpair _).2).Dom ↔ _
    rw [Nat.unpair_pair]; rfl
  show Part.some (ch K (Nat.pair e x)) = Part.some (ch S x)
  have h' : ch K (Nat.pair e x) = ch S x := by
    unfold ch
    by_cases g : x ∈ S
    · rw [ite_eq_left g, ite_eq_left (h.2 g)]
    · rw [ite_eq_right g, ite_eq_right (mt h.1 g)]
  rw [h']

theorem ASet_re : REPred (· ∈ ASet) := by
  have : Partrec _ := Partrec.comp A_re Computable.unpair
  exact this

theorem ASet_not_computable : ¬ ComputablePred (· ∈ ASet) := by
  rintro ⟨d, h⟩
  refine A_not_computable ⟨fun p => decidable_of_iff (Nat.pair p.1 p.2 ∈ ASet)
    (by show A (Nat.unpair _) ↔ _; rw [Nat.unpair_pair]), ?_⟩
  refine (h.comp (Primrec₂.natPair.comp Primrec.fst Primrec.snd).to_comp).of_eq fun p => ?_
  apply decide_eq_decide.2
  show A (Nat.unpair _) ↔ _
  rw [Nat.unpair_pair]

/-- THEOREM. The explicit set `A` is c.e. and its Turing degree is strictly between
that of the computable sets and that of the halting problem. Everything is in Mathlib's vocabulary. -/
theorem A_intermediate :
    REPred (· ∈ ASet) ∧ ¬ ComputablePred (· ∈ ASet) ∧
    TuringReducible (chi ASet) (chi K) ∧ ¬ TuringReducible (chi K) (chi ASet) := by
  refine ⟨ASet_re, ASet_not_computable, RecursiveIn.iff_nat.2 (re_le_K ASet_re), fun h => ?_⟩
  have h1 : TuringReducible (chi Y1) (chi Y0) :=
    TuringReducible.trans (TuringReducible.trans (RecursiveIn.iff_nat.2 Y1_le_K) h)
      (RecursiveIn.iff_nat.2 A_le_Y0)
  have e : ∀ S : Set ℕ, OracleComputability.mathlibOracle (OracleComputability.charFun S) = chi S := by
    intro S; funext n
    unfold OracleComputability.mathlibOracle chi ch
    by_cases hn : n ∈ S
    · rw [OracleComputability.charFun_eq_true.2 hn]; simp [hn, OracleComputability.natOfBool]
    · rw [OracleComputability.charFun_eq_false.2 hn]; simp [hn, OracleComputability.natOfBool]
  refine Y1_not_le_Y0 (OracleComputability.turingReducible_of_mathlib ?_)
  unfold OracleComputability.MathlibTuringReducible
  rw [e, e]
  exact RecursiveIn.iff_nat.1 h1

end PoC
