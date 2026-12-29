import IntermediateMachine.M22x18.Exceptional
/-! PART B: under the universality hypothesis `Univ`, the set `A` is c.e., not computable, and does not compute
the halting problem (`DegreA`). Same scheme as `Degree/Incomplete`. -/
namespace M22x18
namespace PB
open PoC (lg len len_prim om ev ev_prim Y0 Y1 ch rcomp rcompt rpair rprim prefix_Y0)

attribute [local irreducible] top

/-- `A` IS COMPUTABLE FROM ONE HALF OF OMEGA. -/
theorem A_le_Y0 (U : Univ) : Nat.RecursiveIn {PoC.chi Y0} (PoC.chi ASet) := by
  obtain ⟨xw, hW⟩ := watch_exists U
  obtain ⟨N₁, hN₁⟩ := hW.mem
  obtain ⟨N₀, hN₀⟩ := not_exceptional hW.prim
  set N := N₀ + N₁ with hN
  -- the small rows: a finite table, summed up by a single number `T`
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
  -- `Stop`: the stage at which one can answer; `Ans`: the answer
  let Stop : ℕ × ℕ → ℕ → Prop := fun q t => q.1.unpair.2 ≤ t ∧
    ((q.1.unpair.1 < N ∧ T ≤ t) ∨
      (N ≤ q.1.unpair.1 ∧ ev (len q.1.unpair.1) (top xw (len q.1.unpair.1) t) = q.2))
  let Ans : ℕ × ℕ → ℕ → Prop := fun q t =>
    ∃ t' < t + 1, First q.1.unpair.1 t' ∧ Mprice t' q.1.unpair.1 < q.1.unpair.2
  have n : Primrec fun q : ℕ × ℕ => q.1.unpair.1 := Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
  have m : Primrec fun q : ℕ × ℕ => q.1.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
  have pStop : PrimrecPred fun p : (ℕ × ℕ) × ℕ => Stop p.1 p.2 := by
    have n' := n.comp (Primrec.fst (α := ℕ × ℕ) (β := ℕ))
    have m' := m.comp (Primrec.fst (α := ℕ × ℕ) (β := ℕ))
    have b1 : Primrec fun p : (ℕ × ℕ) × ℕ => top xw (len p.1.1.unpair.1) p.2 :=
      (top_prim hW.prim).comp ((len_prim.comp n').pair Primrec.snd)
    have b2 : Primrec fun p : (ℕ × ℕ) × ℕ => ev (len p.1.1.unpair.1) (top xw (len p.1.1.unpair.1) p.2) :=
      ev_prim.comp (len_prim.comp n') b1
    have b3 : PrimrecPred fun p : (ℕ × ℕ) × ℕ =>
        ev (len p.1.1.unpair.1) (top xw (len p.1.1.unpair.1) p.2) = p.1.2 :=
      Primrec.eq.comp b2 (Primrec.snd.comp Primrec.fst)
    exact (Primrec.nat_le.comp m' Primrec.snd).and
      (((Primrec.nat_lt.comp n' (Primrec.const N)).and
        (Primrec.nat_le.comp (Primrec.const T) Primrec.snd)).or
      ((Primrec.nat_le.comp (Primrec.const N) n').and b3))
  have pAns : PrimrecPred fun p : (ℕ × ℕ) × ℕ => Ans p.1 p.2 := by
    have n' := n.comp (Primrec.fst.comp (Primrec.fst (α := (ℕ × ℕ) × ℕ) (β := ℕ)))
    have m' := m.comp (Primrec.fst.comp (Primrec.fst (α := (ℕ × ℕ) × ℕ) (β := ℕ)))
    have a1 : PrimrecPred fun z : ((ℕ × ℕ) × ℕ) × ℕ => First z.1.1.1.unpair.1 z.2 :=
      first_prim.comp (n'.pair Primrec.snd)
    have a2 : PrimrecPred fun z : ((ℕ × ℕ) × ℕ) × ℕ => Mprice z.2 z.1.1.1.unpair.1 < z.1.1.1.unpair.2 :=
      Primrec.nat_lt.comp (M_prim.comp (Primrec.snd.pair n')) m'
    exact PoC.prim_exists_lt (P := fun (p : (ℕ × ℕ) × ℕ) t' =>
        First p.1.1.unpair.1 t' ∧ Mprice t' p.1.1.unpair.1 < p.1.1.unpair.2)
      (f := fun p => p.2 + 1) (a1.and a2) (Primrec.succ.comp Primrec.snd)
  classical
  let f : ℕ × ℕ →. ℕ := fun q =>
    (Nat.rfind fun t => Part.some (decide (Stop q t))).map fun t => if Ans q t then 1 else 0
  have hf : Partrec f := by
    have hd : Computable₂ fun (q : ℕ × ℕ) (t : ℕ) => decide (Stop q t) := pStop.decide.to_comp
    exact (Partrec.rfind hd.partrec₂).map
      (Primrec.ite pAns (Primrec.const 1) (Primrec.const 0)).to_comp.to₂
  have hf' : Nat.RecursiveIn {PoC.chi Y0} fun x : ℕ => f x.unpair :=
    (Partrec.nat_iff.1 (hf.comp Computable.unpair)).recursiveIn
  have hv : Nat.RecursiveIn {PoC.chi Y0} fun x : ℕ =>
      Part.some (ev (len x.unpair.1) (om (len x.unpair.1))) :=
    rcompt (fun l => ev l (om l)) prefix_Y0 (rprim (len_prim.comp (Primrec.fst.comp Primrec.unpair)))
  refine (rcomp hf' (rpair (rprim Primrec.id) hv)).of_eq fun x => ?_
  simp only [Nat.unpair_pair, id]
  set q : ℕ × ℕ := (x, ev (len x.unpair.1) (om (len x.unpair.1))) with hq
  -- the search ends
  have hex : ∃ t, Stop q t := by
    by_cases h : x.unpair.1 < N
    · exact ⟨max x.unpair.2 T, le_max_left _ _, Or.inl ⟨h, le_max_right _ _⟩⟩
    · obtain ⟨T', hT'⟩ := top_limit hW (len x.unpair.1)
      refine ⟨max x.unpair.2 T', le_max_left _ _, Or.inr ⟨not_lt.1 h, ?_⟩⟩
      show ev _ (top xw (len x.unpair.1) _) = ev _ _
      rw [hT' _ (le_max_right _ _)]
  -- the answer is right
  have hans : ∀ t, Stop q t → (Ans q t ↔ x ∈ ASet) := by
    rintro t ⟨hmt, hs⟩
    show (∃ t' < t + 1, First x.unpair.1 t' ∧ Mprice t' x.unpair.1 < x.unpair.2) ↔
      A (x.unpair.1, x.unpair.2)
    rw [A_iff]
    constructor
    · rintro ⟨t', _, h⟩; exact ⟨t', h⟩
    · rintro ⟨t', h1, h2⟩
      refine ⟨t', ?_, h1, h2⟩
      by_contra hlt
      rcases hs with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · have := hT _ h3 t' h1; omega
      · have h3' : N ≤ x.unpair.1 := h3
        have hmt' : x.unpair.2 ≤ t := hmt
        refine hN₀ x.unpair.1 (by omega) t' h1 ?_
        rw [top_eq (xw := xw) (t₀ := t) (hN₁ x.unpair.1 (by omega)) (by omega) (by omega)]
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

theorem degre (U : Univ) :
    REPred (· ∈ ASet) ∧ ¬ ComputablePred (· ∈ ASet) ∧
    TuringReducible (PoC.chi ASet) (PoC.chi PoC.K) ∧ ¬ TuringReducible (PoC.chi PoC.K) (PoC.chi ASet) := by
  refine ⟨ASet_re, ASet_not_computable U, RecursiveIn.iff_nat.2 (PoC.re_le_K ASet_re), fun h => ?_⟩
  have h1 : TuringReducible (PoC.chi Y1) (PoC.chi Y0) :=
    TuringReducible.trans (TuringReducible.trans (RecursiveIn.iff_nat.2 PoC.Y1_le_K) h)
      (RecursiveIn.iff_nat.2 (A_le_Y0 U))
  have e : ∀ S : Set ℕ, OracleComputability.mathlibOracle (OracleComputability.charFun S) = PoC.chi S := by
    intro S; funext n
    unfold OracleComputability.mathlibOracle PoC.chi PoC.ch
    by_cases hn : n ∈ S
    · rw [OracleComputability.charFun_eq_true.2 hn]; simp [hn, OracleComputability.natOfBool]
    · rw [OracleComputability.charFun_eq_false.2 hn]; simp [hn, OracleComputability.natOfBool]
  refine PoC.Y1_not_le_Y0 (OracleComputability.turingReducible_of_mathlib ?_)
  unfold OracleComputability.MathlibTuringReducible
  rw [e, e]
  exact RecursiveIn.iff_nat.1 h1

end PB

/-- PART B: universality gives lemma 3. -/
theorem degreA_of_univ : Univ → DegreA := fun U => PB.degre U

end M22x18
