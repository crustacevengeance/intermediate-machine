import IntermediateMachine.H0.Term.Main
import IntermediateMachine.H0.NotComputable
import IntermediateMachine.A3.Term.Halting
/-! # The halting set of the 1113-bit term, over all bit strings, has intermediate degree

The main theorem `H0.Term.term_halting_intermediate` is at the end of this file. It uses the definitions of
`A3/Term/Definitions.lean` (lambda terms, `IsCode`, `HasWHNF`, `listTerm`), of `A3/Term/Halting.lean` (`HaltCodes`), and of
`IntermediateMachine/Statement.lean` (`Intermediate`). The set `H0.D` of `H0/Machine.lean` appears only in the proof and in
`mainTerm_computes`. -/
namespace H0.Term
open A3.Term
open IntermediateMachine (Intermediate)

/-! ### The strings with no marker: the term always halts -/
theorem loop_noMarker : ∀ w : List Bool, NoMarker w → ∀ (P : Cl) (e : List Cl),
    A3.Term.Halts (loopC, [loopC, P, .mk (listTerm w) e])
  | [], _, P, e => by
    apply final_of_fut
    adv; exact A3.Term.fut_now ⟨_, _, rfl⟩
  | false :: q, h, _, _ => absurd h (not_noMarker_false q)
  | [true], _, P, e => by
    apply final_of_fut
    adv; exact A3.Term.fut_now ⟨_, _, rfl⟩
  | true :: b :: l, h, P, e => by
    apply final_of_fut
    have ih := loop_noMarker l ((noMarker_cons_cons _ _ _).1 h).2
    adv until cLoop
    rw [arg_listTerm]
    exact ih _ _
theorem mainTerm_noMarker (w : List Bool) (h : NoMarker w) : HasWHNF (.app mainTerm (listTerm w)) := by
  rw [halts_app mainTerm_closed (listTerm_closed _)]
  have start : A3.Term.Fut (.mk mainTerm [], [.mk (listTerm w) []]) (· = (loopC, [loopC, .mk p0 [loopC], .mk (listTerm w) []])) := by
    adv until cLoop
    exact A3.Term.fut_now rfl
  exact Fut.halts start (loop_noMarker w h _ _)

/-! ### Many-one equivalence with the set `D` -/
theorem mem_Dnum (p : List Bool) (n : ℕ) : Nat.pair (rowNumber p) n ∈ H0.Dnum ↔ (p, n) ∈ H0.D := by
  show (bitsOf (Nat.pair (rowNumber p) n).unpair.1, (Nat.pair (rowNumber p) n).unpair.2) ∈ H0.D ↔ _
  rw [Nat.unpair_pair, H0.bitsOf_rowNumber]

theorem Dnum_nontrivial : (∃ a, a ∈ H0.Dnum) ∧ (∃ b, b ∉ H0.Dnum) := by
  have nc := H0.Dnum_not_computable
  constructor
  · by_contra h
    exact nc ((upward_computable (p := fun _ => False) fun _ _ _ h => h).of_eq fun x =>
      ⟨False.elim, fun hx => h ⟨x, hx⟩⟩)
  · by_contra h
    exact nc ((upward_computable (p := fun _ => True) fun _ _ _ h => h).of_eq fun x =>
      ⟨fun _ => by_contra fun hx => h ⟨x, hx⟩, fun _ => trivial⟩)

theorem haltCodes_le_Dnum : (· ∈ HaltCodes mainTerm) ≤₀ (· ∈ H0.Dnum) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := Dnum_nontrivial
  let g : List Bool → ℕ := fun w =>
    if (split w).1 = 2 then Nat.pair (rowNumber (split w).2.1) (split w).2.2 else a
  let f : ℕ → ℕ := fun x => Option.casesOn (motive := fun _ => ℕ) (Encodable.decode (α := List Bool) x) b g
  have hg : Primrec g := by
    refine Primrec.ite (Primrec.eq.comp (Primrec.fst.comp split_prim) (Primrec.const 2)) ?_ (Primrec.const a)
    exact Primrec₂.natPair.comp (rowNumber_prim.comp (Primrec.fst.comp (Primrec.snd.comp split_prim)))
      (Primrec.snd.comp (Primrec.snd.comp split_prim))
  have hf : Primrec f :=
    (Primrec.option_casesOn Primrec.decode (Primrec.const b) (hg.comp Primrec.snd).to₂).of_eq fun x => by
      simp only [f]
  refine ⟨f, hf.to_comp, fun x => ?_⟩
  show (∃ w : List Bool, Encodable.decode x = some w ∧ HasWHNF (.app mainTerm (listTerm w))) ↔ f x ∈ H0.Dnum
  rcases e : Encodable.decode (α := List Bool) x with _ | w
  · have : f x = b := by simp [f, e]
    rw [this]
    simp [hb]
  · have : f x = g w := by simp [f, e]
    rw [this]
    simp only [Option.some.injEq, exists_eq_left']
    rcases input_or_noMarker w with ⟨n, q, rfl⟩ | h
    · simp only [g, split_input, ite_true]
      exact (mainTerm_computes n q).trans (mem_Dnum _ _).symm
    · have : g w = a := ite_eq_right (scan_noMarker w h [] 0)
      rw [this]
      exact ⟨fun _ => ha, fun _ => mainTerm_noMarker w h⟩

theorem Dnum_le_haltCodes : (· ∈ H0.Dnum) ≤₀ (· ∈ HaltCodes mainTerm) := by
  have n : Primrec fun x : ℕ => x.unpair.1 := Primrec.fst.comp Primrec.unpair
  have m : Primrec fun x : ℕ => x.unpair.2 := Primrec.snd.comp Primrec.unpair
  refine ⟨fun x => Encodable.encode (input (bitsOf x.unpair.1) (List.replicate x.unpair.2 false)),
    (Primrec.encode.comp (input_prim.comp (bitsOf_prim.comp n) (falses_prim.comp m))).to_comp, fun x => ?_⟩
  refine Iff.trans ?_ (mem_encode _ _).symm
  rw [mainTerm_computes, List.length_replicate]
  exact Iff.rfl

theorem mainTerm_halting_intermediate : Intermediate (HaltCodes mainTerm) :=
  intermediate_of_equiv H0.Dnum_intermediate haltCodes_le_Dnum Dnum_le_haltCodes

/-- MAIN THEOREM. The string `termString` has 1113 characters and is the code of a closed term `t`. The set of the codes
of all finite bit strings `w` such that `t` applied to `w` has a weak head normal form is c.e., not computable, and its
Turing degree is strictly below the degree of the halting problem. -/
theorem term_halting_intermediate : termString.toList.length = 1113 ∧ ∃ t, IsCode termString t ∧ FreeBelow 0 t ∧
    Intermediate (HaltCodes t) :=
  ⟨termString_length, mainTerm, parse_termString, mainTerm_closed, mainTerm_halting_intermediate⟩

/-- The same term, on the well-formed inputs: it computes the set `D`. -/
theorem term_computes_D : termString.toList.length = 1113 ∧ ∃ t, IsCode termString t ∧ FreeBelow 0 t ∧
    ∀ n q : List Bool, HasWHNF (.app t (listTerm (input n q))) ↔ (n, q.length) ∈ H0.D :=
  ⟨termString_length, mainTerm, parse_termString, mainTerm_closed, mainTerm_computes⟩
end H0.Term
