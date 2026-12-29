import IntermediateMachine.A3.Term.Words
import IntermediateMachine.A3.Main
/-! # The halting set of the term, over all bit strings, has intermediate degree

`HaltCodes t` is the set of the codes (`Encodable.decode`, from Mathlib) of the bit strings `w` such that `t` applied to
`w` has a weak head normal form. For the 1010-bit term it is many-one equivalent to `A₃`. The main theorem
`term_halting_intermediate` is at the end of this file. -/
namespace A3.Term
open A3 (A₃ mach A₃_intermediate)
open IntermediateMachine (Intermediate)

/-- The codes of ALL bit strings `w` such that `t` applied to `w` has a weak head normal form. -/
def HaltCodes (t : Lam) : Set ℕ :=
  {x | ∃ w : List Bool, Encodable.decode x = some w ∧ HasWHNF (.app t (listTerm w))}

theorem mem_encode (t : Lam) (w : List Bool) : Encodable.encode w ∈ HaltCodes t ↔ HasWHNF (.app t (listTerm w)) := by
  simp [HaltCodes]

/-! ### Upward closed sets, and the rows of `A₃` -/
theorem upward_computable {p : ℕ → Prop} (h : ∀ a b, a ≤ b → p a → p b) : ComputablePred p := by
  classical
  by_cases e : ∃ m, p m
  · have key : PrimrecPred fun m => Nat.find e ≤ m := Primrec.nat_le.comp (Primrec.const _) Primrec.id
    exact key.computablePred.of_eq fun m => ⟨fun hm => h _ _ hm (Nat.find_spec e), fun hm => Nat.find_le hm⟩
  · have key : PrimrecPred fun _ : ℕ => False := ⟨inferInstance, (Primrec.const false).of_eq fun _ => by simp⟩
    exact key.computablePred.of_eq fun m => ⟨False.elim, fun hm => e ⟨m, hm⟩⟩

/-- Every row of `A₃` is decidable. -/
theorem row_computable (n : ℕ) : ComputablePred fun m => Nat.pair n m ∈ A₃ := by
  refine upward_computable fun a b hab h => ?_
  unfold A₃ at h ⊢
  rw [Rows.mem_pair] at h ⊢
  obtain ⟨t, h1, h2⟩ := h
  exact ⟨t, h1, h2.trans hab⟩

/-! ### Parsing a bit string, by an automaton -/
/-- State: mode (0: expects a marker, 1: expects a bit of `n`, 2: in `q`), the bits of `n`, the length of `q`. -/
def scan (s : ℕ × List Bool × ℕ) (c : Bool) : ℕ × List Bool × ℕ :=
  if s.1 = 0 then (cond c 1 2, s.2.1, s.2.2)
  else if s.1 = 1 then (0, c :: s.2.1, s.2.2)
  else (2, s.2.1, s.2.2 + 1)
def split (w : List Bool) : ℕ × List Bool × ℕ := w.foldl scan (0, [], 0)

theorem scan_q (q : List Bool) : ∀ (acc : List Bool) (m : ℕ), q.foldl scan (2, acc, m) = (2, acc, m + q.length) := by
  induction q with
  | nil => simp
  | cons c q ih =>
    intro acc m
    rw [List.foldl_cons, show scan (2, acc, m) c = (2, acc, m + 1) from rfl, ih, List.length_cons,
      Nat.add_right_comm, Nat.add_assoc]

theorem scan_input (n q : List Bool) : ∀ (acc : List Bool) (m : ℕ),
    (input n q).foldl scan (0, acc, m) = (2, n ++ acc, m + q.length) := by
  induction n using List.reverseRecOn with
  | nil => intro acc m; exact scan_q q acc m
  | append_singleton n b ih =>
    intro acc m
    rw [input_snoc, List.foldl_cons, List.foldl_cons,
      show scan (scan (0, acc, m) true) b = (0, b :: acc, m) from rfl, ih, List.append_assoc]
    rfl

theorem split_input (n q : List Bool) : split (input n q) = (2, n, q.length) := by
  unfold split; rw [scan_input]; simp

theorem scan_noMarker : ∀ (w : List Bool), NoMarker w → ∀ (acc : List Bool) (m : ℕ), (w.foldl scan (0, acc, m)).1 ≠ 2
  | [], _, _, _ => by simp
  | false :: q, h, _, _ => absurd h (not_noMarker_false q)
  | [true], _, _, _ => by simp [scan]
  | true :: b :: l, h, acc, m => by
    rw [List.foldl_cons, List.foldl_cons, show scan (scan (0, acc, m) true) b = (0, b :: acc, m) from rfl]
    exact scan_noMarker l ((noMarker_cons_cons _ _ _).1 h).2 _ _

/-! ### The inverse of `rowNumber` -/
def halve (s : ℕ × List Bool) : ℕ × List Bool := if s.1 ≤ 1 then s else (s.1 / 2, decide (s.1 % 2 = 1) :: s.2)
def bitsOf (r : ℕ) : List Bool := (halve^[r] (r, [])).2

theorem halve_iter : ∀ (k x : ℕ) (acc : List Bool), 1 ≤ x → x ≤ k + 1 →
    (halve^[k] (x, acc)).2.foldl (fun y b => 2 * y + b.toNat) 1 = acc.foldl (fun y b => 2 * y + b.toNat) x := by
  intro k
  induction k with
  | zero =>
    intro x acc h1 h2
    obtain rfl : x = 1 := by omega
    rfl
  | succ k ih =>
    intro x acc h1 h2
    rw [Function.iterate_succ_apply]
    by_cases h : x ≤ 1
    · rw [show halve (x, acc) = (x, acc) from ite_eq_left h]
      exact ih x acc h1 (by omega)
    · rw [show halve (x, acc) = (x / 2, decide (x % 2 = 1) :: acc) from ite_eq_right h,
        ih _ _ (by omega) (by omega), List.foldl_cons]
      congr 1
      rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp [e] <;> omega

theorem rowNumber_bitsOf {r : ℕ} (h : 1 ≤ r) : rowNumber (bitsOf r) = r :=
  halve_iter r r [] h (Nat.le_succ _)

/-! ### Computability of the two reductions -/
theorem rowNumber_prim : Primrec rowNumber := by
  have step : Primrec₂ fun (_ : List Bool) (p : ℕ × Bool) => 2 * p.1 + cond p.2 1 0 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
      (Primrec.cond (Primrec.snd.comp Primrec.snd) (Primrec.const 1) (Primrec.const 0))
  refine (Primrec.list_foldl Primrec.id (Primrec.const 1) step).of_eq fun n => ?_
  unfold rowNumber
  congr 1

theorem scan_prim : Primrec₂ scan := by
  have m : Primrec fun p : (ℕ × List Bool × ℕ) × Bool => p.1.1 := Primrec.fst.comp Primrec.fst
  have acc : Primrec fun p : (ℕ × List Bool × ℕ) × Bool => p.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have len : Primrec fun p : (ℕ × List Bool × ℕ) × Bool => p.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have c : Primrec fun p : (ℕ × List Bool × ℕ) × Bool => p.2 := Primrec.snd
  refine Primrec.ite (Primrec.eq.comp m (Primrec.const 0))
    ((Primrec.cond c (Primrec.const 1) (Primrec.const 2)).pair (acc.pair len)) ?_
  exact Primrec.ite (Primrec.eq.comp m (Primrec.const 1))
    ((Primrec.const 0).pair ((Primrec.list_cons.comp c acc).pair len))
    ((Primrec.const 2).pair (acc.pair (Primrec.succ.comp len)))

theorem split_prim : Primrec split :=
  Primrec.list_foldl (h := fun _ p => scan p.1 p.2) Primrec.id (Primrec.const _)
    (scan_prim.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

theorem halve_prim : Primrec halve := by
  have x : Primrec fun s : ℕ × List Bool => s.1 := Primrec.fst
  have odd : PrimrecPred fun s : ℕ × List Bool => s.1 % 2 = 1 :=
    Primrec.eq.comp (Primrec.nat_mod.comp x (Primrec.const 2)) (Primrec.const 1)
  exact Primrec.ite (Primrec.nat_le.comp x (Primrec.const 1)) Primrec.id
    ((Primrec.nat_div.comp x (Primrec.const 2)).pair (Primrec.list_cons.comp odd.decide Primrec.snd))

theorem bitsOf_prim : Primrec bitsOf :=
  Primrec.snd.comp (Primrec.nat_iterate Primrec.id (Primrec.id.pair (Primrec.const []))
    (halve_prim.comp Primrec.snd).to₂)

theorem input_prim : Primrec₂ input := by
  have two : Primrec₂ fun (_ : List Bool × List Bool) (b : Bool) => [true, b] :=
    Primrec.list_cons.comp (Primrec.const true) (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
  exact Primrec.list_append.comp
    (Primrec.list_flatMap (Primrec.list_reverse.comp Primrec.fst) two)
    (Primrec.list_cons.comp (Primrec.const false) Primrec.snd)

theorem falses_prim : Primrec fun m => List.replicate m false :=
  (Primrec.list_map Primrec.list_range (Primrec.const false).to₂).of_eq fun m => by
    simp [List.map_const']

/-! ### `HaltCodes mainTerm` is many-one equivalent to `A₃` -/
theorem A₃_nontrivial : (∃ a, a ∈ A₃) ∧ (∃ b, b ∉ A₃) := by
  have nc := A₃_intermediate.2.1
  constructor
  · by_contra h
    exact nc ((upward_computable (p := fun _ => False) fun _ _ _ h => h).of_eq fun x =>
      ⟨False.elim, fun hx => h ⟨x, hx⟩⟩)
  · by_contra h
    exact nc ((upward_computable (p := fun _ => True) fun _ _ _ h => h).of_eq fun x =>
      ⟨fun _ => by_contra fun hx => h ⟨x, hx⟩, fun _ => trivial⟩)

theorem haltCodes_le_A₃ : (· ∈ HaltCodes mainTerm) ≤₀ (· ∈ A₃) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := A₃_nontrivial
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
  show (∃ w : List Bool, Encodable.decode x = some w ∧ HasWHNF (.app mainTerm (listTerm w))) ↔ f x ∈ A₃
  rcases e : Encodable.decode (α := List Bool) x with _ | w
  · have : f x = b := by simp [f, e]
    rw [this]
    simp [hb]
  · have : f x = g w := by simp [f, e]
    rw [this]
    simp only [Option.some.injEq, exists_eq_left']
    rcases input_or_noMarker w with ⟨n, q, rfl⟩ | h
    · simp only [g, split_input, ite_true]
      exact mainTerm_computes n q
    · have : g w = a := ite_eq_right (scan_noMarker w h [] 0)
      rw [this]
      exact ⟨fun _ => ha, fun _ => mainTerm_noMarker w h⟩

/-- A number that is not the code of any bit string. -/
theorem decode_junk : Encodable.decode (α := List Bool) (Nat.succ (Nat.pair 2 0)) = none := by
  simp [Encodable.decode_list_succ, Encodable.decode_ge_two]
  rfl

theorem A₃_le_haltCodes : (· ∈ A₃) ≤₀ (· ∈ HaltCodes mainTerm) := by
  classical
  set yes : ℕ := Encodable.encode ([] : List Bool)
  set no : ℕ := Nat.succ (Nat.pair 2 0)
  have hyes : yes ∈ HaltCodes mainTerm :=
    (mem_encode _ _).2 (mainTerm_noMarker [] fun i => by simp)
  have hno : no ∉ HaltCodes mainTerm := by
    rintro ⟨w, h, _⟩
    simp only [no, decode_junk] at h
    cases h
  obtain ⟨d, hd', hd⟩ := ComputablePred.computable_iff.1 (row_computable 0)
  let g : ℕ → ℕ := fun x =>
    cond (decide (x.unpair.1 = 0)) (cond (d x.unpair.2) yes no)
      (Encodable.encode (input (bitsOf x.unpair.1) (List.replicate x.unpair.2 false)))
  have n : Primrec fun x : ℕ => x.unpair.1 := Primrec.fst.comp Primrec.unpair
  have m : Primrec fun x : ℕ => x.unpair.2 := Primrec.snd.comp Primrec.unpair
  have hg : Computable g := by
    refine Computable.cond ?_ (Computable.cond (hd'.comp m.to_comp) (Computable.const yes) (Computable.const no)) ?_
    · exact (PrimrecPred.decide (Primrec.eq.comp n (Primrec.const 0))).to_comp
    · exact (Primrec.encode.comp (input_prim.comp (bitsOf_prim.comp n) (falses_prim.comp m))).to_comp
  refine ⟨g, hg, fun x => ?_⟩
  obtain ⟨r, k, rfl⟩ : ∃ r k, x = Nat.pair r k := ⟨_, _, (Nat.pair_unpair x).symm⟩
  by_cases h : r = 0
  · subst h
    have row : Nat.pair 0 k ∈ A₃ ↔ d k = true := iff_of_eq (congrFun hd k)
    have : g (Nat.pair 0 k) = cond (d k) yes no := by simp [g]
    rw [this]
    refine row.trans ?_
    cases d k
    · exact ⟨fun h => (by cases h), fun h => absurd h hno⟩
    · exact ⟨fun _ => hyes, fun _ => rfl⟩
  · have : g (Nat.pair r k) = Encodable.encode (input (bitsOf r) (List.replicate k false)) := by simp [g, h]
    rw [this]
    refine Iff.trans ?_ (mem_encode _ _).symm
    rw [mainTerm_computes, rowNumber_bitsOf (by omega), List.length_replicate]

/-! ### Degrees -/
open Classical in
theorem turing_of_manyOne {S T : Set ℕ} (h : (· ∈ S) ≤₀ (· ∈ T)) :
    TuringReducible (IntermediateMachine.chi S) (IntermediateMachine.chi T) := by
  obtain ⟨f, hf, e⟩ := h
  refine RecursiveIn.iff_nat.2 ?_
  have hf' : Nat.RecursiveIn {IntermediateMachine.chi T} fun x => Part.some (f x) :=
    (Partrec.nat_iff.1 hf.partrec).recursiveIn
  refine (Nat.RecursiveIn.comp (Nat.RecursiveIn.oracle (IntermediateMachine.chi T) rfl) hf').of_eq fun x => ?_
  have : (x ∈ S) = (f x ∈ T) := propext (e x)
  show Part.bind (Part.some (f x)) (IntermediateMachine.chi T) = _
  refine (Part.bind_some (f x) (IntermediateMachine.chi T)).trans ?_
  simp [IntermediateMachine.chi, this]

/-- A set that is many-one equivalent to a set of intermediate degree has intermediate degree. -/
theorem intermediate_of_equiv {S T : Set ℕ} (hT : Intermediate T) (h1 : (· ∈ S) ≤₀ (· ∈ T))
    (h2 : (· ∈ T) ≤₀ (· ∈ S)) : Intermediate S := by
  obtain ⟨re, nc, below, notK⟩ := hT
  refine ⟨?_, fun c => nc (ComputablePred.computable_of_manyOneReducible h2 c),
    TuringReducible.trans (turing_of_manyOne h1) below,
    fun c => notK (TuringReducible.trans c (turing_of_manyOne h1))⟩
  obtain ⟨f, hf, e⟩ := h1
  exact (Partrec.comp re hf).of_eq fun x => by
    have : (x ∈ S) = (f x ∈ T) := propext (e x)
    dsimp only at this ⊢
    rw [this]

/-- The 1010-bit term: the codes of all the bit strings on which it has a weak head normal form form a set of
intermediate Turing degree. -/
theorem mainTerm_halting_intermediate : Intermediate (HaltCodes mainTerm) :=
  intermediate_of_equiv A₃_intermediate haltCodes_le_A₃ A₃_le_haltCodes

/-- Removing row 0, which no input reaches, does not change the Turing degree. -/
theorem reached_rows_degree :
    TuringReducible (IntermediateMachine.chi {x | x ∈ A₃ ∧ x.unpair.1 ≠ 0}) (IntermediateMachine.chi A₃) ∧
    TuringReducible (IntermediateMachine.chi A₃) (IntermediateMachine.chi {x | x ∈ A₃ ∧ x.unpair.1 ≠ 0}) := by
  classical
  set B : Set ℕ := {x | x ∈ A₃ ∧ x.unpair.1 ≠ 0}
  have n : Primrec fun x : ℕ => x.unpair.1 := Primrec.fst.comp Primrec.unpair
  have isZero : Computable fun x : ℕ => decide (x.unpair.1 = 0) :=
    (PrimrecPred.decide (Primrec.eq.comp n (Primrec.const 0))).to_comp
  obtain ⟨b, hb⟩ := A₃_nontrivial.2
  constructor
  · refine turing_of_manyOne ⟨fun x => cond (decide (x.unpair.1 = 0)) b x,
      Computable.cond isZero (Computable.const b) Computable.id, fun x => ?_⟩
    by_cases h : x.unpair.1 = 0 <;> simp [B, h, hb]
  · -- A member of `B`, since `A₃` is not computable and row 0 is.
    have row := row_computable 0
    have member : ∃ a, a ∈ B := by
      by_contra none
      refine A₃_intermediate.2.1 ?_
      obtain ⟨d, hd', hd⟩ := ComputablePred.computable_iff.1 row
      refine ComputablePred.computable_iff.2 ⟨fun x => cond (decide (x.unpair.1 = 0)) (d x.unpair.2) false,
        Computable.cond isZero (hd'.comp (Primrec.snd.comp Primrec.unpair).to_comp) (Computable.const false), ?_⟩
      funext x
      apply propext
      by_cases h : x.unpair.1 = 0
      · have e : Nat.pair 0 x.unpair.2 = x := by rw [← h, Nat.pair_unpair]
        have := iff_of_eq (congrFun hd x.unpair.2)
        rw [e] at this
        simpa [h] using this
      · simp only [h, decide_false, Bool.cond_false, Bool.false_eq_true, iff_false]
        exact fun hx => none ⟨x, hx, h⟩
    obtain ⟨a, ha⟩ := member
    obtain ⟨d, hd', hd⟩ := ComputablePred.computable_iff.1 row
    have nb : b ∉ B := fun h => hb h.1
    refine turing_of_manyOne ⟨fun x => cond (decide (x.unpair.1 = 0)) (cond (d x.unpair.2) a b) x,
      Computable.cond isZero (Computable.cond (hd'.comp (Primrec.snd.comp Primrec.unpair).to_comp)
        (Computable.const a) (Computable.const b)) Computable.id, fun x => ?_⟩
    by_cases h : x.unpair.1 = 0
    · have e : Nat.pair 0 x.unpair.2 = x := by rw [← h, Nat.pair_unpair]
      have row0 := iff_of_eq (congrFun hd x.unpair.2)
      rw [e] at row0
      simp only [h, decide_true, Bool.cond_true]
      rw [row0]
      cases d x.unpair.2
      · exact ⟨fun h => (by cases h), fun h => absurd h nb⟩
      · exact ⟨fun _ => ha, fun _ => rfl⟩
    · simp [B, h]

/-- MAIN THEOREM. The string `termString` has 1010 characters and is the code of a closed term `t`. The set of the codes
of all finite bit strings `w` such that `t` applied to `w` has a weak head normal form is c.e., not computable, and its
Turing degree is strictly below the degree of the halting problem. -/
theorem term_halting_intermediate : termString.toList.length = 1010 ∧ ∃ t, IsCode termString t ∧ FreeBelow 0 t ∧
    Intermediate (HaltCodes t) :=
  ⟨termString_length, mainTerm, parse_termString, mainTerm_closed, mainTerm_halting_intermediate⟩
end A3.Term
