import IntermediateMachine.A4.Term.Main
/-! # The halting set of the 650-bit term, over ALL bit strings, has intermediate degree. The theorem is at the end. -/
namespace A4.Term
open A3.Term
open A4.Rows (chg price acts mem_pair acts_prim chg_prim)
open PoC (lg lg_spec)
open IntermediateMachine (Intermediate)

/-! ### A correct text is the text of the tree read -/
theorem readF_inv (x : ℕ) : ∀ f n t r, n ≤ f → readF x f n = (t, r + 1) →
    n = t.len + r ∧ x % 2 ^ n = t.put 0 * 2 ^ r + x % 2 ^ r := by
  intro f
  induction f with
  | zero => intro n t r _ h; simp [readF] at h
  | succ f ih =>
    intro n t r hn h
    cases n with
    | zero => simp [readF] at h
    | succ n =>
      have split : x % 2 ^ (n + 1) = 2 ^ n * (x / 2 ^ n % 2) + x % 2 ^ n := by rw [pow_succ, Nat.mod_mul]; ring
      have tb : x.testBit n = decide (x / 2 ^ n % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
      rw [readF] at h
      by_cases hb : x.testBit n = true
      · rw [ite_eq_left hb] at h
        have h1 : x / 2 ^ n % 2 = 1 := by simpa [tb] using hb
        rcases e1 : readF x f n with ⟨a, ra⟩
        rw [e1] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, h2⟩ := h
        cases ra with
        | zero => exfalso; cases f <;> simp [readF] at h2
        | succ ra =>
          rw [Nat.add_sub_cancel] at h2
          rcases e2 : readF x f ra with ⟨b, rb⟩
          rw [e2] at h2
          rw [Nat.add_sub_cancel, e2]
          simp only at h2; subst h2
          obtain ⟨i1, i2⟩ := ih n a ra (by omega) e1
          obtain ⟨i3, i4⟩ := ih ra b r (by omega) e2
          refine ⟨by simp only [Tree.len]; omega, ?_⟩
          rw [split, h1, i2, i4]
          simp only [Tree.put, Nat.mul_zero, Nat.zero_add]
          rw [(put_eq b (a.put 1)).1, (put_eq a 1).1, i1, i3]
          simp only [pow_add]; ring
      · rw [ite_eq_right hb] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, h2⟩ := h
        obtain rfl : n = r := by omega
        have h1 : x / 2 ^ n % 2 = 0 := by
          have : ¬ x / 2 ^ n % 2 = 1 := by simpa [tb] using hb
          omega
        exact ⟨by simp only [Tree.len]; omega, by rw [split, h1]; simp [Tree.put]⟩
theorem ok_row {x : ℕ} (h : Ok x) : x = row (tree x) := by
  have e : readF x (lg x) (lg x) = (tree x, 0 + 1) := Prod.ext rfl h
  obtain ⟨h1, h2⟩ := readF_inv x _ _ _ _ le_rfl e
  have hx : 0 < x := by
    rcases Nat.eq_zero_or_pos x with rfl | h
    · simp [lg, readF] at e
    · exact h
  obtain ⟨h3, h4⟩ := lg_spec hx
  have h5 : x / 2 ^ lg x = 1 := by
    rw [pow_succ] at h4
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have h6 := Nat.div_add_mod x (2 ^ lg x)
  rw [h5, h2] at h6
  rw [row, (put_eq _ 1).1]
  rw [Nat.add_zero] at h1
  rw [← h1]; simp [Nat.mod_one] at h6; omega

theorem rowNumber_concat (l : List Bool) (b : Bool) : rowNumber (l ++ [b]) = 2 * rowNumber l + b.toNat := by
  unfold rowNumber; rw [List.foldl_append]; rfl
theorem one_le_rowNumber (l : List Bool) : 1 ≤ rowNumber l := by
  have := (rowNumber_bounds l).1
  have : 1 ≤ 2 ^ l.length := Nat.one_le_two_pow
  omega
theorem rowNumber_inj (l : List Bool) : ∀ l', rowNumber l = rowNumber l' → l = l' := by
  induction l using List.reverseRecOn with
  | nil =>
    intro l' h
    rcases List.eq_nil_or_concat l' with rfl | ⟨l', b, rfl⟩
    · rfl
    · rw [List.concat_eq_append, rowNumber_concat] at h
      have := one_le_rowNumber l'
      have e : rowNumber [] = 1 := rfl
      omega
  | append_singleton l b ih =>
    intro l' h
    rcases List.eq_nil_or_concat l' with rfl | ⟨l', b', rfl⟩
    · rw [rowNumber_concat] at h
      have := one_le_rowNumber l
      have e : rowNumber [] = 1 := rfl
      omega
    · rw [List.concat_eq_append] at h ⊢
      rw [rowNumber_concat, rowNumber_concat] at h
      have h1 : b.toNat ≤ 1 := by cases b <;> simp
      have h2 : b'.toNat ≤ 1 := by cases b' <;> simp
      rw [ih l' (by omega)]
      have : b.toNat = b'.toNat := by omega
      cases b <;> cases b' <;> simp_all
theorem rowNumber_text (t : Tree) : rowNumber (text t) = row t := by
  have : ∀ (t : Tree) a, (text t).foldl (fun x b => 2 * x + b.toNat) a = t.put a := by
    intro t
    induction t with
    | X => intro a; simp [text, Tree.put]
    | app t u ht hu => intro a; rw [text, List.foldl_cons, List.foldl_append, ht, hu]; rfl
  exact this t 1
theorem bitsOf_ok {x : ℕ} (h : Ok x) : bitsOf x = text (tree x) := by
  apply rowNumber_inj
  rw [rowNumber_text, ← ok_row h, rowNumber_bitsOf]
  rw [ok_row h, row, (put_eq _ 1).1]
  have := Nat.one_le_two_pow (n := (tree x).len)
  omega

/-! ### Computability -/
theorem scan_prim : Primrec₂ scan := by
  have k : Primrec fun p : (ℕ × ℕ × List Bool) × Bool => p.1.1 := Primrec.fst.comp Primrec.fst
  have a : Primrec fun p : (ℕ × ℕ × List Bool) × Bool => p.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have l : Primrec fun p : (ℕ × ℕ × List Bool) × Bool => p.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have c : Primrec fun p : (ℕ × ℕ × List Bool) × Bool => p.2 := Primrec.snd
  refine Primrec.ite (Primrec.eq.comp k (Primrec.const 0))
    ((Primrec.const 0).pair (a.pair (Primrec.list_concat.comp l c))) ?_
  exact (Primrec.cond c (Primrec.succ.comp k) (Primrec.nat_sub.comp k (Primrec.const 1))).pair
    ((Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) a) (Primrec.cond c (Primrec.const 1) (Primrec.const 0))).pair l)
def split (w : List Bool) : ℕ × ℕ × List Bool := w.foldl scan (1, 1, [])
theorem split_prim : Primrec split :=
  Primrec.list_foldl (h := fun _ p => scan p.1 p.2) Primrec.id (Primrec.const _)
    (scan_prim.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
theorem split_text (t : Tree) (q) : split (text t ++ q) = (0, row t, q) := by
  unfold split; rw [List.foldl_append, scan_text t 0 1, scan_rest]; rfl

theorem dead_prim : PrimrecPred fun p : (ℕ × List Bool) × ℕ => Dead p.1.1 p.1.2 p.2 := by
  have one : ∀ {α : Type} [Primcodable α] {x : α → ℕ} {q : α → List Bool} {t : α → ℕ}, Primrec x → Primrec q → Primrec t →
      PrimrecPred fun a => chg mach (x a) (t a) ∧ (q a).getD (t a) false = true := fun hx hq ht =>
    ((chg_prim ok).comp (hx.pair ht)).and (Primrec.eq.comp ((Primrec.list_getD false).comp hq ht) (Primrec.const true))
  have x : Primrec fun p : (ℕ × List Bool) × ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
  have q : Primrec fun p : (ℕ × List Bool) × ℕ => p.1.2 := Primrec.snd.comp Primrec.fst
  refine (one x q Primrec.snd).and (PoC.prim_forall_lt (P := fun (p : (ℕ × List Bool) × ℕ) t' =>
    ¬ (acts mach p.1.1 t' ∨ (chg mach p.1.1 t' ∧ p.1.2.getD t' false = true))) (f := fun p => p.2) ?_ Primrec.snd)
  exact (((acts_prim ok).comp ((x.comp Primrec.fst).pair Primrec.snd)).or
    (one (x.comp Primrec.fst) (q.comp Primrec.fst) Primrec.snd)).not

theorem A₄_nontrivial : (∃ a, a ∈ A₄) ∧ (∃ b, b ∉ A₄) := by
  have nc := A₄_intermediate.2.1
  constructor
  · by_contra h
    exact nc ((upward_computable (p := fun _ => False) fun _ _ _ h => h).of_eq fun x =>
      ⟨False.elim, fun hx => h ⟨x, hx⟩⟩)
  · by_contra h
    exact nc ((upward_computable (p := fun _ => True) fun _ _ _ h => h).of_eq fun x =>
      ⟨fun _ => by_contra fun hx => h ⟨x, hx⟩, fun _ => trivial⟩)

/-! ### The two reductions -/
open Classical in
theorem haltCodes_le_A₄ : (· ∈ HaltCodes mainTerm) ≤₀ (· ∈ A₄) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := A₄_nontrivial
  let g : List Bool → ℕ := fun w =>
    if (split w).1 = 0 then
      if ∃ t < (split w).2.2.length, Dead (split w).2.1 (split w).2.2 t then
        if Dead (split w).2.1 (split w).2.2 ((split w).2.2.length - 1) then a else b
      else Nat.pair (split w).2.1 (split w).2.2.length
    else a
  let f : ℕ → ℕ := fun x => Option.casesOn (motive := fun _ => ℕ) (Encodable.decode (α := List Bool) x) b g
  have hg : Primrec g := by
    have x : Primrec fun w => (split w).2.1 := Primrec.fst.comp (Primrec.snd.comp split_prim)
    have q : Primrec fun w => (split w).2.2 := Primrec.snd.comp (Primrec.snd.comp split_prim)
    have l := Primrec.list_length.comp q
    refine Primrec.ite (Primrec.eq.comp (Primrec.fst.comp split_prim) (Primrec.const 0)) (Primrec.ite ?_ (Primrec.ite ?_
      (Primrec.const a) (Primrec.const b)) (Primrec₂.natPair.comp x l)) (Primrec.const a)
    · exact PoC.prim_exists_lt (P := fun w t => Dead (split w).2.1 (split w).2.2 t) (f := fun w => (split w).2.2.length)
        (dead_prim.comp (((x.pair q).comp Primrec.fst).pair Primrec.snd)) l
    · exact dead_prim.comp ((x.pair q).pair (Primrec.nat_sub.comp l (Primrec.const 1)))
  have hf : Primrec f :=
    (Primrec.option_casesOn Primrec.decode (Primrec.const b) (hg.comp Primrec.snd).to₂).of_eq fun x => by
      simp only [f]
  refine ⟨f, hf.to_comp, fun x => ?_⟩
  show (∃ w : List Bool, Encodable.decode x = some w ∧ HasWHNF (.app mainTerm (listTerm w))) ↔ f x ∈ A₄
  rcases e : Encodable.decode (α := List Bool) x with _ | w
  · have : f x = b := by simp [f, e]
    rw [this]
    simp [hb]
  · have : f x = g w := by simp [f, e]
    rw [this]
    simp only [Option.some.injEq, exists_eq_left']
    rcases main_or w with ⟨τ, q, rfl⟩ | ⟨h, h'⟩
    · simp only [g, split_text, ite_true]
      by_cases hd : ∃ t < q.length, Dead (row τ) q t
      · rw [ite_eq_left hd]
        obtain ⟨t, ht, hd⟩ := hd
        by_cases hl : Dead (row τ) q (q.length - 1)
        · rw [ite_eq_left hl]
          exact ⟨fun _ => ha, fun _ => (outcome_dead hl).2 (by omega)⟩
        · rw [ite_eq_right hl]
          refine ⟨fun h => absurd ?_ hl, fun h => absurd h hb⟩
          have := (outcome_dead hd).1 h
          rwa [show q.length - 1 = t by omega]
      · rw [ite_eq_right hd]
        exact outcome_alive fun t h => hd ⟨t, lt_of_getD h.1.2, h⟩
    · have : g w = a := ite_eq_right h'
      rw [this]
      exact ⟨fun _ => ha, fun _ => (halts_app mainTerm_closed (listTerm_closed _)).2 h⟩

theorem A₄_le_haltCodes : (· ∈ A₄) ≤₀ (· ∈ HaltCodes mainTerm) := by
  classical
  set no : ℕ := Nat.succ (Nat.pair 2 0)
  have hno : no ∉ HaltCodes mainTerm := by
    rintro ⟨w, h, _⟩
    simp only [no, decode_junk] at h
    cases h
  let g : ℕ → ℕ := fun x =>
    if Ok x.unpair.1 then Encodable.encode (bitsOf x.unpair.1 ++ List.replicate x.unpair.2 false) else no
  have n : Primrec fun x : ℕ => x.unpair.1 := Primrec.fst.comp Primrec.unpair
  have m : Primrec fun x : ℕ => x.unpair.2 := Primrec.snd.comp Primrec.unpair
  have hg : Primrec g := Primrec.ite (ok_prim.comp n)
    (Primrec.encode.comp (Primrec.list_append.comp (bitsOf_prim.comp n) (falses_prim.comp m))) (Primrec.const no)
  refine ⟨g, hg.to_comp, fun x => ?_⟩
  obtain ⟨r, k, rfl⟩ : ∃ r k, x = Nat.pair r k := ⟨_, _, (Nat.pair_unpair x).symm⟩
  by_cases h : Ok r
  · have : g (Nat.pair r k) = Encodable.encode (text (tree r) ++ List.replicate k false) := by simp [g, h, bitsOf_ok]
    rw [this]
    refine Iff.trans ?_ (mem_encode _ _).symm
    have e := outcome_zeros (tree r) k
    rw [← ok_row h] at e
    exact e.symm
  · have : g (Nat.pair r k) = no := by simp [g, h]
    rw [this]
    refine ⟨fun hx => absurd ?_ h, fun hx => absurd hx hno⟩
    obtain ⟨t, ht, _⟩ := (mem_pair _ _).1 (show Nat.pair r k ∈ Rows.ASet mach from hx)
    exact ((mach_h _ _ _).1 ht).1

/-- MAIN THEOREM. The string `termString` has 650 characters and is the code of a closed term `t`. The set of the codes
of all finite bit strings `w` such that `t` applied to `w` has a weak head normal form is c.e., not computable, and its
Turing degree is strictly below the degree of the halting problem. -/
theorem term_halting_intermediate : termString.toList.length = 650 ∧ ∃ t, IsCode termString t ∧ FreeBelow 0 t ∧
    Intermediate (HaltCodes t) :=
  ⟨termString_length, mainTerm, parse_termString, mainTerm_closed,
    intermediate_of_equiv A₄_intermediate haltCodes_le_A₄ A₄_le_haltCodes⟩
end A4.Term
