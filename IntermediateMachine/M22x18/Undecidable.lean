import IntermediateMachine.M22x18.Stability
/-! `A` is not computable (fixed point + universality). -/
namespace M22x18
namespace PB
open Nat.Partrec Nat.Partrec.Code

theorem re_exists_bool {α : Type*} [Primcodable α] {f : α → ℕ → Bool} (hf : Computable₂ f) :
    REPred fun a => ∃ t, f a t = true := by
  refine (Partrec.rfind hf.partrec₂).dom_re.of_eq fun a => ?_
  rw [Nat.rfind_dom']
  simp

theorem mem_ASet (a b : ℕ) : Nat.pair a b ∈ ASet ↔ A (a, b) := by
  show A (Nat.unpair _) ↔ _
  rw [Nat.unpair_pair]

theorem finalRun_mono {n s t t' : ℕ} (h : t ≤ t') (hs : (finalRun n s t).isSome) : (finalRun n s t').isSome := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hs
  have : finalRun n s t' = some r := haltsBy_mono _ _ h hr
  rw [this]; rfl

theorem ASet_not_computable (U : Univ) : ¬ ComputablePred (· ∈ ASet) := by
  intro hA
  obtain ⟨fA, hfA, hfe⟩ := ComputablePred.computable_iff.1 hA
  have hfA' : ∀ x, x ∈ ASet ↔ fA x = true := fun x => by
    have := congrFun hfe x
    exact iff_of_eq this
  let R : List.Vector ℕ 2 × ℕ × ℕ → Prop := fun q => PoC.halts q.1.head q.2.1 q.2.2
  have hR : PrimrecPred R :=
    PoC.halts_prim.comp (((Primrec.vector_head.comp Primrec.fst).pair (Primrec.fst.comp Primrec.snd)).pair
      (Primrec.snd.comp Primrec.snd))
  obtain ⟨w, C, hw, hhead, hlen, -, hfin⟩ := U 2 R hR
  let y : ℕ → List.Vector ℕ 2 := fun e => ⟨[e, 3], rfl⟩
  have hy : Primrec y := Primrec.vector_toList_iff.1 (Primrec.list_cons.comp Primrec.id (Primrec.const [3]))
  let g : ℕ → ℕ := fun e => num (w false (y e))
  have hg : Primrec g := num_prim.comp ((hw false).comp hy)
  have g4 : ∀ e, 4 ≤ g e := by
    intro e
    obtain ⟨_, h2, _⟩ := num_spec (hhead false (y e))
    have h3 : 3 ≤ (w false (y e)).length := by
      have := (hlen false (y e)).1
      have e1 : (y e).toList.sum = e + 3 := by simp [y, List.Vector.toList]
      omega
    have : 2 ^ 2 ≤ 2 ^ ((w false (y e)).length - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    show 4 ≤ num (w false (y e))
    omega
  have gt : ∀ e, text (g e) = w false (y e) := fun e => (num_spec (hhead false (y e))).1
  -- the predicate of the fixed point
  let f' : ℕ × ℕ → ℕ → Bool := fun p t => (decide (2 ≤ t) && decide (S t (g p.1) = p.2)) &&
    !fA (Nat.pair (g p.1) (Mprice t (g p.1) + 1))
  have gz : Primrec fun z : (ℕ × ℕ) × ℕ => g z.1.1 := hg.comp (Primrec.fst.comp Primrec.fst)
  have c1 : Primrec fun z : (ℕ × ℕ) × ℕ => decide (2 ≤ z.2) && decide (S z.2 (g z.1.1) = z.1.2) :=
    Primrec.and.comp (Primrec.nat_le.decide.comp (Primrec.const 2) Primrec.snd)
      (Primrec.eq.decide.comp (S_prim.comp (Primrec.snd.pair gz)) (Primrec.snd.comp Primrec.fst))
  have c2 : Computable fun z : (ℕ × ℕ) × ℕ => !fA (Nat.pair (g z.1.1) (Mprice z.2 (g z.1.1) + 1)) :=
    Primrec.not.to_comp.comp (hfA.comp (Primrec₂.natPair.comp gz
      (Primrec.succ.comp (M_prim.comp (Primrec.snd.pair gz)))).to_comp)
  have c : Computable₂ f' := (Primrec.and.to_comp).comp c1.to_comp c2
  obtain ⟨e, he⟩ := PoC.fixed (R := fun p : ℕ × ℕ => ∃ t, f' p t = true) (re_exists_bool c)
  set n := g e with hn
  have hn4 : 4 ≤ n := g4 e
  have Q : ∀ s, (∃ t, f' (e, s) t = true) ↔ ∃ t, 2 ≤ t ∧ S t n = s ∧ ¬ A (n, Mprice t n + 1) := by
    intro s
    refine exists_congr fun t => ?_
    simp only [f', Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', ← mem_ASet, hfA']
    rw [and_assoc, Bool.not_eq_true]
  have key : ∀ s, 1 ≤ s → ((∃ t, (finalRun n s t).isSome) ↔
      ∃ t, 2 ≤ t ∧ S t n = s ∧ ¬ A (n, Mprice t n + 1)) := by
    intro s hs
    rw [← Q s, ← he s]
    have := hfin (y e) s hs
    unfold finalRun
    rw [gt e]
    exact this
  obtain ⟨t0, ht0, hlim⟩ := limit n
  by_cases hact : ∃ t, acts n t
  · obtain ⟨t, ht⟩ := hact
    obtain ⟨t1, hF⟩ := first_of_acts ht
    obtain ⟨_, h2⟩ := acts_ge hF.1
    have hi : inp t1 n = S t1 n := ite_eq_right (by omega)
    have ha : (finalRun n (S t1 n) t1).isSome := by rw [← hi]; exact hF.1
    obtain ⟨t', _, hS, hnA⟩ := (key (S t1 n) (S_pos hn4 h2)).1 ⟨t1, ha⟩
    refine hnA ((A_iff n _).2 ⟨t1, hF, ?_⟩)
    rw [M_stable hS]; omega
  · have hQ : ∃ t, 2 ≤ t ∧ S t n = S t0 n ∧ ¬ A (n, Mprice t n + 1) :=
      ⟨t0, ht0, rfl, fun hA' => by
        obtain ⟨t, hF, _⟩ := (A_iff _ _).1 hA'
        exact hact ⟨t, hF.1⟩⟩
    obtain ⟨t, ht⟩ := (key (S t0 n) (S_pos hn4 ht0)).2 hQ
    refine hact ⟨max t t0, ?_⟩
    have hi : inp (max t t0) n = S t0 n := by
      have : max t t0 ≠ 1 := by have := le_max_right t t0; omega
      unfold inp
      rw [ite_eq_right this]
      exact S_congr (hlim _ (le_max_right t t0))
    show (finalRun n (inp (max t t0) n) (max t t0)).isSome
    rw [hi]
    exact finalRun_mono (le_max_left t t0) ht

end PB
end M22x18
