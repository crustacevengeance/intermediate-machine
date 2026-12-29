import IntermediateMachine.A3.Enumerable
/-! `ASet` is not computable (Kleene fixed point and universality on numerals). -/
namespace A3.Rows
open PoC (lg len)
variable {M : Mach}

theorem re_exists_bool {α : Type*} [Primcodable α] {f : α → ℕ → Bool} (hf : Computable₂ f) :
    REPred fun a => ∃ t, f a t = true := by
  refine (Partrec.rfind hf.partrec₂).dom_re.of_eq fun a => ?_
  rw [Nat.rfind_dom']
  simp

theorem halts_re : REPred fun p : ℕ × ℕ => ∃ t, PoC.halts p.1 p.2 t :=
  PoC.re_exists (P := fun (p : ℕ × ℕ) t => PoC.halts p.1 p.2 t)
    (PoC.halts_prim.comp (((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))

theorem ASet_not_computable (ok : M.OK) (U : Univ M) : ¬ ComputablePred (· ∈ ASet M) := by
  intro hA
  obtain ⟨fA, hfA, hfe⟩ := ComputablePred.computable_iff.1 hA
  have hfA' : ∀ x, x ∈ ASet M ↔ fA x = true := fun x => iff_of_eq (congrFun hfe x)
  obtain ⟨w, C, hw, -, -, -, hfin⟩ := U _ halts_re
  let g : ℕ → ℕ := w false
  have hg : Primrec g := hw false
  -- the predicate of the fixed point: `j` changes have occurred, and `(n, price) ∉ A`
  let f' : ℕ × ℕ → ℕ → Bool := fun p t =>
    decide (cnt M (g p.1) t = p.2) && !fA (Nat.pair (g p.1) (price M (g p.1) t))
  have gz : Primrec fun z : (ℕ × ℕ) × ℕ => g z.1.1 := hg.comp (Primrec.fst.comp Primrec.fst)
  have c1 : Primrec fun z : (ℕ × ℕ) × ℕ => decide (cnt M (g z.1.1) z.2 = z.1.2) :=
    Primrec.eq.decide.comp ((cnt_prim ok).comp gz Primrec.snd) (Primrec.snd.comp Primrec.fst)
  have c2 : Computable fun z : (ℕ × ℕ) × ℕ => !fA (Nat.pair (g z.1.1) (price M (g z.1.1) z.2)) :=
    Primrec.not.to_comp.comp (hfA.comp (Primrec₂.natPair.comp gz
      ((price_prim ok).comp gz Primrec.snd)).to_comp)
  have c : Computable₂ f' := (Primrec.and.to_comp).comp c1.to_comp c2
  obtain ⟨e, he⟩ := PoC.fixed (R := fun p : ℕ × ℕ => ∃ t, f' p t = true) (re_exists_bool c)
  set n := g e with hn
  have key : ∀ j, (∃ t, M.hf n j t = true) ↔ ∃ t, cnt M n t = j ∧ Nat.pair n (price M n t) ∉ ASet M := by
    intro j
    rw [hfin e j, he j]
    refine exists_congr fun t => ?_
    simp only [f', Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', hfA', Bool.not_eq_true]
    exact Iff.rfl
  obtain ⟨t0, hlim⟩ := limit (M := M) n
  by_cases hact : ∃ t, acts M n t
  · -- the row acts at tick `k`: then `(n, price) ∉ A`, but acting puts `(n, price)` in `A`
    obtain ⟨k, hk⟩ := hact
    obtain ⟨t, hc, hnA⟩ := (key _).1 ⟨_, hk⟩
    refine hnA ((mem_pair _ _).2 ⟨k, hk, ?_⟩)
    rw [price_of_cnt' hc]
  · -- the row never acts: `n` halts on the last numeral, and it has enough time
    have hQ : ∃ t, cnt M n t = cnt M n t0 ∧ Nat.pair n (price M n t) ∉ ASet M :=
      ⟨t0, rfl, fun h => by
        obtain ⟨t, ha, _⟩ := (mem_pair _ _).1 h
        exact hact ⟨t, ha⟩⟩
    obtain ⟨t1, ht1⟩ := (key _).2 hQ
    refine hact ⟨max t0 (t1 + price M n t0), ?_⟩
    obtain ⟨e1, e2⟩ := stable hlim (le_max_left t0 (t1 + price M n t0))
    show M.hf n (cnt M n _) (_ - price M n _) = true
    rw [e1, e2]
    refine ok.monof _ _ _ _ ?_ ht1
    have := le_max_right t0 (t1 + price M n t0)
    omega

end A3.Rows
