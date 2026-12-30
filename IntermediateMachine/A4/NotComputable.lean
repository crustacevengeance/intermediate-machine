import IntermediateMachine.A4.Enumerable
/-! `ASet` is not computable (Kleene fixed point): the program `n` on `N_c` halts iff `(n, c + 1)` is not in the set. -/
namespace A4.Rows
variable {M : Mach}

theorem re_exists_bool {α : Type*} [Primcodable α] {f : α → ℕ → Bool} (hf : Computable₂ f) :
    REPred fun a => ∃ t, f a t = true := by
  refine (Partrec.rfind hf.partrec₂).dom_re.of_eq fun a => ?_
  rw [Nat.rfind_dom']
  simp

theorem halts_re : REPred fun p : ℕ × ℕ => ∃ t, PoC.halts p.1 p.2 t :=
  PoC.re_exists (P := fun (p : ℕ × ℕ) t => PoC.halts p.1 p.2 t)
    (PoC.halts_prim.comp (((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))

theorem price_pos {n t : ℕ} (h : chg M n 0) : 1 ≤ price M n (t + 1) := by
  have h1 : price M n 1 = 1 := by simp [price, h]
  exact h1 ▸ price_mono (by omega)

theorem ASet_not_computable (ok : M.OK) (U : Univ M) : ¬ ComputablePred (· ∈ ASet M) := by
  intro hA
  obtain ⟨fA, hfA, hfe⟩ := ComputablePred.computable_iff.1 hA
  have hfA' : ∀ x, x ∈ ASet M ↔ fA x = true := fun x => iff_of_eq (congrFun hfe x)
  obtain ⟨g, N, hg, hfin, -⟩ := U _ halts_re
  let f' : ℕ × ℕ → ℕ → Bool := fun p _ => !fA (Nat.pair (g p.1) (p.2 + 1))
  have c : Computable₂ f' := Primrec.not.to_comp.comp (hfA.comp (Primrec₂.natPair.comp
    (hg.comp (Primrec.fst.comp Primrec.fst)) (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))).to_comp)
  obtain ⟨e, he⟩ := PoC.fixed (R := fun p : ℕ × ℕ => ∃ t, f' p t = true) (re_exists_bool c)
  set n := g e with hn
  have key : ∀ j, (∃ t, M.h n j t = true) ↔ Nat.pair n (j + 1) ∉ ASet M := by
    intro j
    rw [hfin e j, he j]
    simp only [f', Bool.not_eq_true', hfA', exists_const, Bool.not_eq_true]
    exact Iff.rfl
  obtain ⟨t0, hlim⟩ := limit (M := M) n
  by_cases hact : ∃ t, acts M n t
  · obtain ⟨k, hk⟩ := hact
    have p := price_pos (t := k) (ok.zero _ _ _ hk)
    refine (key _).1 ⟨_, hk⟩ ((mem_pair _ _).2 ⟨k, hk, ?_⟩)
    omega
  · have none : ∀ m, Nat.pair n m ∉ ASet M := fun m h => by
      obtain ⟨t, ha, _⟩ := (mem_pair _ _).1 h
      exact hact ⟨t, ha⟩
    obtain ⟨t1, ht1⟩ := (key (price M n t0 - 1)).2 (none _)
    refine hact ⟨t0 + t1, ?_⟩
    have e1 := stable hlim (show t0 ≤ t0 + t1 + 1 by omega)
    show M.h n (price M n _ - 1) (_ - price M n _) = true
    rw [e1]
    have := price_le (M := M) n t0
    exact ok.mono _ _ _ _ (by omega) ht1
end A4.Rows
