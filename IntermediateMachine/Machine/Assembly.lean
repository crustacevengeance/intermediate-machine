import IntermediateMachine.Machine.FiniteTapes
import Mathlib.Data.Fintype.Sum
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Computability.Reduce
import Mathlib.Computability.PartrecCode
/-! Every c.e. set, neither empty nor full, is many-one equivalent to the halting of a Turing machine on ALL its configurations. -/
namespace Mach
open Function Relation IntermediateMachine
set_option linter.all false

theorem finPos {k : ℕ} (p : Prog (Fin k)) : Finite (Pos p) := by
  induction p with
  | inc i => exact inferInstanceAs (Finite Unit)
  | clr i => exact inferInstanceAs (Finite Unit)
  | tch i => exact inferInstanceAs (Finite Bool)
  | seq p q hp hq => exact inferInstanceAs (Finite (Pos p ⊕ Pos q))
  | loop i p hp => exact inferInstanceAs (Finite (Option (Pos p)))

theorem finQ {S : Type} {k : ℕ} [Finite S] : Finite (Q S k) := by
  let f : Q S k → Fin 6 × Option (Fin k) × S
    | .back s => (0, none, s) | .bounce s => (1, none, s) | .seekI i s => (2, some i, s)
    | .putI i s => (3, some i, s) | .seekD i s => (4, some i, s) | .putD i s => (5, some i, s)
  refine Finite.of_injective f fun x y h => ?_
  cases x <;> cases y <;> simp_all [f]

theorem codes {k : ℕ} : ∃ (b : ℕ) (e : Fin (b + 1) ≃ Sym k), e 0 = fun _ => false := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Sym k)
  cases n with
  | zero => exact (e fun _ => false).elim0
  | succ b => exact ⟨b, (Equiv.swap 0 (e fun _ => false)).trans e.symm, by simp⟩

theorem enum {P : ℕ → Prop} (h : REPred P) :
    ∃ f0 : ℕ → ℕ → ℕ, Primrec₂ f0 ∧ (∀ x s, f0 x s = 0 → f0 x (s + 1) = 0) ∧ ∀ x, (∃ s, f0 x s = 0) ↔ P x := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 (h.map (g := fun _ _ => 0) (Computable.const 0)))
  refine ⟨fun x s => bif (Nat.Partrec.Code.evaln s c x).isSome then 0 else 1, ?_, ?_, ?_⟩
  · exact Primrec.cond (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
      ((Primrec.snd.pair (Primrec.const c)).pair Primrec.fst))) (Primrec.const 0) (Primrec.const 1)
  · intro x s hs
    simp only at hs ⊢
    cases e : Nat.Partrec.Code.evaln s c x with
    | none => rw [e] at hs; cases hs
    | some v =>
      have : v ∈ Nat.Partrec.Code.evaln (s + 1) c x := Nat.Partrec.Code.evaln_mono (Nat.le_succ s) e
      have : Nat.Partrec.Code.evaln (s + 1) c x = some v := this
      rw [this]; rfl
  · intro x
    have d : (Nat.Partrec.Code.eval c x).Dom ↔ P x := by rw [hc]; simp [Part.assert]
    rw [← d, Part.dom_iff_mem]
    constructor
    · rintro ⟨s, hs⟩
      simp only at hs
      cases e : Nat.Partrec.Code.evaln s c x with
      | none => rw [e] at hs; cases hs
      | some v => exact ⟨v, Nat.Partrec.Code.evaln_complete.2 ⟨s, e⟩⟩
    · rintro ⟨v, hv⟩
      obtain ⟨s, e⟩ := Nat.Partrec.Code.evaln_complete.1 hv
      have e : Nat.Partrec.Code.evaln s c x = some v := e
      exact ⟨s, by simp only [e]; rfl⟩

section it
variable {a b : ℕ} (M : TM a b)
def it (n : ℕ) (c : Cfg a b) : Cfg a b := (fun c => (step M c).getD c)^[n] c
theorem it_red (n : ℕ) (c : Cfg a b) : Red (step M) c (it M n c) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    have e : it M (n + 1) c = (step M (it M n c)).getD (it M n c) := iterate_succ_apply' _ _ _
    rw [e]
    cases h : step M (it M n c) with
    | none => exact ih
    | some d => exact ih.tail h
theorem red_it {c d : Cfg a b} (h : Red (step M) c d) : ∃ n, it M n c = d := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ s ih =>
    obtain ⟨n, e⟩ := ih
    refine ⟨n + 1, ?_⟩
    have e' : it M (n + 1) c = (step M (it M n c)).getD (it M n c) := iterate_succ_apply' _ _ _
    rw [e', e, s]; rfl
end it

theorem find_init {b : ℕ} (P : Fin (b + 1) → Bool) (g : Fin (b + 1)) (h0 : P 0 = false) (h1 : P g = true) (m : ℕ) :
    (List.replicate m 0 ++ [g]).findIdx P = m := by
  induction m with
  | zero => simp [List.findIdx_cons, h1]
  | succ m ih => rw [List.replicate_succ, List.cons_append, List.findIdx_cons, h0, ih]; rfl

theorem machine_of_re {P : ℕ → Prop} (hP : REPred P) (h1 : ∃ x, P x) (h2 : ∃ x, ¬ P x) :
    ∃ (a b : ℕ) (M : TM a b), Halts M ≤₀ P ∧ P ≤₀ Halts M := by
  obtain ⟨x1, h1⟩ := h1
  obtain ⟨x0, h2⟩ := h2
  have hP' : REPred fun v : ℕ => P v.pred := Partrec.comp hP Primrec.pred.to_comp
  obtain ⟨f0, hf, mono, hf0⟩ := enum hP'
  obtain ⟨k, n, t, o, q, G⟩ := exists_good hf mono
  haveI := finPos (body n t q)
  haveI : Finite (Q (MS n t q) k) := finQ
  obtain ⟨a, ⟨eQ'⟩⟩ := Finite.exists_equiv_fin (Q (MS n t q) k)
  obtain ⟨b, eG, e0⟩ := codes (k := k)
  let eQ := eQ'.symm
  let M : TM a b := mkTM eQ eG (prog n t o q)
  let s0 := start n t q
  have dec : ∀ c f, Rel eQ eG c f → tourC eQ eG s0 c = true → (Halts M c ↔ P (valC eG n c).pred) := by
    intro c f h ht
    obtain ⟨r, hF, hr⟩ := of_tourC eQ eG s0 n e0 h ht
    rw [h.halts, hal_iff G r hF, hf0, hr]
  refine ⟨a, b, M, ?_, ?_⟩
  · -- halting reduces to P
    let stp : Cfg a b → Bool := fun c => !(step M c).isSome || (deadC eQ eG c || tourC eQ eG s0 c)
    let ans : Cfg a b → ℕ := fun c => bif (step M c).isSome then (bif deadC eQ eG c then x0 else (valC eG n c).pred) else x1
    have ps : Primrec stp := Primrec.or.comp (Primrec.not.comp (Primrec.option_isSome.comp (step_prim M)))
      (Primrec.or.comp (deadC_prim eQ eG) (tourC_prim eQ eG s0))
    have pa : Primrec ans := Primrec.cond (Primrec.option_isSome.comp (step_prim M))
      (Primrec.cond (deadC_prim eQ eG) (Primrec.const x0) (Primrec.pred.comp (valC_prim eG n))) (Primrec.const x1)
    have pit : Primrec fun z : Cfg a b × ℕ => it M z.2 z.1 :=
      Primrec.nat_iterate Primrec.snd Primrec.fst
        ((Primrec.option_getD.comp ((step_prim M).comp Primrec.snd) Primrec.snd).to₂)
    have ex : ∀ c, ∃ m, stp (it M m c) = true := by
      intro c
      obtain ⟨g, r, h⟩ := settle' G ⟨eQ c.1, 0, fun x => eG (cell c x)⟩
      obtain ⟨d, rd, hd⟩ := (Rel.view eQ eG c).red (prog n t o q) r
      obtain ⟨m, rfl⟩ := red_it M rd
      refine ⟨m, ?_⟩
      simp only [stp, Bool.or_eq_true, Bool.not_eq_true']
      rcases h with h | h | ⟨r, h⟩
      · rcases hd.step (prog n t o q) with ⟨x, _⟩ | ⟨_, _, _, x, _⟩
        · exact .inl (by rw [show step M _ = none from x]; rfl)
        · rw [show fstep _ g = none from h] at x; cases x
      · exact .inr (.inl ((deadC_iff eQ eG e0 hd).2 h))
      · exact .inr (.inr (tourC_of eQ eG s0 e0 hd h))
    have good : ∀ c, stp c = true → (Halts M c ↔ P (ans c)) := by
      intro c hc
      have hv := Rel.view eQ eG c
      cases hs : step M c with
      | none =>
        simp only [ans, hs]
        exact ⟨fun _ => h1, fun _ => ⟨0, .stop hs⟩⟩
      | some d =>
        cases hd : deadC eQ eG c with
        | true =>
          simp only [ans, hs, hd]
          refine ⟨fun h => ?_, fun h => (h2 h).elim⟩
          exact (not_hal_dead _ ((deadC_iff eQ eG e0 hv).1 hd) ((hv.halts _).1 h)).elim
        | false =>
          simp only [stp, hs, hd] at hc
          simp only [ans, hs, hd]
          exact dec c _ hv (by simpa using hc)
    have cf : Computable fun c => ans (it M (Nat.find (ex c)) c) := by
      have p1 : Partrec fun c : Cfg a b => Nat.rfind fun m => Part.some (stp (it M m c)) :=
        Partrec.rfind ((ps.comp pit).to_comp.partrec.to₂)
      have p2 : Computable fun z : Cfg a b × ℕ => ans (it M z.2 z.1) := (pa.comp pit).to_comp
      refine (p1.map p2.to₂).of_eq_tot fun c => ?_
      refine Part.mem_map_iff _ |>.2 ⟨Nat.find (ex c), ?_, rfl⟩
      refine Nat.mem_rfind.2 ⟨?_, fun {m} hm => ?_⟩
      · rw [Nat.find_spec (ex c)]; exact Part.mem_some _
      · have := Nat.find_min (ex c) hm
        rw [Bool.not_eq_true] at this
        rw [this]; exact Part.mem_some _
    exact ⟨_, cf, fun c => (Hal.iff_red (it_red M _ c)).trans (good _ (Nat.find_spec (ex c)))⟩
  · -- P reduces to halting
    let g0 := eG.symm fun x => decide (x ≠ some n)
    let g1 := eG.symm fun x => decide (x = some n)
    let init : ℕ → Cfg a b := fun m => (eQ.symm (.back s0), [], g0, List.replicate m 0 ++ [g1])
    have pr : Primrec fun m : ℕ => List.replicate m (0 : Fin (b + 1)) :=
      (Primrec.list_map Primrec.list_range (Primrec.const (0 : Fin (b + 1))).to₂).of_eq fun m => by simp
    have pi : Primrec init := (Primrec.const _).pair ((Primrec.const _).pair ((Primrec.const _).pair
      (Primrec.list_append.comp pr (Primrec.const _))))
    refine ⟨init, pi.to_comp, fun m => ?_⟩
    have ht : tourC eQ eG s0 (init m) = true := by
      simp only [tourC, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
      refine ⟨⟨rfl, by simp [init, g0]⟩, fun i _ => ?_⟩
      by_cases hi : i = n
      · exact ⟨g1, by simp [init], by simp [g1, hi]⟩
      · exact ⟨g0, by simp [init], by simp [g0, hi]⟩
    have hv : valC eG n (init m) = m + 1 := by
      simp only [valC, init]
      rw [List.findIdx_cons, show eG g0 (some n) = false by simp [g0],
        find_init (fun x => eG x (some n)) g1 (by simp [e0]) (by simp [g1])]
      rfl
    rw [dec _ _ (Rel.view eQ eG _) ht, hv]; rfl
end Mach
