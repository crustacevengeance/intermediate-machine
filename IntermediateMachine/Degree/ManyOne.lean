import Mathlib.Computability.Reduce
import IntermediateMachine.Degree.ExplicitSet
/-! `A` is undecidable but not many-one complete. -/
namespace ExplicitSet
open IntermediateMachine (K chi)

/-- A many-one reduction gives a Turing reduction. -/
theorem turing_of_m {S T : Set ℕ} (h : (· ∈ S) ≤₀ (· ∈ T)) : TuringReducible (chi S) (chi T) := by
  obtain ⟨f, hf, e⟩ := h
  have ho : Nat.RecursiveIn {chi T} (chi T) := .oracle _ rfl
  have hp : Nat.RecursiveIn {chi T} (fun n => Part.some (f n)) :=
    (Partrec.nat_iff.1 hf.partrec).recursiveIn
  refine RecursiveIn.iff_nat.2 ((Nat.RecursiveIn.comp ho hp).of_eq fun n => ?_)
  have h1 : n ∈ S ↔ f n ∈ T := e n
  have h2 : chi T (f n) = chi S n := by
    unfold chi
    by_cases h : n ∈ S
    · rw [ite_eq_left h, ite_eq_left (h1.1 h)]
    · rw [ite_eq_right h, ite_eq_right (fun k => h (h1.2 k))]
  exact (Part.bind_some (f n) (chi T)).trans h2

/-- The halting problem is c.e. -/
theorem K_re : REPred (· ∈ K) :=
  (Nat.Partrec.Code.eval_part.comp ((Computable.ofNat Nat.Partrec.Code).comp (Computable.fst.comp Computable.unpair))
    (Computable.snd.comp Computable.unpair)).dom_re

/-- `A` is c.e., undecidable, and not every c.e. set many-one reduces to it: `A` is not many-one complete. -/
theorem A_not_m_complete :
    REPred (· ∈ A) ∧ ¬ ComputablePred (· ∈ A) ∧ ¬ (∀ S : Set ℕ, REPred (· ∈ S) → (· ∈ S) ≤₀ (· ∈ A)) := by
  refine ⟨A_intermediate.1, A_intermediate.2.1, fun h => A_intermediate.2.2.2 (turing_of_m (h K ?_))⟩
  exact K_re
end ExplicitSet
