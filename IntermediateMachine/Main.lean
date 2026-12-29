import IntermediateMachine.Machine.Assembly
import IntermediateMachine.Degree.ManyOne
/-! THE THEOREMS announced in `Statement.lean`. -/
namespace IntermediateMachine
open ExplicitSet

/-- from a predicate on an encoded type to the set of its codes -/
theorem code_le {α : Type} [Primcodable α] {P : α → Prop} {B : Set ℕ} (h : P ≤₀ (· ∈ B)) (x0 : ℕ) (hx0 : x0 ∉ B) :
    (· ∈ {x : ℕ | ∃ c : α, Encodable.decode x = some c ∧ P c}) ≤₀ (· ∈ B) := by
  obtain ⟨f, hf, hf'⟩ := h
  refine ⟨fun x => ((Encodable.decode x : Option α).map f).getD x0, ?_, fun x => ?_⟩
  · exact Computable.option_getD (Computable.option_map Computable.decode (hf.comp Computable.snd).to₂) (Computable.const x0)
  · show (∃ c : α, _ ∧ _) ↔ _
    cases e : (Encodable.decode x : Option α) with
    | none => simpa [e] using hx0
    | some c => simpa [e] using hf' c
theorem le_code {α : Type} [Primcodable α] {P : α → Prop} {B : Set ℕ} (h : (· ∈ B) ≤₀ P) :
    (· ∈ B) ≤₀ (· ∈ {x : ℕ | ∃ c : α, Encodable.decode x = some c ∧ P c}) := by
  obtain ⟨g, hg, hg'⟩ := h
  refine ⟨fun x => Encodable.encode (g x), Computable.encode.comp hg, fun x => ?_⟩
  show _ ↔ ∃ c : α, _ ∧ _
  simpa using hg' x

theorem machine_of_ce : EveryCeSetStatement := fun _ h h1 h2 => Mach.machine_of_re h h1 h2

theorem intermediate_machine : IntermediateMachineStatement := by
  obtain ⟨hre, hnc, hAK, hKA⟩ := A_intermediate
  have h1 : ∃ x, x ∈ A := by
    by_contra h
    push Not at h
    exact hnc ((ComputablePred.computable_iff.2 ⟨fun _ => false, Computable.const _, by funext x; simp [h x]⟩))
  have h2 : ∃ x, ¬ x ∈ A := by
    by_contra h
    push Not at h
    exact hnc ((ComputablePred.computable_iff.2 ⟨fun _ => true, Computable.const _, by funext x; simp [h x]⟩))
  obtain ⟨a, b, M, hM1, hM2⟩ := Mach.machine_of_re hre h1 h2
  obtain ⟨x0, hx0⟩ := h2
  have r1 : (· ∈ HaltSet M) ≤₀ (· ∈ A) := code_le hM1 x0 hx0
  have r2 : (· ∈ A) ≤₀ (· ∈ HaltSet M) := le_code hM2
  refine ⟨a, b, M, ?_, fun h => hnc (ComputablePred.computable_of_manyOneReducible r2 h),
    (turing_of_m r1).trans hAK, fun h => hKA (h.trans (turing_of_m r1))⟩
  obtain ⟨F, hF, hF'⟩ := r1
  have h : REPred fun x => F x ∈ A := Partrec.comp hre hF
  exact REPred.of_eq h fun x => (hF' x).symm
end IntermediateMachine
