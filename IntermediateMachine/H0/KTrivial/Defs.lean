import IntermediateMachine.H0.KTrivial.Upstream.KraftChaitin
/-! K-triviality. `prefixComplexity` is the prefix-free Kolmogorov complexity, defined in `Upstream/Invariance.lean` from a
universal prefix-free machine. `IsKTrivial` is copied word for word from
`PaperLib/Computability/AlgorithmicRandomness/KTrivial.lean` (github.com/google-deepmind/formal-papers, Apache-2.0).
`prefixWord` comes there from the library TauCeti; it is defined here again. -/
namespace Computability

/-- The word `X 0, ..., X (n - 1)`. -/
def prefixWord {α : Type*} (X : ℕ → α) (n : ℕ) : List α := (List.range n).map X

theorem length_prefixWord {α : Type*} (X : ℕ → α) (n : ℕ) : (prefixWord X n).length = n := by simp [prefixWord]
theorem getElem_prefixWord {α : Type*} (X : ℕ → α) (n i : ℕ) (h : i < (prefixWord X n).length) :
    (prefixWord X n)[i] = X i := by simp [prefixWord]

/-- An infinite binary sequence `X : ℕ → Bool` is *K-trivial* if there exists `k : ℕ` such that
`prefixComplexity (prefixWord X ℓ) ≤ prefixComplexity (List.replicate ℓ false) + k` for every
prefix length `ℓ : ℕ`. -/
def IsKTrivial (X : ℕ → Bool) : Prop :=
  ∃ k : ℕ, ∀ ℓ : ℕ,
    prefixComplexity (prefixWord X ℓ) ≤ prefixComplexity (List.replicate ℓ false) + k

open Classical in
/-- A set of numbers is K-trivial if its characteristic sequence is. -/
def SetKTrivial (S : Set ℕ) : Prop := IsKTrivial fun n => decide (n ∈ S)
end Computability
