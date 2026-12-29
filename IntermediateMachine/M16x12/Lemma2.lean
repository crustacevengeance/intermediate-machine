import IntermediateMachine.M16x12.LeftBranch
import IntermediateMachine.M16x12.FarConfig
import IntermediateMachine.M16x12.WordCase
import IntermediateMachine.M16x12.FiniteRaises
/-! Lemma 2: every configuration halts, loops, drifts for ever, or reaches a canonical start. -/

namespace M16x12
open IntermediateMachine Mach

def FarAll : Prop := ∀ c, M16x12Over.Bad c → (∀ m, Overflowing (it M m c) → M16x12Over.ma (it M m c) = 0) → F.Far c

theorem afterA_of_far (hL : FarAll) : AfterA := by
  intro c hc
  by_contra h
  have h' : ¬ M16x12Over.Outcome c := h
  have hb : M16x12Over.Bad c := by
    refine ⟨hc, M16x12Over.not_outcome_decided h', fun m _ hp => h' (M16x12Over.transport (M16x12Over.cleanOvf_end hp)), fun m => ?_⟩
    obtain ⟨m0, hd | hd⟩ := reachesA (it M (m + 1) c)
    · exact absurd (decide_add hd) (M16x12Over.not_outcome_decided h' _)
    · exact ⟨m0 + (m + 1), by omega, by rw [it_add]; exact hd⟩
  obtain ⟨m, m1, m2⟩ := leftSide c hb
  have ha : ∀ m', Overflowing (it M m' (it M m c)) → M16x12Over.ma (it M m' (it M m c)) = 0 := fun m' hd => by
    rw [← it_add] at hd ⊢; exact m2 _ (by omega) hd
  obtain ⟨k, k1, k2⟩ := F.right_far _ m1 ha (hL _ m1 ha)
  exact h' (M16x12Over.transport (M16x12Over.transport (M16x12Word.outcome_ruler k1 (ha k k1) k2)))

theorem sorting_of_far (hL : FarAll) : Sorting := sorting_of reachesA (afterA_of_far hL)
theorem farAll : FarAll := F.far

theorem afterA : AfterA := afterA_of_far farAll

theorem sorting : Sorting := sorting_of_far farAll
end M16x12
