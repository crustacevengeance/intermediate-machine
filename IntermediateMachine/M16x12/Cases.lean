import IntermediateMachine.M16x12.Measure
/-! Case split according to the shape of the overflow. -/

namespace M16x12Over
open IntermediateMachine Mach
open M16x12 (M Decide Overflowing)

def Following (c : Cfg 16 11) : Prop := ∀ m, 1 ≤ m → Overflowing (it M m c) → (∀ j, 1 ≤ j → j < m → ¬ Overflowing (it M j c)) →
  mu (it M m c) < mu c ∨ CleanOvf (it M m c) ∨ ∃ m', Decide (it M m c) m'

def Decrease1 : Prop := ∀ c, Overflowing c → ¬ CleanOvf c → ma c = 0 → mr c = 0 → Following c

def Decrease4 : Prop := ∀ c, Overflowing c → ma c = 0 → mr c ≠ 0 → Following c

def Decrease3 : Prop := ∀ c, Overflowing c → ma c ≠ 0 → Following c

theorem decrease_of (h1 : Decrease1) (h3 : Decrease3) (h4 : Decrease4) : Decrease := by
  intro c hc hp
  by_cases ha : ma c = 0
  · by_cases hr : mr c = 0
    · exact h1 c hc hp ha hr
    · exact h4 c hc ha hr
  · exact h3 c hc ha

theorem afterA_of3 (h12 : M16x12.ReachesA) (h1 : Decrease1) (h3 : Decrease3) (h4 : Decrease4) : M16x12.AfterA :=
  afterA_of h12 (decrease_of h1 h3 h4)
end M16x12Over
