import IntermediateMachine.M16x12.CleanOverflow
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.WellFounded
/-! The measures between two overflows, and a reduction of the sorting lemma. -/

namespace M16x12Over
open IntermediateMachine Mach
open M16x12 (M Decide Overflowing startCfg it_add)

def estR (s : Fin 12) : Bool := s == 6 || s == 7 || s == 8 || s == 11

def isForeign (s : Fin 12) : Bool := s == 1 || s == 2 || s == 3 || s == 4 || s == 5 || s == 9 || s == 10

def reg (c : Cfg 16 11) : List (Fin 12) := c.2.1.takeWhile estR

def outside (c : Cfg 16 11) : List (Fin 12) := c.2.1.dropWhile estR

def mb (c : Cfg 16 11) : ℕ := (outside c).countP isForeign

def ma (c : Cfg 16 11) : ℕ := (M16x12Half.strip (outside c)).length

def mic (c : Cfg 16 11) : ℕ := (reg c).count 8

def mLr (c : Cfg 16 11) : ℕ := (reg c).countP (· != 11)

def dr (c : Cfg 16 11) : List (Fin 12) := (c.2.2.2.dropWhile (· == 1)).dropWhile (· == 6)

def mr (c : Cfg 16 11) : ℕ := (dr c).countP (· != 0)

def md (c : Cfg 16 11) : ℕ := c.2.2.2.length - (dr c).length + (dr c).findIdx (· != 0) + 1

def me4 (c : Cfg 16 11) : ℕ := if mr c = 0 then 0 else md c + 3 - mLr c

def mu (c : Cfg 16 11) : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ := toLex (mr c, toLex (mb c, toLex (ma c, toLex (me4 c, mic c))))

def Decrease : Prop := ∀ c, Overflowing c → ¬ CleanOvf c → ∀ m, 1 ≤ m → Overflowing (it M m c) → (∀ j, 1 ≤ j → j < m → ¬ Overflowing (it M j c)) →
  mu (it M m c) < mu c ∨ CleanOvf (it M m c) ∨ ∃ m', Decide (it M m c) m'

theorem afterA_of (h12 : M16x12.ReachesA) (hb : Decrease) : M16x12.AfterA := by
  intro c
  refine WellFounded.induction (InvImage.wf mu wellFounded_lt) (C := fun c => Overflowing c → Outcome c) c ?_
  intro c ih hc
  by_cases hp : CleanOvf c
  · exact cleanOvf_end hp
  · obtain ⟨m0, h | h⟩ := h12 (it M 1 c)
    · exact transport ⟨m0, .inl h⟩
    · have ex : ∃ m, 1 ≤ m ∧ Overflowing (it M m c) := ⟨m0 + 1, by omega, by rw [it_add]; exact h⟩
      classical
      obtain ⟨m1, m2⟩ := Nat.find_spec ex
      have m3 : ∀ j, 1 ≤ j → j < Nat.find ex → ¬ Overflowing (it M j c) := fun j hj hl hd => Nat.find_min ex hl ⟨hj, hd⟩
      rcases hb c hc hp _ m1 m2 m3 with h | h | h
      · exact transport (ih _ h m2)
      · exact transport (cleanOvf_end h)
      · obtain ⟨m', h⟩ := h; exact transport ⟨m', .inl h⟩

theorem sorting_of_decrease (h12 : M16x12.ReachesA) (hb : Decrease) : M16x12.Sorting := M16x12.sorting_of h12 (afterA_of h12 hb)
end M16x12Over
