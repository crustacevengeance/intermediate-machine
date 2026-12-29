import IntermediateMachine.M22x18.Table
/-! The same table and the same inputs, with another halting condition: "the machine enters a cycle". -/
namespace M22x18
open IntermediateMachine

/-- The configuration reached after exactly `n` steps; `none` if the machine halts before. -/
def after {a b : ℕ} (M : TM a b) : ℕ → Cfg a b → Option (Cfg a b)
  | 0, c => some c
  | n + 1, c => (step M c).bind (after M n)

/-- `c` leads to a cycle: some configuration reached from `c` comes back exactly, after `p > 0` steps. -/
def Cycles {a b : ℕ} (M : TM a b) (c : Cfg a b) : Prop := ∃ m p d, 0 < p ∧ after M m c = some d ∧ after M p d = some d

/-- The codes of ALL configurations that lead to a cycle. -/
def CycleSet {a b : ℕ} (M : TM a b) : Set ℕ := {x | ∃ c : Cfg a b, Encodable.decode x = some c ∧ Cycles M c}

/-- The cycle set of the 22 x 18 machine is c.e. and Turing equivalent to the halting problem `K`: its degree is `0'`.
Proved as `IntermediateMachine.machine22x18_cycles`. -/
def StatementCycles : Prop := REPred (· ∈ CycleSet M) ∧ TuringReducible (chi (CycleSet M)) (chi K) ∧
  TuringReducible (chi K) (chi (CycleSet M))
end M22x18
