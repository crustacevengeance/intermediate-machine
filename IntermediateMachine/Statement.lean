import Mathlib.Computability.TuringDegree
import Mathlib.Computability.Reduce
/-!
# The statement

This file is meant to be read alone. It contains every definition used by the theorems and depends only on Mathlib.
The proofs are in `Main.lean`.

Taken from Mathlib: `REPred` (computably enumerable), `ComputablePred` (decidable), `≤₀` (many-one reducible),
`TuringReducible`, `Nat.Partrec.Code` (programs) and `Encodable.decode` (numbering of pairs and lists).
-/
namespace IntermediateMachine

/-! ### Turing machines -/

/-- An ordinary Turing machine with `a` states and `b + 1` symbols; `0` is the blank.
The table maps (state, symbol read) to `none` (halt) or to (symbol written, move right?, new state). -/
abbrev TM (a b : ℕ) := Fin a → Fin (b + 1) → Option (Fin (b + 1) × Bool × Fin a)

/-- An arbitrary configuration with a finite tape: state, cells to the left of the head (nearest first),
cell under the head, cells to the right (nearest first). All other cells are blank. -/
abbrev Cfg (a b : ℕ) := Fin a × List (Fin (b + 1)) × Fin (b + 1) × List (Fin (b + 1))

/-- One step; `none` means that the machine has halted. -/
def step {a b : ℕ} (M : TM a b) (c : Cfg a b) : Option (Cfg a b) :=
  match M c.1 c.2.2.1 with
  | none => none
  | some (y, true, q) => some (q, y :: c.2.1, c.2.2.2.headD 0, c.2.2.2.tail)
  | some (y, false, q) => some (q, c.2.1.tail, c.2.1.headD 0, y :: c.2.2.2)

/-- `HaltsIn σ n c`: after exactly `n` steps of `σ` from `c`, no further step is possible. -/
inductive HaltsIn {α : Type} (σ : α → Option α) : ℕ → α → Prop
  | stop {c} : σ c = none → HaltsIn σ 0 c
  | next {n c d} : σ c = some d → HaltsIn σ n d → HaltsIn σ (n + 1) c

/-- `M` halts from the configuration `c`. -/
def Halts {a b : ℕ} (M : TM a b) (c : Cfg a b) : Prop := ∃ n, HaltsIn (step M) n c

/-- The halting set of `M`: the codes of ALL configurations from which `M` halts. -/
def HaltSet {a b : ℕ} (M : TM a b) : Set ℕ := {x | ∃ c : Cfg a b, Encodable.decode x = some c ∧ Halts M c}

/-! ### Degrees -/

/-- The halting problem: pairs (program, input) such that the program halts on the input. -/
def K : Set ℕ := {x | (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code x.unpair.1) x.unpair.2).Dom}

open Classical in
/-- Characteristic function of a set, as an oracle for `TuringReducible`. -/
noncomputable def chi (S : Set ℕ) : ℕ →. ℕ := fun n => Part.some (if n ∈ S then 1 else 0)

/-- `S` is c.e. and its Turing degree is strictly between `0` and `0'`. -/
def Intermediate (S : Set ℕ) : Prop :=
  REPred (· ∈ S) ∧ ¬ ComputablePred (· ∈ S) ∧ TuringReducible (chi S) (chi K) ∧ ¬ TuringReducible (chi K) (chi S)

/-! ### What is proved -/

/-- Some Turing machine has a halting set of intermediate degree. Proved as `intermediate_machine`. -/
def IntermediateMachineStatement : Prop := ∃ (a b : ℕ) (M : TM a b), Intermediate (HaltSet M)

/-- More generally, every c.e. set `P`, neither empty nor full, is many-one equivalent to the halting problem of some
Turing machine on all its configurations. Proved as `machine_of_ce`. -/
def EveryCeSetStatement : Prop := ∀ P : ℕ → Prop, REPred P → (∃ x, P x) → (∃ x, ¬ P x) →
  ∃ (a b : ℕ) (M : TM a b), Halts M ≤₀ P ∧ P ≤₀ Halts M

end IntermediateMachine
