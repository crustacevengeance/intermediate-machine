import Mathlib.Computability.PartrecCode
import Mathlib.Computability.RE
import Mathlib.Computability.TuringDegree
import IntermediateMachine.Degree.Incomplete
import IntermediateMachine.Statement
/-! The explicit set `A`, in a form that can be read alone: its definition only depends on Mathlib. -/
open Nat.Partrec Nat.Partrec.Code
namespace ExplicitSet
open IntermediateMachine (K chi)

/-- Program number `c`, on input `y`, halts within budget `t`. -/
def halts (c y t : ℕ) : Prop := (evaln t (Denumerable.ofNat Code c) y).isSome = true
/-- A new halt at time `t+1`: some program `c < n`, on some input `y < n^4`, has just halted. -/
def New (n t : ℕ) : Prop := ∃ c < n, ∃ y < n ^ 4, halts c y (t + 1) ∧ ¬ halts c y t
open Classical in
/-- The price of row `n` at time `t`: the time of the last new halt. -/
noncomputable def price (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if New n t then t + 1 else price n t
/-- `(n, m) ∈ A`: at some time `t`, program `n` has halted on the current price, and this price is `≤ m`. -/
def A : Set ℕ := {x | ∃ t, halts x.unpair.1 (price x.unpair.1 t) t ∧ price x.unpair.1 t ≤ x.unpair.2}

theorem price_eq (n t : ℕ) : price n t = PoC.price n t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold price PoC.price
    rw [ih]
    by_cases h : New n t
    · rw [ite_eq_left h, ite_eq_left (show PoC.New n t from h)]
    · rw [ite_eq_right h, ite_eq_right (show ¬ PoC.New n t from h)]

theorem A_eq : A = PoC.ASet := by
  ext x
  show (∃ t, _) ↔ ∃ t, _
  simp only [price_eq]; rfl

/-- `A` is c.e. and of strictly intermediate degree: `0 < deg A < 0'`. -/
theorem A_intermediate :
    REPred (· ∈ A) ∧ ¬ ComputablePred (· ∈ A) ∧
    TuringReducible (chi A) (chi K) ∧ ¬ TuringReducible (chi K) (chi A) := by
  rw [A_eq]; exact PoC.A_intermediate

end ExplicitSet
