import IntermediateMachine.Degree.Incomplete
/-! # Rows of a priority construction, for an abstract machine
A machine is given by two halting predicates with a time bound. Programs are numbers: the text of the program `x ≥ 1` is
the binary expansion of `x` without its leading 1, and its length is `lg x` (integer part of the logarithm in base 2, defined in `Degree/Tail.lean`). Definitions only. -/
namespace A3.Rows
open PoC (lg len)

/-- `hx x t`: the program `x`, started without argument, has halted within `t` ticks.
`hf n j t`: the program `n`, started on the numeral `s_j`, has halted within `t` ticks. -/
structure Mach where
  hx : ℕ → ℕ → Bool
  hf : ℕ → ℕ → ℕ → Bool

variable (M : Mach)

/-- `D n = 2^|n|`: the length of the programs watched by row `n`. -/
def D (n : ℕ) : ℕ := 2 ^ lg n
/-- A change at tick `t`: some program of length `D n` halts exactly at tick `t`. -/
def chg (n t : ℕ) : Prop :=
  ∃ x < 2 ^ (D n + 1), 2 ^ D n ≤ x ∧ M.hx x t = true ∧ ∀ t' < t, M.hx x t' = false
instance (n t : ℕ) : Decidable (chg M n t) := inferInstanceAs (Decidable (∃ x < _, _))
/-- Number of changes at ticks `< t` (the index `j` of the current numeral). -/
def cnt (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if chg M n t then cnt n t + 1 else cnt n t
/-- The price at tick `t`: `0`, or the moment just after the last change `< t`. -/
def price (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if chg M n t then t + 1 else price n t
/-- Row `n` acts at tick `t`: the run of `n` on `s_j`, restarted at the last change, has halted. -/
def acts (n t : ℕ) : Prop := M.hf n (cnt M n t) (t - price M n t) = true
instance (n t : ℕ) : Decidable (acts M n t) := inferInstanceAs (Decidable (_ = true))
/-- `(n, m)` is in the set: row `n` acts at a moment when its price is `≤ m`. -/
def ASet : Set ℕ := {x | ∃ t, acts M x.unpair.1 t ∧ price M x.unpair.1 t ≤ x.unpair.2}

/-- First condition: both predicates are monotone in `t` and primitive recursive. -/
structure Mach.OK : Prop where
  monox : ∀ x t t', t ≤ t' → M.hx x t = true → M.hx x t' = true
  monof : ∀ n j t t', t ≤ t' → M.hf n j t = true → M.hf n j t' = true
  primx : Primrec fun p : ℕ × ℕ => M.hx p.1 p.2
  primf : Primrec fun p : ℕ × ℕ × ℕ => M.hf p.1 p.2.1 p.2.2

/-- Second condition (universality on numerals, with padding): every c.e. predicate `R (y, j)` is the halting behaviour of
programs `w b y`, given by a primitive recursive function, of length linear in the length of `y`.
`w true y`, without argument, halts iff `R (y, 0)`, whatever is appended to its text.
`w false y`, on the numeral `s_j`, halts iff `R (y, j)`. -/
def Univ : Prop := ∀ R : ℕ × ℕ → Prop, REPred R →
  ∃ (w : Bool → ℕ → ℕ) (C : ℕ), (∀ b, Primrec (w b)) ∧ (∀ b y, 1 ≤ w b y) ∧
    (∀ b y, lg (w b y) ≤ C * (lg y + 1)) ∧
    (∀ y r r', r' < 2 ^ r → ((∃ t, M.hx (w true y * 2 ^ r + r') t = true) ↔ R (y, 0))) ∧
    (∀ y j, (∃ t, M.hf (w false y) j t = true) ↔ R (y, j))

end A3.Rows
