import IntermediateMachine.Degree.Incomplete
/-! # Rows of a priority construction, second version
Compared with `A3/Rows.lean`: a program receives the *time* of its last restart, a row is restarted and run in the same tick,
and the set of watched programs is an arbitrary finite set. Definitions only. -/
namespace A4.Rows
open PoC (lg len)

/-- `h x j t`: the program `x`, started on the numeral `N_j`, has halted within `t` ticks.
`w n x`: row `n` watches the program `x`, which is then `< b n`. -/
structure Mach where
  h : ℕ → ℕ → ℕ → Bool
  w : ℕ → ℕ → Bool
  b : ℕ → ℕ

variable (M : Mach)
/-- A change at tick `t`: some watched program, started on `N_0`, halts exactly at tick `t`. -/
def chg (n t : ℕ) : Prop := ∃ x < M.b n, M.w n x = true ∧ M.h x 0 t = true ∧ ∀ t' < t, M.h x 0 t' = false
instance (n t : ℕ) : Decidable (chg M n t) := inferInstanceAs (Decidable (∃ x < _, _))
/-- `0` if there is no change at a tick `< t`; otherwise `c + 1`, where `c` is the last one. -/
def price (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if chg M n t then t + 1 else price n t
/-- Row `n` acts at tick `t`: its run, started at the last change `c ≤ t` on the numeral `N_c`, has halted. -/
def acts (n t : ℕ) : Prop := M.h n (price M n (t + 1) - 1) (t + 1 - price M n (t + 1)) = true
instance (n t : ℕ) : Decidable (acts M n t) := inferInstanceAs (Decidable (_ = true))
/-- `(n, m)` is in the set: row `n` acts at a tick at which its last change `c` is `< m`. -/
def ASet : Set ℕ := {x | ∃ t, acts M x.unpair.1 t ∧ price M x.unpair.1 (t + 1) ≤ x.unpair.2}

structure Mach.OK : Prop where
  mono : ∀ n j t t', t ≤ t' → M.h n j t = true → M.h n j t' = true
  primh : Primrec fun p : ℕ × ℕ × ℕ => M.h p.1 p.2.1 p.2.2
  primw : Primrec fun p : ℕ × ℕ => M.w p.1 p.2
  primb : Primrec M.b
  /-- every row that acts has a change at tick 0 -/
  zero : ∀ n j t, M.h n j t = true → chg M n 0
/-- Universality: every c.e. predicate `R (y, j)` is the halting behaviour on `N_j` of programs `g y`, given by a primitive
recursive function; `g y` is watched by every large row whose length is not much smaller than the length of `y`. -/
def Univ : Prop := ∀ R : ℕ × ℕ → Prop, REPred R → ∃ (g : ℕ → ℕ) (N : ℕ), Primrec g ∧
  (∀ y j, (∃ t, M.h (g y) j t = true) ↔ R (y, j)) ∧
  (∀ n y, N ≤ lg n → y < 2 ^ (4 * lg n) → g y < M.b n ∧ M.w n (g y) = true)
end A4.Rows
