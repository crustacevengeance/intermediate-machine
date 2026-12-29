import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
/-! The set A of the 22 x 18 machine: queue language, price, action. -/
namespace M22x18
inductive Cell | bit (b : Bool) | tok | spec deriving DecidableEq

inductive Cmd | del | app (x : Bool)

/-- `0` = delete; `1 x` = append x; a last single `1` = append 0 -/
def parse : List Bool → List Cmd
  | [] => []
  | false :: w => Cmd.del :: parse w
  | true :: x :: w => Cmd.app x :: parse w
  | [true] => [Cmd.app false]

/-- "the first cell is 1 (or a token)" -/
def Cell.one : Cell → Bool
  | .bit b => b
  | _ => true


/-- result of the commands of one round: `none` = the run halts (a command met an empty queue);
`some (q, u)` = the round ended with queue `q`, `u` = deletions so far -/
def round : List Cmd → List Cell → ℕ → Option (List Cell × ℕ)
  | [], q, u => some (q, u)
  | _ :: _, [], _ => none
  | Cmd.del :: cs, c :: q, u => if c = Cell.tok then some (q, u + 1) else round cs q (u + 1)
  | Cmd.app x :: cs, c :: q, u => round cs (if c.one then (c :: q) ++ [Cell.bit x] else c :: q) u

/-- deletions made in a round that halts (needed for `u` of a halting run) -/
def roundDel : List Cmd → List Cell → ℕ → ℕ
  | [], _, u => u
  | _ :: _, [], u => u
  | Cmd.del :: cs, c :: q, u => if c = Cell.tok then u + 1 else roundDel cs q (u + 1)
  | Cmd.app x :: cs, c :: q, u => roundDel cs (if c.one then (c :: q) ++ [Cell.bit x] else c :: q) u

/-- the loop of `haltsBy`: queue, deletions so far, rounds finished so far, fuel -/
def runGo (cs : List Cmd) : List Cell → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | _, _, _, 0 => none
  | q, u, T, fuel + 1 =>
    match round cs q u with
    | none => some (T + 1, roundDel cs q u)
    | some (q', u') => runGo cs q' u' (T + 1) fuel

/-- `haltsBy w q t = some (T, u)`: the run of text `w` from queue `q` halts in round `T ≤ t`
having deleted `u` cells in all -/
def haltsBy (w : List Bool) (q : List Cell) (t : ℕ) : Option (ℕ × ℕ) := runGo (parse w) q 0 0 t

/-- binary numeral, highest digit first -/
def text (x : ℕ) : List Bool := (Nat.digits 2 x).reverse.map (· == 1)

def xRun (x t : ℕ) : Option (ℕ × ℕ) := haltsBy (text x) [Cell.tok] t
def finalRun (x s t : ℕ) : Option (ℕ × ℕ) :=
  haltsBy (text x) (Cell.spec :: List.replicate s Cell.tok) t

/-- the witnesses of row n: n < x < 2^n -/
def X (n : ℕ) : Finset ℕ := (Finset.range (2 ^ n)).filter (n < ·)

def S (t n : ℕ) : ℕ := ∑ x ∈ X n, ((xRun x t).map Prod.snd).getD 0
def Mprice (t n : ℕ) : ℕ := (X n).sup fun x => ((xRun x t).map Prod.fst).getD 0
def inp (t n : ℕ) : ℕ := if t = 1 then 1 else S t n
def acts (n t : ℕ) : Prop := (finalRun n (inp t n) t).isSome

/-- the reference set -/
def A (p : ℕ × ℕ) : Prop :=
  2 ≤ p.1 ∧ ∃ t, 1 ≤ t ∧ acts p.1 t ∧ (∀ t', 1 ≤ t' → t' < t → ¬ acts p.1 t') ∧ Mprice t p.1 < p.2

end M22x18
