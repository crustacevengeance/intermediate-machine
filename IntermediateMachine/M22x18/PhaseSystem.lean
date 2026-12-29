import IntermediateMachine.M22x18.SetA
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Vector.Basic
/-! COMMON STATEMENTS for lemma 3 (`DegreA`). No proof here.
`TexteOK`: a text simulates a phase system. `Univ`: every c.e. predicate is the halting behaviour of short texts. -/
namespace M22x18

/-! ### blocks -/
/-- appendant `A` written as commands, then one deletion; concatenated -/
def bloc (As : List (List Bool)) : List Bool := As.flatMap fun A => (A.flatMap fun x => [true, x]) ++ [false]

/-! ### phase systems. Letters = numbers `< r`, phases = numbers `< M` -/
structure PS where
  r : ℕ
  M : ℕ
  wt : ℕ → ℕ
  W : ℕ → ℕ → List ℕ
/-- read a letter `a` at phase `h`: append `W h a`, advance the phase by `wt a` -/
def PS.step (P : PS) : List ℕ × ℕ → List ℕ × ℕ
  | ([], h) => ([], h)
  | (a :: v, h) => (v ++ P.W h a, (h + P.wt a) % P.M)
/-- halting = empty word -/
def PS.Halts (P : PS) (v : List ℕ) (h : ℕ) : Prop := ∃ n, (P.step^[n] (v, h)).1 = []
structure PS.WF (P : PS) : Prop where
  M : 0 < P.M
  r : 2 ≤ P.r
  W : ∀ h < P.M, ∀ a < P.r, ∀ b ∈ P.W h a, b < P.r

/-! ### the text of a phase system: `M * (r + 2)` blocks -/
def PS.om (P : PS) (a : ℕ) : ℕ := if P.wt a % P.M = 0 then P.M else P.wt a % P.M
/-- code of a letter: length `(r+2) * om a`, a single 1, at position `a + 2` -/
def PS.code (P : PS) (a : ℕ) : List Bool :=
  List.replicate (a + 2) false ++ true :: List.replicate ((P.r + 2) * P.om a - (a + 3)) false
def PS.app (P : PS) (p : ℕ) : List Bool :=
  if p = 0 then P.code 0 else if p = 1 then P.code 1 else
  if p % (P.r + 2) < 2 then [] else (P.W (p / (P.r + 2)) (p % (P.r + 2) - 2)).flatMap P.code
def PS.txt (P : PS) : List Bool := bloc ((List.range (P.M * (P.r + 2))).map P.app)

/-- PART A -/
structure TexteOK (P : PS) : Prop where
  x : (∃ t, (haltsBy P.txt [Cell.tok] t).isSome) ↔ P.Halts [0] 0
  fin : ∀ s, 1 ≤ s → ((∃ t, (haltsBy P.txt (Cell.spec :: List.replicate s Cell.tok) t).isSome) ↔
    P.Halts (0 :: 1 :: List.replicate (s - 1) 0) 0)
  head : P.txt.head? = some true
  ge : P.r ≤ P.txt.length
  le : ∀ l, (∀ h < P.M, ∀ a < P.r, (P.W h a).length ≤ l) →
    P.txt.length ≤ P.M * (P.r + 2) * (1 + 2 * (l + 1) * ((P.r + 2) * P.M))
def PartieA : Prop := ∀ P : PS, P.WF → TexteOK P

/-- PART C: universality. `w true y` is for the X-runs, `w false y` for the final run. -/
def Univ : Prop := ∀ (k : ℕ) (R : List.Vector ℕ k × ℕ × ℕ → Prop), PrimrecPred R →
  ∃ (w : Bool → List.Vector ℕ k → List Bool) (C : ℕ), (∀ b, Primrec (w b)) ∧ (∀ b y, (w b y).head? = some true) ∧
    (∀ b y, y.toList.sum ≤ (w b y).length ∧ (w b y).length ≤ C * (y.toList.sum + 1) ^ 2) ∧
    (∀ y, (∃ t, (haltsBy (w true y) [Cell.tok] t).isSome) ↔ ∃ t, R (y, 1, t)) ∧
    (∀ y s, 1 ≤ s → ((∃ t, (haltsBy (w false y) (Cell.spec :: List.replicate s Cell.tok) t).isSome) ↔ ∃ t, R (y, s, t)))
end M22x18
