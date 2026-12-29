import IntermediateMachine.A3.Machine
/-! # A lambda term that computes `A₃`: the definitions. REVIEW THIS FILE FIRST.

The theorem is `A3.Term.term_computes_A₃`, at the end of `IntermediateMachine/A3/Term/Main.lean`:

```
termString.toList.length = 1010 ∧ ∃ t, IsCode termString t ∧ FreeBelow 0 t ∧
  ∀ n q : List Bool, HasWHNF (.app t (listTerm (input n q))) ↔ Nat.pair (rowNumber n) q.length ∈ A₃
```

This file contains every new definition used by this statement: lambda terms, weak head reduction, the binary code of
a term, the term itself and the coding of the input. The set `A₃` is defined in `A3/Machine.lean` and `A3/Rows.lean`.
There is no difficult proof here. -/
namespace A3.Term

/-- Lambda terms with de Bruijn indices; `var 0` is the variable of the nearest abstraction. -/
inductive Lam
  | var (i : ℕ)
  | lam (b : Lam)
  | app (f a : Lam)
  deriving DecidableEq, Repr

/-- Adds 1 to the free variables, that is, to the indices `≥ k`. -/
def Lam.lift (k : ℕ) : Lam → Lam
  | .var i => if i < k then .var i else .var (i + 1)
  | .lam b => .lam (b.lift (k + 1))
  | .app f a => .app (f.lift k) (a.lift k)

/-- `t.subst k a` replaces the variable `k` of `t` by `a`. The free variables above `k` are decreased by 1. -/
def Lam.subst : Lam → ℕ → Lam → Lam
  | .var i, k, a => if i < k then .var i else if i = k then a else .var (i - 1)
  | .lam b, k, a => .lam (b.subst (k + 1) (a.lift 0))
  | .app f c, k, a => .app (f.subst k a) (c.subst k a)

/-- One step of weak head reduction (call by name). -/
inductive HeadStep : Lam → Lam → Prop
  | beta (b a : Lam) : HeadStep (.app (.lam b) a) (b.subst 0 a)
  | app {f f' : Lam} (a : Lam) : HeadStep f f' → HeadStep (.app f a) (.app f' a)

/-- `M` has a weak head normal form: the reduction of `M` reaches an abstraction. -/
def HasWHNF (M : Lam) : Prop := ∃ b, Relation.ReflTransGen HeadStep M (.lam b)

/-! ### Binary code of terms
`00 M` is an abstraction, `01 M N` is an application, `1^(i+1) 0` is the variable `i`
(binary lambda calculus of J. Tromp). -/
/-- Counts the `1`s before the first `0`. Returns this number and the rest of the word. -/
def readOnes : List Bool → Option (ℕ × List Bool)
  | true :: s => (readOnes s).map fun p => (p.1 + 1, p.2)
  | false :: s => some (0, s)
  | [] => none
/-- Reads a term at the beginning of a word. Returns the term and the rest of the word.
The first argument is fuel: a bound on the depth of the recursion. -/
def parse : ℕ → List Bool → Option (Lam × List Bool)
  | f + 1, false :: false :: s => (parse f s).map fun p => (.lam p.1, p.2)
  | f + 1, false :: true :: s => (parse f s).bind fun p => (parse f p.2).map fun q => (.app p.1 q.1, q.2)
  | _ + 1, true :: s => (readOnes s).map fun p => (.var p.1, p.2)
  | _, _ => none
/-- The bits of a string: `true` for the character `1`, `false` for any other character. -/
def bits (s : String) : List Bool := s.toList.map (· == '1')
/-- The whole string `s` is the code of the term `t`, with nothing left over. -/
def IsCode (s : String) (t : Lam) : Prop := parse s.toList.length (bits s) = some (t, [])

/-- THE TERM, as a string of 1010 bits. It is the content of `leaderboard/programs/A3.blc`. -/
def termString : String :=
  "01000100010100000101011111000000000011000000101110010101011111111100000010101111111111111000000000000101111001111100000001000000111100000010001011111111000000001011111001011111111111111000000101100001100000011100111111111111111111010110111111111111111011001011001111111111111111111111100010000010000001010101111100101111111111110111111111100011111101101011100000010110000110000001110101101101111010010101111110011111111100000010111111111111100000000001110000001011111100000000101111111011111001011111111110110111100101111000001010011100000001011111110111111100110000101111111100001111111100111111110100101111111111101011111000000001011110010111111100000110110010111100101111111000001011010100111000000001100000010111001100001111110010110000110000001100000011000000001011010011111111001011111111111111110111001011111111111111110000111111100101111111111111111101111010110000110000001100011100101111110000111111100001111111000011110010111111111101101010011100110000011000000001011011101100001000110100001110011010"

/-! ### Inputs -/
/-- Booleans: `false` is `λx y. x`, `true` is `λx y. y`. -/
def boolTerm (b : Bool) : Lam := .lam (.lam (.var (if b then 0 else 1)))
/-- Lists: `[]` is `λx y. y`, and `h :: t` is `λz. z h t`. The elements are closed terms. -/
def listTerm : List Bool → Lam
  | [] => .lam (.lam (.var 0))
  | b :: l => .lam (.app (.app (.var 0) (boolTerm b)) (listTerm l))
/-- The input of the term: `1 b` for each bit `b` of `n`, from the last one to the first one, then `0`,
then the bits `q`. -/
def input (n q : List Bool) : List Bool := n.reverse.flatMap (fun b => [true, b]) ++ false :: q
/-- The row number of the word `n`: the number whose binary expansion is `1` followed by the bits of `n`.
The empty word gives row 1. -/
def rowNumber (n : List Bool) : ℕ := n.foldl (fun x b => 2 * x + b.toNat) 1

/-- `FreeBelow k t`: every free variable of `t` has an index `< k`. In particular `FreeBelow 0 t`
means that `t` is closed. -/
def FreeBelow : ℕ → Lam → Prop
  | k, .var i => i < k
  | k, .lam b => FreeBelow (k + 1) b
  | k, .app f a => FreeBelow k f ∧ FreeBelow k a
/-- `FreeBelow` is decidable. -/
instance decFreeBelow : ∀ k t, Decidable (FreeBelow k t)
  | k, .var i => inferInstanceAs (Decidable (i < k))
  | k, .lam b => decFreeBelow (k + 1) b
  | k, .app f a => @instDecidableAnd _ _ (decFreeBelow k f) (decFreeBelow k a)

example : input [true, false] [true] = [true, false, true, true, false, true] := rfl
example : rowNumber [] = 1 ∧ rowNumber [true, false] = 6 := ⟨rfl, rfl⟩
end A3.Term
