import Mathlib.Tactic
/-! # The machine and the set of the 1113-bit term `H0`: the definitions. REVIEW THIS FILE FIRST.

Programs are terms in `S`, `K` and `R`. They are run on a finite word of bits. Each reduction of `S` eats one bit and
ignores it; `R x y` eats one bit and becomes `x` (bit `false`) or `y` (bit `true`). There is no difficult proof here. -/
namespace H0

/-- Terms. -/
inductive Tm
  | S | K | R
  | app (t u : Tm)
  deriving Repr, DecidableEq

/-- State: the head term and the stack of its arguments (first argument first). -/
abbrev State := Tm × List Tm

/-- The possible micro-steps: none (the head lacks arguments), without bit, eating a bit, reading a bit. -/
inductive Act
  | stop
  | free (s : State)
  | tick (s : State)
  | read (s0 s1 : State)

def micro : State → Act
  | (.app t u, p) => .free (t, u :: p)
  | (.K, x :: _ :: p) => .free (x, p)
  | (.S, x :: y :: z :: p) => .tick (x, z :: .app y z :: p)
  | (.R, x :: y :: p) => .read (x, p) (y, p)
  | _ => .stop

/-- `Halts s w`: the run from `s` stops before it needs a bit after the end of `w`. -/
inductive Halts : State → List Bool → Prop
  | stop {s w} : micro s = .stop → Halts s w
  | free {s s' w} : micro s = .free s' → Halts s' w → Halts s w
  | tick {s s' b w} : micro s = .tick s' → Halts s' w → Halts s (b :: w)
  | read {s s0 s1 b w} : micro s = .read s0 s1 → Halts (cond b s1 s0) w → Halts s (b :: w)

/-- Reads a term at the beginning of a word: `1 t u` = application, `00` = S, `01` = K. Returns the term and the rest of
the word, or `none` if the word is too short (the first argument is fuel). -/
def readF : ℕ → List Bool → Option (Tm × List Bool)
  | f + 1, true :: w => (readF f w).bind fun a => (readF f a.2).map fun b => (.app a.1 b.1, b.2)
  | _ + 1, false :: b :: w => some (if b then .K else .S, w)
  | _, _ => none
def readTm (w : List Bool) : Option (Tm × List Bool) := readF w.length w

/-- The machine stops on `w`: `w` begins with the text of a term `t`, and `t R`, run on the rest of `w`, stops before
the end of `w`. -/
def E (w : List Bool) : Prop := ∃ a, readTm w = some a ∧ Halts (a.1, [.R]) a.2

open Classical in
/-- The number of words of length `n` that satisfy `P`. -/
noncomputable def cnt : ℕ → (List Bool → Prop) → ℕ
  | 0, P => if P [] then 1 else 0
  | n + 1, P => cnt n (fun v => P (false :: v)) + cnt n (fun v => P (true :: v))

/-- The number of words of length `t` on which the machine stops, but not within the first `m` bits. -/
noncomputable def late (m t : ℕ) : ℕ := cnt t fun v => E v ∧ ¬ E (v.take m)

/-- The word given to the machine: the program `p`, then `m` bits `0`, then `s` bits `1`. -/
def tape (p : List Bool) (m s : ℕ) : List Bool := p ++ (List.replicate m false ++ List.replicate s true)

/-- At stage `t` the program `p` may choose `m`: the measure of the programs that stop after stage `m`, seen at stage
`t`, is smaller than `4^-|p|`. -/
def Cheap (p : List Bool) (m t : ℕ) : Prop := late m t * 4 ^ p.length < 2 ^ t

open Classical in
/-- The number tried by the row `p` at stage `t`. The row waits until `p` stops on this number; then it chooses it if
this is cheap, and tries the next number otherwise. -/
noncomputable def tried (p : List Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if E (tape p (tried p t) (t - tried p t)) ∧ ¬ Cheap p (tried p t) t then tried p t + 1 else tried p t

/-- At stage `t`, the row `p` chooses the number `tried p t`. -/
def Chooses (p : List Bool) (t : ℕ) : Prop := E (tape p (tried p t) (t - tried p t)) ∧ Cheap p (tried p t) t

/-- THE SET: the pairs `(p, n)` such that the row `p` chooses a number smaller than `n`. -/
def D : Set (List Bool × ℕ) := {x | ∃ t, Chooses x.1 t ∧ tried x.1 t < x.2}

end H0
