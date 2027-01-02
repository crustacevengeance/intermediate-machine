import IntermediateMachine
import Mathlib.Data.Fintype.Prod
/-! Run with `lake env lean Check.lean`.
1. Sanity check of the machine model: the 2-, 3- and 4-state busy beavers, from the blank tape, take 6, 21 and 107 steps
   (the usual count, which includes the transition into the halting state).
2. The 22 x 18 machine, run inside Lean on the input `(n, m) = (4, 4)` of `challenge/simulate.py`: it halts after 875752 steps.
3. The 20 x 18 machine with a periodic background, on the same input: 875297 steps.
4. The axioms used by the theorems. -/
open IntermediateMachine
def count {a b : ℕ} (M : TM a b) : ℕ → Cfg a b → ℕ → Option ℕ
  | 0, _, _ => none
  | f + 1, c, n => match step M c with | none => some n | some d => count M f d (n + 1)
def bb2 : TM 2 1 := fun q x => match q, x with
  | 0, 0 => some (1, true, 1) | 0, 1 => some (1, false, 1) | 1, 0 => some (1, false, 0) | 1, 1 => none
def bb3 : TM 3 1 := fun q x => match q, x with
  | 0, 0 => some (1, true, 1) | 0, 1 => none | 1, 0 => some (1, false, 1) | 1, 1 => some (0, true, 2)
  | 2, 0 => some (1, false, 2) | 2, 1 => some (1, false, 0)
def bb4 : TM 4 1 := fun q x => match q, x with
  | 0, 0 => some (1, true, 1) | 0, 1 => some (1, false, 1) | 1, 0 => some (1, false, 0) | 1, 1 => some (0, false, 2)
  | 2, 0 => none | 2, 1 => some (1, false, 3) | 3, 0 => some (1, true, 3) | 3, 1 => some (0, true, 0)
#eval (count bb2 200 (0, [], 0, []) 1, count bb3 200 (0, [], 0, []) 1, count bb4 200 (0, [], 0, []) 1)
/-- state N, tape `i * i^m # 0^n`, head on the first letter -/
def input (n m : ℕ) : Cfg 22 17 := (21, [], 6, 9 :: (List.replicate m 6 ++ 10 :: List.replicate n 1))
#eval count M22x18.M 1000000 (input 4 4) 0
def countP {a b : ℕ} (u v : List (Fin (b + 1))) (M : TM a b) : ℕ → Cfg a b → ℕ → Option ℕ
  | 0, _, _ => none
  | f + 1, c, n => match stepP u v M c with | none => some n | some d => countP u v M f d (n + 1)
/-- state O, tape `... _ i _ i * i^m E 0^n`, head on the first `0` -/
def inputP (n m : ℕ) : Cfg 20 17 := (9, 11 :: (List.replicate m 6 ++ [9, 6]), 1, List.replicate (n - 1) 1)
#eval countP [0, 6] [] M20x18.F 1000000 (inputP 4 4) 0
#print axioms IntermediateMachine.machine22x18_intermediate
#print axioms IntermediateMachine.machine16x12_intermediate
#print axioms IntermediateMachine.machine187x2_intermediate
#print axioms IntermediateMachine.machine134x3_intermediate
#print axioms IntermediateMachine.machine77x4_intermediate
#print axioms IntermediateMachine.machine189x2_unary_intermediate
#print axioms IntermediateMachine.machine172x2_words_intermediate
#print axioms IntermediateMachine.machine172_separate_blank_intermediate
#print axioms IntermediateMachine.machine20x18_periodic_intermediate
#print axioms IntermediateMachine.machine22x18_cycles
#print axioms IntermediateMachine.intermediate_machine
#print axioms IntermediateMachine.machine_of_ce
#print axioms ExplicitSet.A_intermediate
#print axioms A3.A₃_intermediate
#print axioms A3.Term.term_computes_A₃
#print axioms A3.Term.term_halting_intermediate
#print axioms M22x18.Term.term_computes_A
#print axioms A4.A₄_intermediate
#print axioms A4.Term.outcome_zeros
#print axioms A4.Term.term_halting_intermediate
#print axioms IntermediateMachine.machine22x18_periodic_left
#print axioms H0.Dnum_intermediate
#print axioms H0.Term.term_computes_D
#print axioms H0.Term.term_halting_intermediate
#print axioms H0.KT.Dnum_KTrivial_intermediate
