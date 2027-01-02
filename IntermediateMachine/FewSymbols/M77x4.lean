import IntermediateMachine.Blocks.Transfer
import IntermediateMachine.M16x12.Table
/-! The 77-state, 4-symbol machine: each symbol of the 16 x 12 machine is coded by 2 cells.
The table and the certificates were written by a program; the checks below are done by the kernel of Lean.
The same table: `leaderboard/programs/machine_77x4.txt`. -/
namespace IntermediateMachine.M77x4
open Blocks

def tab : List (Option (Fin 4 × Bool × Fin 77)) := [
  some (3, true, 1), some (3, true, 2), none, none,
  some (3, false, 3), some (3, true, 0), none, none,
  none, some (1, true, 0), none, some (1, true, 0),
  some (0, false, 4), some (1, false, 4), none, some (3, false, 4),
  some (0, false, 5), some (1, false, 6), some (2, false, 7), some (3, false, 8),
  some (0, false, 4), some (1, true, 1), none, none,
  some (0, false, 4), some (1, true, 76), some (1, true, 76), some (1, true, 76),
  none, some (1, true, 74), some (2, true, 75), some (3, false, 4),
  none, some (1, true, 75), some (2, true, 74), some (3, false, 4),
  some (0, false, 51), some (1, false, 10), some (2, false, 10), none,
  some (0, false, 11), some (1, false, 11), some (2, false, 11), some (3, false, 11),
  some (0, true, 67), some (1, false, 10), some (2, true, 68), some (3, true, 69),
  some (0, true, 13), some (1, true, 13), some (2, true, 13), some (3, true, 13),
  some (0, true, 14), some (1, true, 12), some (2, true, 14), some (3, true, 15),
  some (3, false, 75), some (1, true, 13), none, none,
  some (0, false, 3), none, some (0, false, 3), some (0, false, 3),
  some (0, false, 17), some (1, false, 18), some (2, false, 19), some (3, false, 19),
  none, some (1, false, 16), some (2, false, 20), some (3, false, 16),
  some (0, false, 16), some (1, false, 16), some (2, false, 16), some (3, false, 16),
  some (1, false, 16), some (1, false, 16), some (2, false, 20), none,
  some (0, false, 21), some (1, false, 22), none, none,
  some (0, true, 39), none, some (2, true, 39), some (3, false, 20),
  some (3, true, 74), none, some (2, false, 20), none,
  some (0, true, 24), some (0, true, 25), some (2, true, 26), some (3, true, 27),
  none, some (1, false, 18), none, none,
  some (2, true, 28), some (3, true, 29), some (2, true, 28), some (3, true, 29),
  some (0, true, 23), some (1, true, 23), some (2, true, 23), some (3, true, 23),
  some (0, true, 23), some (1, false, 18), some (2, false, 18), some (3, false, 18),
  some (0, true, 61), some (0, true, 62), none, some (3, true, 63),
  some (0, true, 30), some (1, true, 31), none, some (3, true, 32),
  some (0, false, 9), some (1, true, 29), some (1, false, 76), some (1, false, 76),
  some (0, true, 29), some (1, true, 29), some (2, true, 29), some (3, true, 29),
  some (1, false, 33), some (1, true, 29), some (1, false, 18), some (1, false, 18),
  some (0, false, 34), some (1, false, 34), some (2, false, 34), some (3, false, 34),
  some (0, false, 35), some (1, false, 33), some (2, false, 36), some (3, false, 36),
  some (2, true, 74), some (1, false, 34), some (0, true, 41), some (3, false, 34),
  some (0, true, 26), some (1, false, 34), none, some (3, false, 34),
  some (0, true, 38), some (1, true, 39), some (2, true, 40), some (0, true, 41),
  some (0, false, 3), some (1, true, 37), some (0, true, 37), some (0, true, 37),
  some (0, true, 37), some (1, true, 37), some (2, true, 37), some (3, true, 37),
  some (3, false, 33), some (1, true, 37), some (2, true, 37), some (3, true, 37),
  some (1, true, 37), some (0, true, 37), some (0, true, 37), some (0, true, 37),
  some (0, false, 43), none, some (2, false, 43), none,
  some (0, false, 44), some (1, false, 45), some (2, false, 46), some (3, false, 46),
  some (2, true, 60), none, none, none,
  some (2, true, 75), none, some (2, true, 60), some (3, false, 34),
  some (0, false, 43), none, some (2, true, 39), some (3, false, 34),
  some (0, true, 48), none, some (2, true, 49), some (3, true, 50),
  some (0, false, 44), some (0, false, 44), some (2, false, 42), some (3, false, 42),
  none, some (1, true, 47), some (2, true, 37), some (3, true, 37),
  none, some (1, false, 33), some (2, false, 33), some (3, false, 33),
  some (0, false, 52), some (1, false, 53), some (2, false, 54), some (3, false, 54),
  none, some (1, false, 51), none, none,
  some (0, false, 51), some (1, false, 51), some (2, false, 51), some (0, false, 51),
  some (1, false, 51), some (1, false, 51), some (2, false, 55), none,
  some (0, false, 57), some (1, false, 57), some (2, false, 57), some (3, false, 57),
  some (2, false, 42), some (1, true, 37), some (2, true, 57), some (3, true, 57),
  some (0, true, 56), none, some (2, true, 58), some (3, true, 59),
  some (0, true, 37), some (1, true, 57), some (2, false, 60), some (3, false, 60),
  some (0, false, 60), none, some (2, true, 57), some (3, true, 57),
  some (0, true, 47), some (1, true, 47), some (2, false, 55), some (3, false, 55),
  none, some (1, true, 64), none, none,
  some (2, true, 70), some (3, true, 64), some (2, true, 70), some (3, true, 64),
  some (0, true, 11), some (1, true, 64), some (2, true, 11), some (3, true, 11),
  some (0, true, 65), some (1, true, 66), none, some (3, true, 63),
  some (0, false, 9), some (1, true, 64), some (2, true, 11), some (3, false, 33),
  some (0, true, 64), some (1, true, 64), some (2, true, 64), some (3, true, 64),
  some (3, false, 42), none, some (2, true, 11), some (3, true, 11),
  some (0, false, 19), some (1, false, 9), some (2, true, 13), some (3, true, 13),
  none, some (1, false, 76), some (2, true, 11), some (3, true, 11),
  some (0, true, 71), some (1, true, 72), none, some (3, true, 73),
  some (0, false, 9), some (1, true, 70), some (2, true, 57), some (3, false, 33),
  some (0, true, 70), some (1, true, 70), some (2, true, 70), some (3, true, 70),
  some (0, true, 57), some (1, true, 70), some (2, true, 57), some (3, true, 57),
  some (1, false, 42), some (0, true, 23), some (3, false, 3), some (0, true, 0),
  some (3, false, 16), some (0, true, 47), some (0, true, 0), some (2, false, 9),
  some (3, false, 34), some (2, false, 9), none, some (2, true, 12)]
/-- the machine: 77 states, 4 symbols -/
def N : TM 77 3 := fun q s => (tab[4 * q.val + s.val]?).getD none

def decTab : List (Fin 12) := [0, 2, 8, 7, 6, 1, 11, 5, 4, 2, 10, 9, 3, 1, 10, 9]
/-- value of a block, cell 0 = lowest digit -/
def val (w : List (Fin 4)) : ℕ := w.foldr (fun x acc => x.val + 4 * acc) 0
def dec (w : List (Fin 4)) : Fin 12 := decTab.getD (val w) 0
def encTab : List (List (Fin 4)) := [[0, 0], [1, 1], [1, 0], [0, 3], [0, 2], [3, 1], [0, 1], [3, 0], [2, 0], [3, 2], [2, 2], [2, 1]]
def enc (s : Fin 12) : List (Fin 4) := encTab.getD s.val []
def entTab : List (Option (Fin 77)) := [some 0, none, some 23, none, some 28, none, some 64, none, some 11, some 10, some 70, none, some 57, some 55, some 29, none, some 47, some 43, none, some 34, none, some 16, none, some 20, some 37, none, none, some 51, none, some 4, some 13, none]
def ent (q : Fin 16) (side : Bool) : Option (Fin 77) := (entTab[2 * q.val + (if side then 1 else 0)]?).getD none
def startTab : List (Fin 77 × Bool) := [(0, false), (23, false), (28, false), (64, false), (11, false), (70, false), (57, false), (29, false), (47, false), (34, true), (16, true), (20, true), (37, false), (51, true), (4, true), (13, false)]
def start (q : Fin 16) : Fin 77 × Bool := startTab.getD q.val (0, false)
def backTab : List (Option (Fin 16 × Bool)) := [some (0, false), none, none, none, some (14, true), none, none, none, none, none, some (4, true), some (4, false), none, some (15, false), none, none, some (10, true), none, none, none, some (11, true), none, none, some (1, false), none, none, none, none, some (2, false), some (7, false), none, none, none, none, some (9, true), none, none, some (12, false), none, none, none, none, none, some (8, true), none, none, none, some (8, false), none, none, none, some (13, true), none, none, none, some (6, true), none, some (6, false), none, none, none, none, none, none, some (3, false), none, none, none, none, none, some (5, false), none, none, none, none, none, none]
def back (z : Fin 77) : Option (Fin 16 × Bool) := backTab.getD z.val none
def certTab : List (ℕ × ℕ) := [(0, 0), (1, 1), (1, 1), (1, 0), (0, 0), (1, 0), (2, 0), (2, 0), (2, 0), (1, 0), (0, 0), (0, 0), (1, 1), (0, 0), (2, 1), (1, 1), (0, 0), (1, 0), (1, 0), (1, 0), (0, 0), (1, 0), (1, 0), (0, 0), (1, 1), (1, 1), (1, 1), (1, 1), (0, 0), (0, 0), (2, 1), (1, 1), (1, 1), (1, 0), (0, 0), (1, 0), (1, 0), (0, 0), (1, 1), (1, 1), (1, 1), (1, 1), (1, 0), (0, 0), (1, 0), (2, 0), (1, 0), (0, 0), (1, 1), (1, 1), (1, 1), (0, 0), (1, 0), (1, 0), (1, 0), (0, 0), (1, 1), (0, 0), (2, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (0, 0), (1, 1), (1, 1), (1, 1), (1, 1), (2, 1), (0, 0), (1, 1), (1, 1), (1, 1), (1, 1), (2, 0), (2, 0)]
def cert (z : Fin 77) : ℕ × ℕ := certTab.getD z.val (0, 0)

def code : Code 16 11 77 3 where
  B := 2
  F := 5
  dec := dec
  enc := enc
  ent := ent
  start := start
  back := back
  cert := cert
  R := 3
  haltC := (0, [], 2, [])

theorem dec_prim : Primrec dec := by
  have hv : Primrec val := (Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp ((Primrec.dom_finite fun x : Fin 4 => x.val).comp (Primrec.fst.comp Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.const 4) (Primrec.snd.comp Primrec.snd))).to₂).of_eq fun w => rfl
  exact ((Primrec.list_getD 0).comp (Primrec.const decTab) hv).of_eq fun w => rfl

theorem check1_ok : check1 M16x12.M N 2 5 dec ent = true := by decide +kernel
theorem check2_ok : check2 N 2 5 back cert = true := by decide +kernel

theorem valid : code.Valid M16x12.M N where
  hB := by decide
  h1 := check1_ok
  h2 := check2_ok
  hE := by decide +kernel
  hDE := by decide +kernel
  hE0 := by decide +kernel
  hstart := by decide +kernel
  hback := by decide +kernel
  hR := by decide +kernel
  hhalt := by decide +kernel
  hdec := dec_prim

/-- The halting problem of the 77-state, 4-symbol machine `N`, on all finite configurations, has intermediate
degree, provided the 16 x 12 machine does (`machine16x12_intermediate`). -/
theorem intermediate_of_16x12 (h : Intermediate (HaltSet M16x12.M)) : Intermediate (HaltSet N) :=
  intermediate_transfer valid h

end IntermediateMachine.M77x4
