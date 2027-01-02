import IntermediateMachine.Blocks.Transfer
import IntermediateMachine.M16x12.Table
/-! The 134-state, 3-symbol machine: each symbol of the 16 x 12 machine is coded by 3 cells.
The table and the certificates were written by a program; the checks below are done by the kernel of Lean.
The same table: `leaderboard/programs/machine_134x3.txt`. -/
namespace IntermediateMachine.M134x3
open Blocks

def tab : List (Option (Fin 3 × Bool × Fin 134)) := [
  some (0, true, 1), none, none,
  some (2, true, 2), none, some (2, true, 3),
  some (2, false, 4), some (1, true, 0), none,
  some (2, true, 0), none, none,
  some (0, false, 17), some (1, false, 17), some (2, false, 17),
  some (0, false, 6), some (2, false, 7), some (2, false, 8),
  some (0, false, 17), some (0, true, 133), some (2, false, 132),
  some (0, false, 131), some (0, false, 10), some (0, false, 131),
  some (0, false, 9), some (0, false, 10), some (2, false, 11),
  some (0, true, 18), some (0, false, 123), some (0, false, 123),
  none, some (0, false, 123), some (0, false, 123),
  some (0, false, 5), some (0, true, 79), some (0, true, 79),
  some (0, false, 123), some (1, false, 123), some (2, false, 123),
  some (0, false, 128), some (1, false, 129), some (2, false, 130),
  some (0, false, 12), some (1, false, 16), some (2, false, 126),
  some (0, false, 12), some (1, false, 16), some (2, false, 16),
  some (0, true, 17), some (1, false, 123), some (2, false, 123),
  some (0, false, 5), some (1, true, 18), some (2, true, 18),
  some (0, true, 73), some (1, true, 19), some (2, true, 19),
  some (0, true, 20), some (1, true, 20), some (2, true, 20),
  some (0, true, 123), some (1, true, 123), some (2, true, 123),
  some (0, true, 125), some (1, true, 127), some (2, true, 127),
  none, some (1, true, 21), some (2, true, 21),
  some (0, true, 21), some (1, true, 21), some (2, true, 21),
  some (2, false, 79), some (1, true, 21), some (2, true, 21),
  some (0, false, 4), some (1, false, 65), none,
  some (0, true, 21), none, some (0, false, 64),
  some (0, false, 28), some (1, false, 28), some (2, false, 28),
  some (0, false, 29), some (1, false, 30), some (2, false, 31),
  some (0, false, 34), some (1, false, 27), some (2, false, 35),
  some (0, false, 27), some (1, false, 32), some (2, false, 27),
  some (0, false, 27), some (1, false, 32), some (2, false, 33),
  some (0, true, 64), some (1, false, 28), some (2, false, 28),
  none, some (1, false, 28), some (2, false, 28),
  none, some (1, false, 36), some (2, false, 36),
  some (0, false, 28), some (1, false, 36), some (2, false, 36),
  some (0, false, 37), some (1, false, 38), some (2, false, 38),
  some (0, true, 39), some (1, false, 40), some (1, false, 41),
  some (0, false, 34), some (1, false, 34), some (2, false, 34),
  some (0, true, 75), some (1, true, 75), some (2, true, 75),
  some (0, false, 36), some (1, false, 36), some (2, false, 36),
  some (0, true, 42), none, none,
  some (0, true, 43), some (1, true, 43), some (2, true, 43),
  some (0, true, 44), some (1, true, 44), some (2, true, 44),
  some (0, true, 45), some (1, true, 42), some (2, true, 42),
  some (1, true, 46), some (1, true, 47), some (2, false, 27),
  none, some (1, true, 48), some (2, true, 49),
  some (0, true, 44), none, none,
  some (0, true, 119), none, none,
  some (0, true, 50), none, none,
  some (1, true, 51), some (1, true, 52), some (2, true, 53),
  none, some (1, true, 54), some (2, true, 114),
  some (0, true, 19), none, none,
  some (0, true, 54), some (1, true, 54), some (2, true, 19),
  some (0, true, 55), none, none,
  some (0, true, 56), some (1, true, 57), some (2, true, 53),
  some (0, false, 90), some (1, true, 54), some (2, true, 54),
  some (0, true, 19), some (1, false, 60), some (2, true, 19),
  some (0, false, 59), some (1, false, 59), some (2, false, 59),
  some (0, false, 60), some (1, false, 61), some (2, false, 61),
  some (0, false, 63), some (1, false, 58), some (2, false, 98),
  some (0, false, 58), some (1, false, 62), some (2, false, 58),
  some (0, true, 42), some (1, false, 59), some (2, false, 59),
  some (2, true, 64), some (0, true, 97), some (0, true, 97),
  some (1, true, 85), some (0, false, 27), some (1, false, 17),
  some (0, false, 83), none, some (2, false, 83),
  some (0, false, 87), some (1, false, 68), some (2, false, 88),
  some (0, false, 68), some (1, false, 69), some (2, false, 87),
  none, some (1, true, 70), some (2, true, 70),
  some (0, false, 83), some (1, true, 70), some (2, true, 70),
  some (0, true, 73), some (1, true, 71), some (2, true, 74),
  some (0, true, 87), some (1, true, 87), some (2, true, 87),
  some (0, false, 124), some (1, true, 83), some (2, true, 84),
  some (0, false, 10), some (1, true, 87), some (1, false, 4),
  some (0, true, 75), some (1, true, 87), some (2, true, 87),
  some (0, true, 76), some (1, true, 77), some (2, true, 77),
  some (0, true, 80), some (1, true, 81), some (2, true, 82),
  some (0, true, 78), some (1, true, 39), some (2, true, 39),
  some (0, false, 89), some (1, true, 75), some (2, true, 75),
  some (2, false, 27), none, some (0, false, 12),
  some (0, false, 4), some (1, true, 75), some (2, true, 75),
  some (0, false, 85), some (0, false, 89), some (0, false, 89),
  some (0, true, 75), some (0, false, 97), some (0, false, 97),
  some (0, false, 66), some (1, false, 67), some (2, false, 67),
  some (0, false, 85), some (1, false, 60), some (2, false, 60),
  some (1, false, 25), some (2, true, 39), some (0, false, 87),
  some (0, true, 87), none, none,
  some (0, true, 72), some (1, true, 70), some (2, true, 70),
  some (2, true, 89), some (1, true, 76), some (2, true, 76),
  some (2, false, 58), some (0, true, 39), some (0, true, 71),
  some (0, false, 91), none, some (2, false, 91),
  some (0, false, 92), some (1, false, 92), some (2, false, 92),
  some (0, false, 93), some (1, false, 94), some (2, false, 94),
  none, some (1, false, 96), some (2, false, 99),
  some (0, false, 91), some (1, false, 95), some (2, false, 96),
  some (0, true, 97), some (1, false, 92), some (2, false, 92),
  some (0, true, 98), some (1, false, 92), some (2, false, 92),
  some (2, true, 39), some (0, false, 91), some (0, true, 39),
  some (0, false, 59), none, some (2, true, 124),
  some (0, false, 92), some (1, false, 100), some (2, false, 100),
  some (0, false, 108), some (1, false, 101), some (2, false, 101),
  some (0, false, 102), some (1, true, 103), some (2, false, 102),
  some (0, true, 104), some (1, true, 105), some (2, true, 105),
  some (0, true, 102), some (1, true, 102), some (2, true, 102),
  some (1, true, 109), some (1, true, 107), some (2, true, 110),
  some (0, true, 106), some (1, true, 103), some (2, true, 107),
  some (0, true, 75), some (1, true, 102), some (2, true, 102),
  some (0, false, 108), some (1, true, 102), some (2, true, 102),
  some (0, false, 102), some (1, false, 112), some (2, false, 113),
  some (2, false, 25), none, none,
  some (0, true, 75), none, some (2, true, 102),
  some (0, true, 86), some (1, true, 103), some (2, false, 27),
  some (0, false, 100), some (1, true, 111), some (2, true, 111),
  some (0, true, 76), some (1, false, 100), some (2, false, 100),
  some (0, true, 115), none, none,
  some (0, true, 116), some (1, true, 117), some (2, true, 118),
  some (0, false, 90), some (1, true, 114), some (2, true, 114),
  some (0, true, 102), some (1, false, 60), some (2, true, 102),
  some (0, true, 114), some (1, true, 114), some (2, true, 102),
  some (0, true, 120), some (2, true, 121), some (2, true, 122),
  some (0, false, 90), some (1, true, 48), some (2, true, 48),
  some (1, false, 60), some (1, false, 60), some (1, false, 60),
  some (0, true, 48), some (1, true, 48), some (1, false, 111),
  some (0, false, 13), some (1, false, 14), some (2, false, 15),
  some (2, true, 111), some (0, false, 90), none,
  some (0, true, 24), some (1, true, 25), some (2, true, 26),
  some (2, true, 127), some (1, false, 123), some (2, false, 123),
  some (0, true, 22), some (1, true, 23), some (2, true, 22),
  some (0, true, 64), some (1, false, 36), some (2, false, 36),
  none, some (1, false, 123), some (2, false, 123),
  some (0, true, 0), some (1, true, 125), some (2, true, 125),
  some (0, false, 123), some (0, false, 123), some (0, false, 123),
  some (0, false, 5), some (2, true, 133), some (2, true, 133),
  some (2, false, 73), none, some (0, true, 130)]
/-- the machine: 134 states, 3 symbols -/
def N : TM 134 2 := fun q s => (tab[3 * q.val + s.val]?).getD none

def decTab : List (Fin 12) := [0, 8, 8, 7, 11, 11, 6, 10, 10, 1, 11, 11, 3, 11, 11, 5, 11, 11, 2, 11, 11, 4, 11, 11, 9, 11, 11]
/-- value of a block, cell 0 = lowest digit -/
def val (w : List (Fin 3)) : ℕ := w.foldr (fun x acc => x.val + 3 * acc) 0
def dec (w : List (Fin 3)) : Fin 12 := decTab.getD (val w) 0
def encTab : List (List (Fin 3)) := [[0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 1, 1], [0, 1, 2], [0, 2, 1], [0, 2, 0], [0, 1, 0], [1, 0, 0], [0, 2, 2], [1, 2, 0], [1, 1, 0]]
def enc (s : Fin 12) : List (Fin 3) := encTab.getD s.val []
def entTab : List (Option (Fin 134)) := [some 0, none, some 44, none, some 49, none, some 54, none, some 19, some 123, some 114, none, some 102, some 100, some 48, none, some 87, some 83, none, some 59, none, some 28, none, some 36, some 75, none, none, some 92, none, some 5, some 21, none]
def ent (q : Fin 16) (side : Bool) : Option (Fin 134) := (entTab[2 * q.val + (if side then 1 else 0)]?).getD none
def startTab : List (Fin 134 × Bool) := [(0, false), (44, false), (49, false), (54, false), (19, false), (114, false), (102, false), (48, false), (87, false), (59, true), (28, true), (36, true), (75, false), (92, true), (5, true), (21, false)]
def start (q : Fin 16) : Fin 134 × Bool := startTab.getD q.val (0, false)
def backTab : List (Option (Fin 16 × Bool)) := [some (0, false), none, none, none, none, some (14, true), none, none, none, none, none, none, none, none, none, none, none, none, none, some (4, false), none, some (15, false), none, none, none, none, none, none, some (10, true), none, none, none, none, none, none, none, some (11, true), none, none, none, none, none, none, none, some (1, false), none, none, none, some (7, false), some (2, false), none, none, none, none, some (3, false), none, none, none, none, some (9, true), none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some (12, false), none, none, none, none, none, none, none, some (8, true), none, none, none, some (8, false), none, none, none, none, some (13, true), none, none, none, none, none, none, none, some (6, true), none, some (6, false), none, none, none, none, none, none, none, none, none, none, none, some (5, false), none, none, none, none, none, none, none, none, some (4, true), none, none, none, none, none, none, none, none, none, none]
def back (z : Fin 134) : Option (Fin 16 × Bool) := backTab.getD z.val none
def certTab : List (ℕ × ℕ) := [(0, 0), (2, 1), (2, 2), (1, 2), (2, 1), (0, 0), (4, 0), (1, 1), (1, 1), (2, 0), (1, 0), (1, 0), (1, 0), (4, 1), (4, 1), (4, 1), (5, 0), (2, 0), (2, 1), (0, 0), (1, 1), (0, 0), (1, 2), (1, 2), (1, 2), (2, 2), (2, 2), (1, 0), (0, 0), (1, 1), (1, 1), (1, 1), (4, 0), (1, 0), (1, 0), (1, 0), (0, 0), (1, 1), (1, 1), (1, 2), (1, 0), (1, 0), (1, 1), (1, 2), (0, 0), (1, 1), (1, 2), (1, 2), (0, 0), (0, 0), (1, 1), (1, 2), (1, 0), (1, 2), (0, 0), (1, 1), (1, 2), (2, 2), (1, 0), (0, 0), (4, 1), (1, 1), (1, 0), (4, 0), (3, 0), (1, 0), (1, 1), (1, 1), (1, 0), (1, 0), (1, 1), (1, 2), (2, 1), (3, 1), (1, 2), (0, 0), (1, 1), (1, 1), (1, 2), (1, 1), (2, 2), (3, 1), (1, 2), (0, 0), (4, 2), (3, 0), (1, 2), (0, 0), (1, 0), (1, 1), (1, 1), (1, 0), (0, 0), (1, 1), (2, 1), (1, 0), (5, 0), (1, 1), (2, 0), (1, 0), (0, 0), (1, 1), (0, 0), (1, 2), (1, 1), (1, 1), (1, 2), (1, 2), (1, 1), (3, 0), (1, 2), (1, 1), (1, 0), (1, 0), (0, 0), (1, 1), (1, 2), (2, 2), (1, 2), (1, 1), (1, 2), (2, 2), (1, 2), (0, 0), (2, 0), (2, 1), (1, 0), (1, 1), (4, 0), (1, 0), (3, 0), (1, 0), (3, 0), (4, 0)]
def cert (z : Fin 134) : ℕ × ℕ := certTab.getD z.val (0, 0)

def code : Code 16 11 134 2 where
  B := 3
  F := 10
  dec := dec
  enc := enc
  ent := ent
  start := start
  back := back
  cert := cert
  R := 6
  haltC := (0, [], 2, [])

theorem dec_prim : Primrec dec := by
  have hv : Primrec val := (Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp ((Primrec.dom_finite fun x : Fin 3 => x.val).comp (Primrec.fst.comp Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.const 3) (Primrec.snd.comp Primrec.snd))).to₂).of_eq fun w => rfl
  exact ((Primrec.list_getD 0).comp (Primrec.const decTab) hv).of_eq fun w => rfl

theorem check1_ok : check1 M16x12.M N 3 10 dec ent = true := by decide +kernel
theorem check2_ok : check2 N 3 10 back cert = true := by decide +kernel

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

/-- The halting problem of the 134-state, 3-symbol machine `N`, on all finite configurations, has intermediate
degree, provided the 16 x 12 machine does (`machine16x12_intermediate`). -/
theorem intermediate_of_16x12 (h : Intermediate (HaltSet M16x12.M)) : Intermediate (HaltSet N) :=
  intermediate_transfer valid h

end IntermediateMachine.M134x3
