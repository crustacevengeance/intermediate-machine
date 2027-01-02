import IntermediateMachine.Blocks.Transfer
import IntermediateMachine.M16x12.Table
/-! The 187-state, 2-symbol machine: each symbol of the 16 x 12 machine is coded by 4 cells.
The table and the certificates were written by a program; the checks below are done by the kernel of Lean.
The same table: `leaderboard/programs/machine_187x2.txt`. -/
namespace IntermediateMachine.M187x2
open Blocks

def tab : List (Option (Fin 2 × Bool × Fin 187)) := [
  some (0, true, 1), none,
  some (1, true, 2), some (1, true, 3),
  some (0, true, 179), none,
  none, some (0, true, 4),
  some (1, true, 0), none,
  some (0, true, 113), some (1, false, 6),
  some (1, true, 107), some (1, false, 7),
  some (0, false, 8), some (1, false, 9),
  some (0, false, 180), some (1, true, 181),
  some (0, false, 10), some (1, false, 11),
  some (0, false, 15), some (1, false, 186),
  some (1, false, 58), some (1, true, 12),
  some (0, false, 74), some (1, true, 35),
  none, some (1, false, 14),
  some (0, false, 101), some (1, false, 15),
  some (0, false, 7), none,
  some (0, false, 177), some (1, false, 174),
  some (0, false, 18), some (1, false, 174),
  some (0, false, 170), some (1, false, 175),
  some (0, false, 56), some (1, true, 141),
  some (0, true, 21), some (1, true, 21),
  some (0, true, 22), some (1, true, 23),
  some (0, true, 171), some (1, true, 172),
  some (0, true, 24), some (1, true, 25),
  some (0, false, 147), some (1, false, 168),
  some (0, true, 26), none,
  some (0, true, 27), some (1, true, 27),
  some (0, true, 28), some (1, true, 29),
  some (0, true, 32), some (1, true, 33),
  some (0, true, 30), some (1, true, 31),
  none, some (1, true, 26),
  none, some (1, false, 5),
  some (0, true, 36), none,
  some (1, true, 34), some (1, true, 26),
  some (1, false, 128), none,
  some (1, false, 7), some (0, false, 13),
  some (0, false, 19), some (1, true, 27),
  some (0, false, 38), some (1, false, 38),
  some (0, false, 39), some (1, false, 40),
  some (0, false, 49), some (1, false, 42),
  some (0, false, 41), some (1, false, 42),
  some (0, false, 44), some (1, false, 44),
  some (0, false, 43), some (1, false, 37),
  some (0, true, 56), some (1, false, 38),
  some (0, false, 38), some (1, false, 45),
  some (0, false, 46), some (1, false, 47),
  some (0, false, 167), some (1, false, 49),
  some (0, false, 48), some (1, false, 49),
  some (0, false, 50), none,
  some (0, false, 170), some (1, false, 170),
  some (1, true, 57), some (1, true, 5),
  some (0, true, 52), some (1, true, 52),
  some (0, true, 53), some (1, true, 54),
  some (0, true, 161), some (1, true, 162),
  some (0, true, 55), some (1, true, 164),
  some (0, true, 60), some (1, true, 51),
  some (1, false, 37), some (0, false, 57),
  some (1, true, 176), some (0, true, 58),
  some (0, true, 160), some (0, false, 173),
  some (1, true, 52), some (1, true, 52),
  some (1, false, 12), some (1, false, 12),
  some (0, false, 62), some (1, false, 62),
  some (0, false, 63), some (1, false, 64),
  some (0, false, 158), some (1, false, 66),
  some (0, false, 65), some (1, false, 66),
  some (0, false, 156), some (1, false, 157),
  some (0, false, 67), some (1, false, 61),
  some (0, true, 68), some (1, false, 62),
  some (0, true, 69), some (1, true, 69),
  some (0, true, 70), some (1, true, 70),
  some (0, true, 71), some (1, true, 71),
  some (0, true, 72), some (1, true, 68),
  some (0, true, 138), some (1, true, 73),
  some (0, false, 108), some (1, false, 74),
  some (1, false, 61), some (0, true, 99),
  some (0, true, 76), some (1, true, 77),
  some (0, true, 146), some (0, true, 147),
  some (0, true, 78), some (1, true, 79),
  some (0, true, 80), some (1, true, 81),
  none, some (1, true, 171),
  some (0, true, 145), none,
  some (0, true, 82), some (1, false, 100),
  some (0, true, 21), some (1, true, 85),
  some (0, false, 6), some (1, true, 84),
  some (0, true, 85), some (1, true, 86),
  some (0, true, 139), some (1, true, 79),
  some (0, true, 87), some (1, true, 88),
  some (0, true, 121), some (1, true, 122),
  none, some (1, true, 89),
  none, some (1, true, 90),
  some (0, true, 98), some (1, true, 98),
  some (0, true, 117), some (1, true, 118),
  some (0, true, 93), some (1, false, 94),
  some (0, true, 51), some (1, true, 90),
  none, some (1, false, 95),
  some (0, false, 96), some (1, false, 96),
  some (0, false, 97), some (1, false, 97),
  some (0, false, 98), some (1, false, 98),
  some (0, true, 91), some (1, true, 92),
  some (0, true, 100), some (1, true, 75),
  some (1, true, 137), some (0, true, 83),
  some (1, false, 168), some (1, false, 102),
  some (0, false, 103), none,
  some (0, false, 104), some (1, false, 104),
  some (0, false, 105), some (1, false, 105),
  some (0, false, 106), some (1, false, 106),
  some (0, false, 116), some (1, false, 116),
  some (0, true, 108), some (0, true, 182),
  some (0, true, 109), some (1, false, 37),
  some (0, true, 116), some (1, true, 116),
  some (0, true, 114), some (1, true, 115),
  some (0, true, 112), some (1, true, 113),
  some (0, false, 128), some (1, true, 109),
  some (0, true, 51), none,
  some (0, false, 83), some (1, false, 102),
  some (0, false, 65), some (1, false, 35),
  some (0, true, 110), some (1, true, 111),
  some (0, true, 120), some (1, true, 90),
  some (0, true, 119), none,
  some (0, true, 98), none,
  some (1, false, 163), some (1, true, 52),
  some (0, true, 125), some (1, true, 126),
  some (0, true, 123), some (1, true, 124),
  some (0, true, 98), some (1, true, 86),
  some (0, true, 86), some (1, true, 86),
  some (0, false, 112), some (1, true, 86),
  some (0, false, 127), some (1, true, 98),
  some (0, false, 65), some (1, false, 65),
  some (0, false, 129), some (1, false, 115),
  some (0, false, 130), none,
  some (0, false, 131), some (1, false, 132),
  some (0, false, 138), some (1, false, 134),
  some (0, false, 133), some (1, false, 134),
  some (0, false, 129), some (1, false, 136),
  some (0, false, 135), some (1, false, 129),
  some (0, true, 148), some (1, false, 130),
  some (0, true, 137), some (1, false, 95),
  some (1, false, 101), some (0, false, 129),
  some (0, true, 155), some (1, false, 94),
  some (0, true, 140), some (1, true, 141),
  some (0, true, 143), some (1, true, 144),
  some (0, true, 82), some (1, true, 142),
  some (0, true, 85), some (1, true, 85),
  some (0, false, 112), some (1, true, 85),
  some (0, false, 127), some (1, true, 21),
  none, some (1, true, 85),
  some (0, true, 150), some (1, true, 151),
  some (0, false, 170), some (1, true, 148),
  some (1, false, 129), some (0, true, 149),
  some (1, false, 127), some (1, false, 127),
  some (0, true, 154), some (0, true, 60),
  some (0, true, 152), some (1, true, 153),
  some (1, false, 40), some (1, true, 76),
  some (0, true, 76), some (1, true, 76),
  some (0, false, 112), some (1, true, 76),
  none, some (1, false, 40),
  some (0, false, 62), some (0, true, 5),
  some (0, false, 62), none,
  some (0, false, 159), some (1, false, 157),
  some (1, true, 99), some (0, true, 58),
  some (0, true, 59), none,
  some (0, true, 166), some (0, true, 165),
  some (0, false, 163), some (1, true, 51),
  some (1, false, 102), some (0, true, 164),
  some (0, true, 165), some (0, false, 56),
  some (0, true, 52), some (0, true, 52),
  some (0, false, 8), some (1, true, 52),
  some (0, true, 113), none,
  some (0, false, 169), some (1, false, 169),
  some (0, false, 173), some (1, false, 173),
  none, some (1, false, 45),
  some (1, true, 14), some (1, true, 20),
  some (0, true, 173), some (1, false, 168),
  some (0, false, 16), some (1, false, 17),
  some (0, false, 21), some (1, false, 21),
  some (1, true, 176), some (1, true, 174),
  some (1, true, 70), some (0, true, 185),
  some (0, false, 21), some (1, false, 178),
  some (0, true, 19), some (1, true, 174),
  some (0, false, 8), some (0, true, 0),
  some (0, false, 15), some (1, false, 184),
  some (1, false, 182), some (1, true, 101),
  some (0, true, 179), some (1, false, 183),
  some (1, false, 58), some (1, false, 21),
  some (0, false, 7), some (1, true, 185),
  some (1, true, 26), some (0, true, 186),
  some (0, true, 181), some (1, true, 107)]
/-- the machine: 187 states, 2 symbols -/
def N : TM 187 1 := fun q s => (tab[2 * q.val + s.val]?).getD none

def decTab : List (Fin 12) := [0, 8, 9, 10, 3, 11, 1, 7, 6, 8, 5, 10, 4, 11, 2, 7]
/-- value of a block, cell 0 = lowest digit -/
def val (w : List (Fin 2)) : ℕ := w.foldr (fun x acc => x.val + 2 * acc) 0
def dec (w : List (Fin 2)) : Fin 12 := decTab.getD (val w) 0
def encTab : List (List (Fin 2)) := [[0, 0, 0, 0], [0, 1, 1, 0], [0, 1, 1, 1], [0, 0, 1, 0], [0, 0, 1, 1], [0, 1, 0, 1], [0, 0, 0, 1], [1, 1, 1, 0], [1, 0, 0, 0], [0, 1, 0, 0], [1, 1, 0, 0], [1, 0, 1, 0]]
def enc (s : Fin 12) : List (Fin 2) := encTab.getD s.val []
def entTab : List (Option (Fin 187)) := [some 0, none, some 71, none, some 77, none, some 85, none, some 21, some 173, some 86, none, some 98, some 95, some 76, none, some 116, some 104, none, some 62, none, some 38, none, some 45, some 52, none, none, some 130, none, some 7, some 27, none]
def ent (q : Fin 16) (side : Bool) : Option (Fin 187) := (entTab[2 * q.val + (if side then 1 else 0)]?).getD none
def startTab : List (Fin 187 × Bool) := [(0, false), (71, false), (77, false), (85, false), (21, false), (86, false), (98, false), (76, false), (116, false), (62, true), (38, true), (45, true), (52, false), (130, true), (7, true), (27, false)]
def start (q : Fin 16) : Fin 187 × Bool := startTab.getD q.val (0, false)
def backTab : List (Option (Fin 16 × Bool)) := [some (0, false), none, none, none, none, none, none, some (14, true), none, none, none, none, none, none, none, none, none, none, none, none, none, some (4, false), none, none, none, none, none, some (15, false), none, none, none, none, none, none, none, none, none, none, some (10, true), none, none, none, none, none, none, some (11, true), none, none, none, none, none, none, some (12, false), none, none, none, none, none, none, none, none, none, some (9, true), none, none, none, none, none, none, none, none, some (1, false), none, none, none, none, some (7, false), some (2, false), none, none, none, none, none, none, none, some (3, false), some (5, false), none, none, none, none, none, none, none, none, some (6, true), none, none, some (6, false), none, none, none, none, none, some (8, true), none, none, none, none, none, none, none, none, none, none, none, some (8, false), none, none, none, none, none, none, none, none, none, none, none, none, none, some (13, true), none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some (4, true), none, none, none, none, none, none, none, none, none, none, none, none, none]
def back (z : Fin 187) : Option (Fin 16 × Bool) := backTab.getD z.val none
def certTab : List (ℕ × ℕ) := [(0, 0), (1, 1), (1, 2), (1, 2), (1, 3), (1, 1), (2, 0), (0, 0), (2, 2), (3, 2), (1, 1), (3, 1), (3, 2), (2, 1), (2, 0), (1, 0), (1, 2), (1, 2), (3, 1), (2, 2), (1, 3), (0, 0), (1, 1), (1, 1), (1, 2), (1, 2), (1, 3), (0, 0), (3, 1), (1, 1), (1, 2), (1, 2), (2, 2), (3, 2), (3, 3), (3, 0), (2, 3), (1, 0), (0, 0), (1, 2), (1, 2), (1, 1), (1, 1), (2, 0), (1, 0), (0, 0), (1, 2), (1, 2), (3, 1), (1, 1), (3, 0), (1, 3), (0, 0), (1, 1), (2, 1), (3, 1), (2, 1), (3, 0), (2, 1), (1, 3), (3, 2), (1, 0), (0, 0), (1, 2), (1, 2), (1, 1), (1, 1), (1, 0), (1, 1), (1, 2), (1, 3), (0, 0), (1, 1), (2, 3), (3, 0), (1, 3), (0, 0), (0, 0), (1, 1), (1, 1), (1, 2), (1, 2), (1, 3), (2, 1), (1, 3), (0, 0), (0, 0), (1, 1), (1, 1), (1, 2), (1, 3), (1, 1), (1, 1), (1, 2), (1, 0), (0, 0), (1, 1), (1, 0), (0, 0), (3, 1), (2, 0), (1, 2), (1, 1), (1, 0), (0, 0), (1, 1), (1, 0), (2, 1), (2, 2), (1, 3), (3, 0), (1, 1), (3, 3), (1, 2), (2, 2), (3, 1), (0, 0), (1, 2), (1, 2), (1, 3), (2, 3), (4, 1), (1, 2), (1, 3), (1, 3), (4, 2), (1, 3), (1, 2), (3, 2), (1, 0), (0, 0), (1, 2), (1, 2), (1, 1), (1, 1), (2, 0), (2, 0), (2, 0), (2, 0), (1, 1), (4, 1), (1, 2), (1, 3), (4, 2), (1, 3), (1, 3), (1, 1), (1, 1), (2, 0), (1, 3), (4, 1), (1, 2), (1, 3), (1, 3), (4, 2), (1, 3), (1, 0), (1, 0), (3, 1), (3, 0), (1, 2), (1, 2), (2, 2), (2, 1), (2, 2), (1, 3), (1, 3), (1, 1), (1, 1), (1, 0), (1, 0), (1, 2), (1, 2), (0, 0), (1, 0), (3, 0), (3, 1), (1, 1), (2, 0), (1, 3), (3, 1), (2, 0), (1, 2), (1, 1), (4, 0), (3, 2), (2, 0)]
def cert (z : Fin 187) : ℕ × ℕ := certTab.getD z.val (0, 0)

def code : Code 16 11 187 1 where
  B := 4
  F := 11
  dec := dec
  enc := enc
  ent := ent
  start := start
  back := back
  cert := cert
  R := 5
  haltC := (0, [], 2, [])

theorem dec_prim : Primrec dec := by
  have hv : Primrec val := (Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp ((Primrec.dom_finite fun x : Fin 2 => x.val).comp (Primrec.fst.comp Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))).to₂).of_eq fun w => rfl
  exact ((Primrec.list_getD 0).comp (Primrec.const decTab) hv).of_eq fun w => rfl

theorem check1_ok : check1 M16x12.M N 4 11 dec ent = true := by decide +kernel
theorem check2_ok : check2 N 4 11 back cert = true := by decide +kernel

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

/-- The halting problem of the 187-state, 2-symbol machine `N`, on all finite configurations, has intermediate
degree, provided the 16 x 12 machine does (`machine16x12_intermediate`). -/
theorem intermediate_of_16x12 (h : Intermediate (HaltSet M16x12.M)) : Intermediate (HaltSet N) :=
  intermediate_transfer valid h

end IntermediateMachine.M187x2
