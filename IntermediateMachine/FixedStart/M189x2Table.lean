import IntermediateMachine.FixedStart.Words
/-! # A 189-state, 2-symbol machine with a fixed start state and inputs `1^N`

Obtained from the 206-state machine by merging states and freeing the entries that are never read. -/
namespace IntermediateMachine.M189x2
open Blocks FixedStart

def tab : List (Option (Fin 2 × Bool × Fin 189)) := [
  some (0, false, 1), some (1, true, 1),
  some (1, false, 2), some (0, true, 3),
  some (0, false, 4), some (0, false, 5),
  some (0, true, 6), some (1, true, 5),
  some (0, false, 0), some (1, false, 7),
  some (1, false, 8), some (1, true, 9),
  some (0, true, 9), some (0, true, 10),
  some (0, false, 11), some (1, false, 12),
  some (1, false, 1), some (0, true, 6),
  some (1, true, 13), some (1, true, 13),
  some (0, true, 14), some (0, true, 11),
  some (0, false, 2), some (0, true, 15),
  none, some (1, false, 2),
  some (0, true, 8), some (1, true, 8),
  some (0, true, 16), some (1, true, 16),
  some (0, false, 11), some (0, false, 11),
  some (0, true, 17), some (1, true, 17),
  some (0, false, 18), some (1, true, 10),
  some (0, false, 19), some (1, true, 20),
  some (0, false, 21), some (1, false, 22),
  some (1, false, 23), some (1, true, 24),
  some (0, false, 25), none,
  some (0, true, 26), some (1, true, 24),
  some (0, true, 27), some (1, false, 28),
  some (1, false, 29), some (0, true, 30),
  some (0, false, 16), some (1, false, 31),
  some (0, false, 32), some (1, false, 21),
  some (0, false, 18), some (0, true, 33),
  some (1, false, 34), some (1, false, 35),
  some (0, true, 36), some (1, true, 37),
  some (0, true, 20), some (0, true, 38),
  some (0, false, 39), some (1, false, 40),
  some (0, false, 41), some (1, false, 41),
  some (0, true, 42), none,
  some (0, true, 43), some (0, false, 44),
  some (0, true, 45), some (1, true, 46),
  some (1, false, 37), some (1, true, 47),
  none, some (1, false, 38),
  some (0, true, 48), some (1, false, 49),
  some (0, false, 21), some (1, false, 30),
  some (0, true, 23), some (1, true, 50),
  some (0, false, 51), some (1, false, 51),
  some (1, true, 52), some (1, true, 53),
  some (0, true, 54), some (1, true, 55),
  some (0, false, 56), some (1, false, 57),
  some (0, true, 58), some (1, true, 59),
  some (0, true, 60), some (1, true, 61),
  some (0, true, 62), some (1, true, 62),
  some (1, true, 51), some (1, true, 51),
  some (1, true, 63), some (0, true, 64),
  none, some (1, true, 65),
  some (0, true, 66), some (1, true, 43),
  some (0, true, 27), some (0, false, 67),
  none, some (0, true, 68),
  some (1, false, 69), some (1, true, 48),
  some (0, true, 70), none,
  some (0, false, 71), some (1, false, 72),
  some (0, false, 73), some (1, false, 72),
  some (1, true, 26), some (1, true, 74),
  some (0, true, 44), some (0, false, 22),
  some (0, false, 75), some (1, false, 76),
  some (0, true, 47), none,
  some (0, true, 77), some (1, true, 29),
  some (0, true, 38), some (0, true, 23),
  some (0, true, 78), some (1, false, 65),
  some (1, false, 25), some (0, false, 79),
  some (0, true, 80), some (1, true, 64),
  some (0, true, 81), none,
  some (1, true, 33), none,
  some (0, false, 82), some (1, true, 83),
  some (0, true, 84), some (1, true, 84),
  some (0, false, 35), some (1, false, 85),
  some (0, false, 35), some (1, false, 35),
  some (0, true, 86), some (1, false, 87),
  some (0, true, 35), some (1, false, 88),
  some (0, false, 89), some (1, false, 89),
  some (0, false, 76), some (1, false, 44),
  some (0, true, 67), some (1, true, 90),
  some (0, false, 91), some (1, false, 92),
  none, some (1, false, 26),
  some (0, false, 93), some (1, false, 94),
  some (0, false, 95), some (1, true, 62),
  some (0, true, 55), some (1, true, 96),
  some (0, true, 97), some (1, false, 98),
  some (0, true, 99), some (1, true, 100),
  some (0, true, 101), some (1, true, 28),
  some (0, false, 75), some (1, false, 102),
  some (1, true, 103), some (1, true, 46),
  some (0, true, 104), some (1, true, 105),
  none, some (1, true, 106),
  some (1, true, 107), some (1, true, 47),
  some (0, false, 108), some (1, false, 109),
  some (0, false, 110), some (1, false, 109),
  some (0, false, 49), some (1, true, 111),
  some (0, false, 112), some (1, true, 113),
  some (0, false, 102), some (1, false, 110),
  some (0, false, 114), some (1, false, 115),
  some (0, true, 116), some (1, true, 117),
  some (0, true, 118), some (1, true, 119),
  some (0, true, 120), some (1, true, 121),
  some (0, true, 122), some (1, true, 123),
  some (0, true, 124), some (1, true, 125),
  some (0, false, 126), some (1, false, 127),
  some (1, true, 128), some (0, true, 24),
  some (0, false, 129), some (1, true, 130),
  some (0, false, 98), some (1, true, 35),
  some (0, false, 131), some (1, false, 131),
  some (1, false, 132), some (0, false, 114),
  some (0, false, 133), some (1, true, 92),
  some (0, false, 134), some (1, false, 135),
  some (0, false, 136), some (1, false, 136),
  some (0, false, 137), some (1, false, 138),
  some (0, false, 139), some (1, false, 139),
  some (0, true, 140), some (1, true, 141),
  some (0, false, 142), none,
  some (0, true, 107), some (1, false, 143),
  some (0, true, 144), some (1, true, 145),
  some (0, true, 69), some (1, false, 82),
  some (0, false, 129), some (1, true, 146),
  some (0, false, 95), some (1, true, 97),
  some (0, true, 147), some (0, true, 148),
  some (0, false, 149), some (1, true, 70),
  some (0, false, 150), some (1, true, 70),
  some (0, true, 148), some (0, false, 49),
  some (0, true, 151), none,
  some (0, false, 152), some (1, false, 153),
  some (0, true, 153), some (1, false, 154),
  some (0, false, 154), some (1, false, 154),
  some (0, true, 155), some (1, true, 155),
  some (0, false, 96), some (1, false, 156),
  some (0, true, 152), some (1, true, 157),
  some (0, false, 154), some (1, false, 158),
  some (1, false, 64), some (1, false, 64),
  some (1, true, 116), some (0, true, 34),
  some (0, true, 159), some (1, false, 78),
  some (0, false, 78), some (1, false, 78),
  some (0, false, 78), some (0, true, 82),
  some (0, true, 74), some (1, true, 160),
  some (0, false, 161), some (1, true, 118),
  some (0, false, 32), some (1, false, 32),
  some (0, true, 162), some (0, true, 163),
  some (0, true, 101), some (1, true, 157),
  some (0, false, 138), some (1, false, 129),
  some (0, false, 164), some (1, false, 164),
  some (0, true, 165), some (1, true, 143),
  some (0, true, 166), none,
  some (0, true, 167), some (1, true, 168),
  some (0, false, 16), some (1, true, 84),
  some (0, true, 84), some (0, false, 123),
  some (1, false, 66), some (0, true, 123),
  some (1, false, 135), some (0, true, 94),
  none, some (1, false, 125),
  some (0, true, 88), some (1, true, 137),
  some (1, false, 131), some (0, true, 93),
  some (0, false, 86), some (1, false, 169),
  some (0, true, 170), some (1, true, 159),
  some (0, false, 171), some (1, false, 114),
  none, some (1, true, 58),
  some (0, false, 172), some (1, false, 173),
  some (0, true, 174), some (1, true, 174),
  some (0, true, 130), some (1, true, 130),
  some (0, true, 175), some (1, false, 82),
  some (0, true, 176), some (1, true, 177),
  some (0, false, 124), some (1, true, 178),
  some (0, false, 179), some (1, false, 117),
  some (1, false, 149), some (1, false, 172),
  some (0, true, 97), none,
  some (0, true, 98), some (1, true, 180),
  none, some (1, true, 69),
  some (0, false, 106), some (1, false, 102),
  some (0, true, 161), some (1, true, 181),
  some (0, true, 178), some (1, false, 142),
  some (0, false, 82), some (1, false, 75),
  some (0, false, 182), some (1, false, 75),
  some (0, true, 128), some (1, true, 128),
  none, some (1, false, 169),
  some (0, true, 183), some (0, true, 184),
  some (0, true, 185), some (1, true, 186),
  some (1, false, 114), some (0, true, 132),
  some (0, false, 97), some (1, false, 97),
  some (0, true, 83), some (1, true, 187),
  some (0, false, 106), some (1, false, 150),
  some (0, false, 188), none,
  some (0, false, 98), some (1, true, 140),
  some (1, false, 122), some (1, false, 122),
  some (1, false, 181), some (1, true, 140),
  some (0, false, 94), some (1, true, 140),
  some (0, true, 146), some (1, true, 146),
  some (1, true, 87), some (1, true, 117)]
def N : TM 189 1 := fun q s => (tab[2 * q.val + s.val]?).getD none
/-- the start state -/
def q0 : Fin 189 := 0

def entTab : List (Option (Fin 189)) := [some 33, none, some 155, none, some 141, none, some 130, none, some 35, some 44, some 146, none, some 97, some 143, some 140, none, some 51, some 139, none, some 78, none, some 154, none, some 158, some 84, none, none, some 142, none, some 25, some 62, none]
/-- entry states for the 16 x 12 machine, by state and side -/
def ent (q : Fin 16) (side : Bool) : Option (Fin 189) := entTab.getD (2 * q.val + side.toNat) none
theorem check1_ok : check1 M16x12.M N 4 21 M187x2.dec ent = true := by decide +kernel

/-- The preamble, block by block. States: 0 = U, 1 = S, 2 = T, 3 = V, 4 = start, 5 = state 14 of the 16 x 12 machine.
Symbols: 0 blank, 1 = `f`, 2 = `1`, 3 = `i`, 4 = `#`, 5 = `*`, 6 = `1111`, 7 = `1110`. -/
def P : TM 6 7 := fun q s =>
  match q.val, s.val with
  | 0, 0 => some (0, false, 5)
  | 0, 1 => some (1, true, 0)
  | 0, 2 => some (2, true, 0)
  | 0, 3 => some (0, false, 1)
  | 0, 4 => some (0, false, 1)
  | 0, 6 => some (1, false, 1)
  | 0, 7 => some (0, false, 1)
  | 1, 1 => some (1, false, 1)
  | 1, 2 => some (2, false, 1)
  | 1, 4 => some (3, true, 2)
  | 2, 1 => some (2, false, 3)
  | 2, 2 => some (4, true, 0)
  | 2, 6 => some (4, true, 0)
  | 3, 3 => some (2, false, 3)
  | 3, 5 => some (5, true, 2)
  | 4, 6 => some (5, true, 2)
  | _, _ => none
def encP (s : Fin 8) : List (Fin 2) :=
  [[0, 0, 0, 0], [0, 0, 0, 1], [0, 1, 1, 1], [1, 0, 0, 0], [1, 1, 0, 0], [1, 0, 1, 1], [1, 1, 1, 1], [1, 1, 1, 0]].getD s.val []
def entP (q : Fin 6) (side : Bool) : Option (Fin 189) :=
  match q.val, side with
  | 0, false => some 10
  | 1, true => some 4
  | 2, false => some 9
  | 3, true => some 5
  | 4, false => some 0
  | 5, true => some 25
  | _, _ => none

def okP (q : Fin 6) (side : Bool) (s : Fin 8) : Bool :=
  match entP q side, P q s with
  | some z, some (y, d, q') => match lrun N 4 21 z (encP s) (posN 4 side) with
    | .exit d' w' z' => d' == d && w' == encP y && entP q' (!d) == some z'
    | _ => false
  | _, _ => true
theorem okP_all : ∀ q side s, okP q side s = true := by decide +kernel

end IntermediateMachine.M189x2
