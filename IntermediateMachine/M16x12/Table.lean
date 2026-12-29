import IntermediateMachine.Statement
/-! The table of the 16-state, 12-symbol machine.
Symbols: `_`=0, `0`=1, `1`=2, `a`=3, `b`=4, `c`=5, `f`=6, `g`=7, `i`=8, `j`=9, `#`=10, `*`=11.
States: A=0, B=1, ..., P=15. It is the same table as `leaderboard/programs/machine_16x12.txt`. -/

namespace M16x12
open IntermediateMachine
def tab : List (Option (Fin 12 × Bool × Fin 16)) := [
  some (9, false, 14), some (5, true, 0), none, none, none, none, some (9, true, 0), none, none, none, none, none,
  none, some (3, true, 7), some (4, true, 2), none, none, some (5, false, 10), some (6, false, 10), some (7, true, 1), some (8, true, 1), some (9, false, 10), some (10, true, 1), some (11, true, 1),
  none, some (3, true, 3), some (4, true, 5), none, none, some (5, true, 3), some (6, true, 3), some (7, true, 4), none, some (9, true, 4), none, none,
  some (0, false, 13), some (1, true, 3), some (2, true, 3), some (3, false, 9), some (4, true, 4), some (5, true, 3), some (6, true, 3), some (7, true, 4), none, some (9, true, 4), none, none,
  some (3, false, 8), some (1, false, 4), some (2, false, 4), some (3, true, 4), some (4, true, 4), some (11, true, 15), none, none, some (8, false, 11), some (9, true, 4), some (10, true, 15), some (11, false, 4),
  some (0, false, 13), some (1, true, 5), some (2, true, 5), some (3, false, 9), some (4, true, 6), some (5, true, 5), some (6, true, 5), some (7, true, 6), none, some (9, true, 6), none, none,
  some (4, false, 8), none, none, some (3, true, 6), some (4, true, 6), none, some (6, true, 12), some (7, false, 6), some (8, true, 12), some (9, true, 6), some (10, false, 6), some (11, true, 6),
  some (0, false, 13), some (1, true, 7), some (2, true, 7), some (5, false, 9), some (5, false, 9), some (5, true, 7), some (6, true, 7), some (5, false, 9), none, some (5, false, 10), none, none,
  some (8, true, 8), none, none, some (3, false, 8), some (4, false, 8), some (5, false, 9), some (8, true, 8), none, none, some (9, false, 9), some (10, true, 12), some (11, true, 8),
  some (11, false, 8), some (1, false, 9), some (2, false, 9), some (3, true, 1), some (4, true, 1), some (5, false, 9), some (6, false, 9), some (7, false, 9), some (6, true, 12), some (9, false, 9), none, some (11, false, 9),
  none, some (1, false, 10), some (2, false, 10), some (1, false, 10), some (2, false, 10), some (5, false, 10), some (6, false, 10), some (7, false, 10), some (8, false, 11), none, some (10, false, 11), some (11, false, 10),
  some (0, true, 12), none, none, none, none, none, some (7, true, 1), some (7, false, 11), some (8, true, 12), none, none, some (11, false, 11),
  some (0, false, 14), some (1, true, 12), some (2, true, 12), some (0, true, 12), some (0, true, 12), some (0, true, 12), some (6, true, 12), some (6, true, 12), some (10, false, 9), some (0, true, 12), some (10, true, 12), some (11, true, 12),
  none, some (1, false, 13), some (2, false, 13), some (1, false, 13), some (2, false, 13), some (6, false, 13), some (6, false, 13), none, none, none, some (10, false, 6), some (11, false, 13),
  some (0, false, 14), some (2, false, 4), some (1, false, 14), none, none, some (2, false, 4), some (6, false, 14), none, none, some (9, false, 14), some (8, true, 0), some (2, false, 4),
  some (9, false, 10), some (1, true, 15), some (2, true, 15), none, none, none, some (6, true, 15), some (7, false, 14), none, some (7, false, 14), none, some (11, true, 15)]
def M : TM 16 11 := fun q s => (tab[12 * q.val + s.val]?).getD none
/-- the statement proved in `M16x12/Main.lean` -/
def Statement16x12 : Prop := Intermediate (HaltSet M)

end M16x12
