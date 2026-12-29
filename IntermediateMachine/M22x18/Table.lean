import IntermediateMachine.Statement
/-! The 22 x 18 table, generated from challenge/machine_22x18.txt (`challenge/check_table.py` compares the two).
Symbols: _=0 0=1 1=2 a=3 b=4 p=5 i=6 f=7 g=8 *=9 #=10 E=11 h=12 c=13 x=14 y=15 j=16 s=17. States: R=0 S=1 C=2 B=3 M=4 X=5 G=6 D=7 Z=8 O=9 Q=10 J=11 T=12 H=13 V=14 I=15 Y=16 P=17 A=18 7=19 8=20 N=21. -/
namespace M22x18
open IntermediateMachine
def tab : List (Option (Fin 18 × Bool × Fin 22)) := [
  none, some (3, true, 7), some (4, true, 1), none, none, some (5, true, 0), none, none, some (8, true, 0), some (9, true, 0), some (10, true, 0), some (11, true, 0), some (12, false, 8), some (13, false, 8), none, none, some (16, false, 8), some (17, false, 8),  -- R
  some (14, true, 5), some (3, true, 2), some (4, true, 3), none, none, none, none, none, none, none, none, none, some (12, true, 2), some (13, true, 2), some (14, true, 1), some (15, true, 1), some (16, true, 1), some (17, true, 1),  -- S
  some (0, false, 13), some (1, true, 2), some (2, true, 2), none, none, none, none, none, none, none, none, none, some (12, true, 2), some (13, true, 2), some (14, false, 6), some (15, true, 1), some (16, true, 1), some (17, true, 1),  -- C
  some (0, false, 13), some (1, true, 3), some (2, true, 3), none, none, none, none, none, none, none, none, none, some (12, true, 3), some (13, true, 3), some (14, false, 6), some (15, true, 4), some (16, true, 4), some (17, true, 4),  -- B
  some (15, true, 5), some (1, false, 4), some (2, false, 4), some (5, true, 17), none, some (5, false, 4), none, none, none, none, some (10, true, 17), some (11, false, 8), none, none, some (14, true, 4), some (15, true, 4), some (16, true, 4), none,  -- M
  some (0, false, 6), none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none,  -- X
  none, some (1, false, 6), some (2, false, 6), some (3, true, 0), some (4, true, 0), some (5, false, 6), none, none, none, none, some (10, false, 8), none, some (12, false, 6), some (13, false, 6), some (14, false, 6), some (15, false, 6), some (16, false, 6), some (17, false, 6),  -- G
  some (0, false, 13), some (1, true, 7), some (2, true, 7), none, none, none, none, none, none, none, none, none, some (12, true, 7), some (13, true, 7), some (13, false, 6), some (13, false, 6), some (13, false, 8), some (13, false, 6),  -- D
  some (0, true, 9), some (1, false, 8), some (2, false, 8), some (1, false, 8), some (2, false, 8), some (5, false, 8), some (6, true, 9), some (8, true, 0), some (8, false, 8), some (9, false, 8), some (10, false, 8), some (11, false, 8), some (12, false, 8), some (13, false, 8), none, none, none, none,  -- Z
  some (16, true, 16), some (3, true, 9), none, none, none, none, none, some (7, true, 9), some (7, true, 9), some (9, true, 9), some (10, true, 10), some (10, false, 18), some (16, true, 9), none, none, none, none, none,  -- O
  some (0, false, 15), some (1, true, 10), some (2, true, 10), none, none, some (5, true, 10), none, none, none, none, none, none, some (12, true, 11), some (0, true, 12), some (0, true, 12), some (0, true, 12), some (0, true, 12), some (12, true, 12),  -- Q
  some (0, false, 15), none, none, none, none, none, none, none, none, none, none, none, some (12, true, 11), some (0, true, 12), some (0, true, 12), some (0, true, 12), some (0, true, 12), none,  -- J
  some (0, false, 15), none, none, none, none, none, none, none, none, none, none, none, none, some (0, true, 12), some (0, true, 12), some (0, true, 12), some (0, true, 12), none,  -- T
  none, some (1, false, 13), some (2, false, 13), some (1, false, 13), some (2, false, 13), some (5, false, 13), none, none, none, none, some (10, false, 14), none, some (12, false, 13), some (12, false, 13), none, none, none, none,  -- H
  none, none, none, none, none, none, some (6, true, 9), some (7, true, 9), some (8, false, 14), some (9, true, 14), some (10, false, 14), none, none, none, none, none, none, none,  -- V
  some (0, false, 15), some (2, false, 4), some (1, false, 15), some (2, false, 4), none, some (2, false, 4), none, none, none, none, some (11, true, 9), none, some (12, false, 15), none, none, none, some (16, false, 15), none,  -- I
  some (0, false, 15), none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none,  -- Y
  some (16, true, 5), some (1, true, 17), some (2, true, 17), none, none, some (5, true, 17), none, none, none, none, none, none, some (12, true, 17), none, none, none, some (17, false, 15), some (17, false, 15),  -- P
  some (9, false, 19), none, none, none, none, none, some (7, true, 9), some (7, false, 18), none, some (9, false, 18), none, none, none, none, none, none, none, none,  -- A
  some (6, false, 20), none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none,  -- 7
  some (0, true, 21), none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none,  -- 8
  none, none, none, none, none, none, some (6, true, 21), some (6, true, 21), none, some (9, true, 21), some (10, true, 10), none, none, none, none, none, none, none]  -- N
def M : TM 22 17 := fun q s => (tab[18 * q.val + s.val]?).getD none

/-- The halting problem of this 22 x 18 table, on all its configurations, is c.e. and of degree strictly between `0` and `0'`.
Proved as `IntermediateMachine.machine22x18_intermediate`. -/
def Statement22x18 : Prop := Intermediate (HaltSet M)
end M22x18
