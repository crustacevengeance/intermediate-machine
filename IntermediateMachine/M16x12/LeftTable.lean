/-! A copy of the table used by the positional model, with one equation per instruction. -/

namespace M16x12Left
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
def M : Fin 16 → Fin 12 → Option (Fin 12 × Bool × Fin 16) := fun q s => (tab[12 * q.val + s.val]?).getD none
@[simp] theorem M_0_0 : M 0 0 = some (9, false, 14) := rfl
@[simp] theorem M_0_1 : M 0 1 = some (5, true, 0) := rfl
@[simp] theorem M_0_2 : M 0 2 = none := rfl
@[simp] theorem M_0_3 : M 0 3 = none := rfl
@[simp] theorem M_0_4 : M 0 4 = none := rfl
@[simp] theorem M_0_5 : M 0 5 = none := rfl
@[simp] theorem M_0_6 : M 0 6 = some (9, true, 0) := rfl
@[simp] theorem M_0_7 : M 0 7 = none := rfl
@[simp] theorem M_0_8 : M 0 8 = none := rfl
@[simp] theorem M_0_9 : M 0 9 = none := rfl
@[simp] theorem M_0_10 : M 0 10 = none := rfl
@[simp] theorem M_0_11 : M 0 11 = none := rfl
@[simp] theorem M_1_0 : M 1 0 = none := rfl
@[simp] theorem M_1_1 : M 1 1 = some (3, true, 7) := rfl
@[simp] theorem M_1_2 : M 1 2 = some (4, true, 2) := rfl
@[simp] theorem M_1_3 : M 1 3 = none := rfl
@[simp] theorem M_1_4 : M 1 4 = none := rfl
@[simp] theorem M_1_5 : M 1 5 = some (5, false, 10) := rfl
@[simp] theorem M_1_6 : M 1 6 = some (6, false, 10) := rfl
@[simp] theorem M_1_7 : M 1 7 = some (7, true, 1) := rfl
@[simp] theorem M_1_8 : M 1 8 = some (8, true, 1) := rfl
@[simp] theorem M_1_9 : M 1 9 = some (9, false, 10) := rfl
@[simp] theorem M_1_10 : M 1 10 = some (10, true, 1) := rfl
@[simp] theorem M_1_11 : M 1 11 = some (11, true, 1) := rfl
@[simp] theorem M_2_0 : M 2 0 = none := rfl
@[simp] theorem M_2_1 : M 2 1 = some (3, true, 3) := rfl
@[simp] theorem M_2_2 : M 2 2 = some (4, true, 5) := rfl
@[simp] theorem M_2_3 : M 2 3 = none := rfl
@[simp] theorem M_2_4 : M 2 4 = none := rfl
@[simp] theorem M_2_5 : M 2 5 = some (5, true, 3) := rfl
@[simp] theorem M_2_6 : M 2 6 = some (6, true, 3) := rfl
@[simp] theorem M_2_7 : M 2 7 = some (7, true, 4) := rfl
@[simp] theorem M_2_8 : M 2 8 = none := rfl
@[simp] theorem M_2_9 : M 2 9 = some (9, true, 4) := rfl
@[simp] theorem M_2_10 : M 2 10 = none := rfl
@[simp] theorem M_2_11 : M 2 11 = none := rfl
@[simp] theorem M_3_0 : M 3 0 = some (0, false, 13) := rfl
@[simp] theorem M_3_1 : M 3 1 = some (1, true, 3) := rfl
@[simp] theorem M_3_2 : M 3 2 = some (2, true, 3) := rfl
@[simp] theorem M_3_3 : M 3 3 = some (3, false, 9) := rfl
@[simp] theorem M_3_4 : M 3 4 = some (4, true, 4) := rfl
@[simp] theorem M_3_5 : M 3 5 = some (5, true, 3) := rfl
@[simp] theorem M_3_6 : M 3 6 = some (6, true, 3) := rfl
@[simp] theorem M_3_7 : M 3 7 = some (7, true, 4) := rfl
@[simp] theorem M_3_8 : M 3 8 = none := rfl
@[simp] theorem M_3_9 : M 3 9 = some (9, true, 4) := rfl
@[simp] theorem M_3_10 : M 3 10 = none := rfl
@[simp] theorem M_3_11 : M 3 11 = none := rfl
@[simp] theorem M_4_0 : M 4 0 = some (3, false, 8) := rfl
@[simp] theorem M_4_1 : M 4 1 = some (1, false, 4) := rfl
@[simp] theorem M_4_2 : M 4 2 = some (2, false, 4) := rfl
@[simp] theorem M_4_3 : M 4 3 = some (3, true, 4) := rfl
@[simp] theorem M_4_4 : M 4 4 = some (4, true, 4) := rfl
@[simp] theorem M_4_5 : M 4 5 = some (11, true, 15) := rfl
@[simp] theorem M_4_6 : M 4 6 = none := rfl
@[simp] theorem M_4_7 : M 4 7 = none := rfl
@[simp] theorem M_4_8 : M 4 8 = some (8, false, 11) := rfl
@[simp] theorem M_4_9 : M 4 9 = some (9, true, 4) := rfl
@[simp] theorem M_4_10 : M 4 10 = some (10, true, 15) := rfl
@[simp] theorem M_4_11 : M 4 11 = some (11, false, 4) := rfl
@[simp] theorem M_5_0 : M 5 0 = some (0, false, 13) := rfl
@[simp] theorem M_5_1 : M 5 1 = some (1, true, 5) := rfl
@[simp] theorem M_5_2 : M 5 2 = some (2, true, 5) := rfl
@[simp] theorem M_5_3 : M 5 3 = some (3, false, 9) := rfl
@[simp] theorem M_5_4 : M 5 4 = some (4, true, 6) := rfl
@[simp] theorem M_5_5 : M 5 5 = some (5, true, 5) := rfl
@[simp] theorem M_5_6 : M 5 6 = some (6, true, 5) := rfl
@[simp] theorem M_5_7 : M 5 7 = some (7, true, 6) := rfl
@[simp] theorem M_5_8 : M 5 8 = none := rfl
@[simp] theorem M_5_9 : M 5 9 = some (9, true, 6) := rfl
@[simp] theorem M_5_10 : M 5 10 = none := rfl
@[simp] theorem M_5_11 : M 5 11 = none := rfl
@[simp] theorem M_6_0 : M 6 0 = some (4, false, 8) := rfl
@[simp] theorem M_6_1 : M 6 1 = none := rfl
@[simp] theorem M_6_2 : M 6 2 = none := rfl
@[simp] theorem M_6_3 : M 6 3 = some (3, true, 6) := rfl
@[simp] theorem M_6_4 : M 6 4 = some (4, true, 6) := rfl
@[simp] theorem M_6_5 : M 6 5 = none := rfl
@[simp] theorem M_6_6 : M 6 6 = some (6, true, 12) := rfl
@[simp] theorem M_6_7 : M 6 7 = some (7, false, 6) := rfl
@[simp] theorem M_6_8 : M 6 8 = some (8, true, 12) := rfl
@[simp] theorem M_6_9 : M 6 9 = some (9, true, 6) := rfl
@[simp] theorem M_6_10 : M 6 10 = some (10, false, 6) := rfl
@[simp] theorem M_6_11 : M 6 11 = some (11, true, 6) := rfl
@[simp] theorem M_7_0 : M 7 0 = some (0, false, 13) := rfl
@[simp] theorem M_7_1 : M 7 1 = some (1, true, 7) := rfl
@[simp] theorem M_7_2 : M 7 2 = some (2, true, 7) := rfl
@[simp] theorem M_7_3 : M 7 3 = some (5, false, 9) := rfl
@[simp] theorem M_7_4 : M 7 4 = some (5, false, 9) := rfl
@[simp] theorem M_7_5 : M 7 5 = some (5, true, 7) := rfl
@[simp] theorem M_7_6 : M 7 6 = some (6, true, 7) := rfl
@[simp] theorem M_7_7 : M 7 7 = some (5, false, 9) := rfl
@[simp] theorem M_7_8 : M 7 8 = none := rfl
@[simp] theorem M_7_9 : M 7 9 = some (5, false, 10) := rfl
@[simp] theorem M_7_10 : M 7 10 = none := rfl
@[simp] theorem M_7_11 : M 7 11 = none := rfl
@[simp] theorem M_8_0 : M 8 0 = some (8, true, 8) := rfl
@[simp] theorem M_8_1 : M 8 1 = none := rfl
@[simp] theorem M_8_2 : M 8 2 = none := rfl
@[simp] theorem M_8_3 : M 8 3 = some (3, false, 8) := rfl
@[simp] theorem M_8_4 : M 8 4 = some (4, false, 8) := rfl
@[simp] theorem M_8_5 : M 8 5 = some (5, false, 9) := rfl
@[simp] theorem M_8_6 : M 8 6 = some (8, true, 8) := rfl
@[simp] theorem M_8_7 : M 8 7 = none := rfl
@[simp] theorem M_8_8 : M 8 8 = none := rfl
@[simp] theorem M_8_9 : M 8 9 = some (9, false, 9) := rfl
@[simp] theorem M_8_10 : M 8 10 = some (10, true, 12) := rfl
@[simp] theorem M_8_11 : M 8 11 = some (11, true, 8) := rfl
@[simp] theorem M_9_0 : M 9 0 = some (11, false, 8) := rfl
@[simp] theorem M_9_1 : M 9 1 = some (1, false, 9) := rfl
@[simp] theorem M_9_2 : M 9 2 = some (2, false, 9) := rfl
@[simp] theorem M_9_3 : M 9 3 = some (3, true, 1) := rfl
@[simp] theorem M_9_4 : M 9 4 = some (4, true, 1) := rfl
@[simp] theorem M_9_5 : M 9 5 = some (5, false, 9) := rfl
@[simp] theorem M_9_6 : M 9 6 = some (6, false, 9) := rfl
@[simp] theorem M_9_7 : M 9 7 = some (7, false, 9) := rfl
@[simp] theorem M_9_8 : M 9 8 = some (6, true, 12) := rfl
@[simp] theorem M_9_9 : M 9 9 = some (9, false, 9) := rfl
@[simp] theorem M_9_10 : M 9 10 = none := rfl
@[simp] theorem M_9_11 : M 9 11 = some (11, false, 9) := rfl
@[simp] theorem M_10_0 : M 10 0 = none := rfl
@[simp] theorem M_10_1 : M 10 1 = some (1, false, 10) := rfl
@[simp] theorem M_10_2 : M 10 2 = some (2, false, 10) := rfl
@[simp] theorem M_10_3 : M 10 3 = some (1, false, 10) := rfl
@[simp] theorem M_10_4 : M 10 4 = some (2, false, 10) := rfl
@[simp] theorem M_10_5 : M 10 5 = some (5, false, 10) := rfl
@[simp] theorem M_10_6 : M 10 6 = some (6, false, 10) := rfl
@[simp] theorem M_10_7 : M 10 7 = some (7, false, 10) := rfl
@[simp] theorem M_10_8 : M 10 8 = some (8, false, 11) := rfl
@[simp] theorem M_10_9 : M 10 9 = none := rfl
@[simp] theorem M_10_10 : M 10 10 = some (10, false, 11) := rfl
@[simp] theorem M_10_11 : M 10 11 = some (11, false, 10) := rfl
@[simp] theorem M_11_0 : M 11 0 = some (0, true, 12) := rfl
@[simp] theorem M_11_1 : M 11 1 = none := rfl
@[simp] theorem M_11_2 : M 11 2 = none := rfl
@[simp] theorem M_11_3 : M 11 3 = none := rfl
@[simp] theorem M_11_4 : M 11 4 = none := rfl
@[simp] theorem M_11_5 : M 11 5 = none := rfl
@[simp] theorem M_11_6 : M 11 6 = some (7, true, 1) := rfl
@[simp] theorem M_11_7 : M 11 7 = some (7, false, 11) := rfl
@[simp] theorem M_11_8 : M 11 8 = some (8, true, 12) := rfl
@[simp] theorem M_11_9 : M 11 9 = none := rfl
@[simp] theorem M_11_10 : M 11 10 = none := rfl
@[simp] theorem M_11_11 : M 11 11 = some (11, false, 11) := rfl
@[simp] theorem M_12_0 : M 12 0 = some (0, false, 14) := rfl
@[simp] theorem M_12_1 : M 12 1 = some (1, true, 12) := rfl
@[simp] theorem M_12_2 : M 12 2 = some (2, true, 12) := rfl
@[simp] theorem M_12_3 : M 12 3 = some (0, true, 12) := rfl
@[simp] theorem M_12_4 : M 12 4 = some (0, true, 12) := rfl
@[simp] theorem M_12_5 : M 12 5 = some (0, true, 12) := rfl
@[simp] theorem M_12_6 : M 12 6 = some (6, true, 12) := rfl
@[simp] theorem M_12_7 : M 12 7 = some (6, true, 12) := rfl
@[simp] theorem M_12_8 : M 12 8 = some (10, false, 9) := rfl
@[simp] theorem M_12_9 : M 12 9 = some (0, true, 12) := rfl
@[simp] theorem M_12_10 : M 12 10 = some (10, true, 12) := rfl
@[simp] theorem M_12_11 : M 12 11 = some (11, true, 12) := rfl
@[simp] theorem M_13_0 : M 13 0 = none := rfl
@[simp] theorem M_13_1 : M 13 1 = some (1, false, 13) := rfl
@[simp] theorem M_13_2 : M 13 2 = some (2, false, 13) := rfl
@[simp] theorem M_13_3 : M 13 3 = some (1, false, 13) := rfl
@[simp] theorem M_13_4 : M 13 4 = some (2, false, 13) := rfl
@[simp] theorem M_13_5 : M 13 5 = some (6, false, 13) := rfl
@[simp] theorem M_13_6 : M 13 6 = some (6, false, 13) := rfl
@[simp] theorem M_13_7 : M 13 7 = none := rfl
@[simp] theorem M_13_8 : M 13 8 = none := rfl
@[simp] theorem M_13_9 : M 13 9 = none := rfl
@[simp] theorem M_13_10 : M 13 10 = some (10, false, 6) := rfl
@[simp] theorem M_13_11 : M 13 11 = some (11, false, 13) := rfl
@[simp] theorem M_14_0 : M 14 0 = some (0, false, 14) := rfl
@[simp] theorem M_14_1 : M 14 1 = some (2, false, 4) := rfl
@[simp] theorem M_14_2 : M 14 2 = some (1, false, 14) := rfl
@[simp] theorem M_14_3 : M 14 3 = none := rfl
@[simp] theorem M_14_4 : M 14 4 = none := rfl
@[simp] theorem M_14_5 : M 14 5 = some (2, false, 4) := rfl
@[simp] theorem M_14_6 : M 14 6 = some (6, false, 14) := rfl
@[simp] theorem M_14_7 : M 14 7 = none := rfl
@[simp] theorem M_14_8 : M 14 8 = none := rfl
@[simp] theorem M_14_9 : M 14 9 = some (9, false, 14) := rfl
@[simp] theorem M_14_10 : M 14 10 = some (8, true, 0) := rfl
@[simp] theorem M_14_11 : M 14 11 = some (2, false, 4) := rfl
@[simp] theorem M_15_0 : M 15 0 = some (9, false, 10) := rfl
@[simp] theorem M_15_1 : M 15 1 = some (1, true, 15) := rfl
@[simp] theorem M_15_2 : M 15 2 = some (2, true, 15) := rfl
@[simp] theorem M_15_3 : M 15 3 = none := rfl
@[simp] theorem M_15_4 : M 15 4 = none := rfl
@[simp] theorem M_15_5 : M 15 5 = none := rfl
@[simp] theorem M_15_6 : M 15 6 = some (6, true, 15) := rfl
@[simp] theorem M_15_7 : M 15 7 = some (7, false, 14) := rfl
@[simp] theorem M_15_8 : M 15 8 = none := rfl
@[simp] theorem M_15_9 : M 15 9 = some (7, false, 14) := rfl
@[simp] theorem M_15_10 : M 15 10 = none := rfl
@[simp] theorem M_15_11 : M 15 11 = some (11, true, 15) := rfl
end M16x12Left
