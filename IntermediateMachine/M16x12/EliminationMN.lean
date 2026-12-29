import IntermediateMachine.M16x12.Ghost
/-! A run that never enters state O is decided: first eliminations. -/

namespace M16x12
open IntermediateMachine Mach Elim

structure Bon (r : ℕ → Cfg 16 12) : Prop where
  run : Run G r
  nl : NoLoop r
  o : ∀ n, (r n).1 ≠ 14
  ma : ∀ n, ¬ ((r n).1 = 8 ∧ (r n).2.2.1 = 0 ∧ (r n).2.2.2 = [])
  inv : ∀ n, Inv (r n)

variable {r : ℕ → Cfg 16 12}

def A0 : Al 16 12 := fun q s => (G q s).isSome && !(decide (q = 14)) && !(decide (q = 12) && decide (s = 12))
theorem ev0 (B : Bon r) : Ev r A0 := by
  refine ⟨0, fun n _ => ?_⟩
  obtain ⟨y, m, h1, -⟩ := run_mv B.run n
  have h2 := (B.inv n).m
  unfold A0
  rw [h1]
  simp only [Option.isSome_some, B.o n, decide_false, Bool.not_false, Bool.and_self, Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
  by_cases h : (r n).2.2.1 = 12
  · exact .inl (h2 h)
  · exact .inr h

def w (l : List (Fin 13)) (x : Fin 13) : ℕ := if l.contains x then 1 else 0

def A1 : Al 16 12 := kill (killSt (kill (kill A0 [(12, 8), (9, 8)]) [(12, 0), (0, 0), (15, 7), (15, 9)]) 12)
  [(6, 6), (6, 8), (6, 12), (8, 10), (9, 12), (11, 0), (11, 8), (11, 12)]
theorem ev1 (B : Bon r) : Ev r A1 :=
  deadEnd B.run (status B.run B.nl (deadEnd B.run (weight B.run (ev0 B) (w [8]) _ (.inl rfl) (by decide +kernel)) _ (by decide +kernel)) 12
    (by decide +kernel) (by decide +kernel)) _ (by decide +kernel)

def ast (k : ℕ) (L : List (Fin 13)) : List (Fin 13) := List.replicate k 11 ++ 12 :: L

theorem step_of {n q L s R y m p} (hr : Run G r) (e : r n = (q, L, s, R)) (h : G q s = some (y, m, p)) : r (n + 1) = mv y m p L R := by
  obtain ⟨y', m', h1, h2⟩ := run_mv hr n
  rw [e] at h1 h2
  simp only [h, Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl, h1⟩ := h1
  rw [h2, h1]

theorem J_y (B : Bon r) {n0} (hA : ∀ n, n0 ≤ n → A1 (r n).1 (r n).2.2.1 = true) : ∀ k n L R, n0 ≤ n →
    r n = (9, (ast k L).tail, (ast k L).headD 0, R) → False := by
  intro k
  induction k with
  | zero =>
    intro n L R hn e
    have := hA n hn
    rw [e] at this
    exact absurd (show A1 9 12 = true from this) (by decide +kernel)
  | succ k ih =>
    intro n L R hn e
    exact ih (n + 1) L (11 :: R) (by omega) (step_of B.run e (show G 9 11 = some (11, false, 9) by decide +kernel))

theorem doom (B : Bon r) {n0} (hA : ∀ n, n0 ≤ n → A1 (r n).1 (r n).2.2.1 = true) : ∀ l n k L s R, n0 ≤ n → R.length ≤ l →
    r n = (8, ast k L, s, R) → False := by
  intro l
  induction l with
  | zero =>
    intro n k L s R hn hl e
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    have h1 := hA n hn
    rw [e] at h1
    have right : ∀ y, G 8 s = some (y, true, 8) → False := fun y h => by
      have := step_of B.run e h
      exact B.ma (n + 1) (by rw [this]; exact ⟨rfl, rfl, rfl⟩)
    have table : ∀ s, A1 8 s = true → (∃ y, G 8 s = some (y, true, 8)) ∨ (G 8 s = some (s, false, 8) ∧ s ≠ 0) ∨ G 8 s = some (s, false, 9) := by
      decide +kernel
    rcases table s h1 with ⟨y, h⟩ | ⟨h, hs⟩ | h
    · exact right y h
    · have e2 := step_of B.run e h
      cases k with
      | zero =>
        have := hA (n + 1) (by omega)
        rw [e2] at this
        exact absurd (show A1 8 12 = true from this) (by decide +kernel)
      | succ k =>
        have e3 := step_of B.run (show r (n + 1) = (8, ast k L, 11, [s]) from e2) (show G 8 11 = some (11, true, 8) by decide +kernel)
        exact B.nl n (n + 2) (by omega) (by rw [e, e3]; rfl)
    · have e2 := step_of B.run e h
      exact J_y B hA k (n + 1) L _ (by omega) e2
  | succ l ih =>
    intro n k L s R hn hl e
    have h1 := hA n hn
    rw [e] at h1
    have table : ∀ s, A1 8 s = true → G 8 s = some (12, true, 8) ∨ (s = 11 ∧ G 8 s = some (11, true, 8)) ∨
        (G 8 s = some (s, false, 8) ∧ s ≠ 0) ∨ G 8 s = some (s, false, 9) := by
      decide +kernel
    have hlt : R.tail.length ≤ l := by rw [List.length_tail]; omega
    rcases table s h1 with h | ⟨-, h⟩ | ⟨h, hs⟩ | h
    · exact ih (n + 1) 0 (ast k L) _ R.tail (by omega) hlt (step_of B.run e h)
    · exact ih (n + 1) (k + 1) L _ R.tail (by omega) hlt (step_of B.run e h)
    · have e2 := step_of B.run e h
      cases k with
      | zero =>
        have := hA (n + 1) (by omega)
        rw [e2] at this
        exact absurd (show A1 8 12 = true from this) (by decide +kernel)
      | succ k =>
        have e3 := step_of B.run (show r (n + 1) = (8, ast k L, 11, s :: R) from e2) (show G 8 11 = some (11, true, 8) by decide +kernel)
        exact B.nl n (n + 2) (by omega) (by rw [e, e3]; rfl)
    · have e2 := step_of B.run e h
      exact J_y B hA k (n + 1) L _ (by omega) e2

def A2 : Al 16 12 := kill A1 [(8, 0), (8, 6)]
theorem ev2 (B : Bon r) : Ev r A2 := by
  obtain ⟨n0, hA⟩ := ev1 B
  refine ⟨n0, fun n hn => ?_⟩
  have key : ∀ s, (s = 0 ∨ s = 6) → G 8 s = some (12, true, 8) := by decide +kernel
  have : ¬ ((r n).1 = 8 ∧ ((r n).2.2.1 = 0 ∨ (r n).2.2.1 = 6)) := by
    rintro ⟨h1, h2⟩
    have e : r n = (8, (r n).2.1, (r n).2.2.1, (r n).2.2.2) := by rw [← h1]
    exact doom B hA _ (n + 1) 0 _ _ _ (by omega) (le_refl _) (step_of B.run e (key _ h2))
  simp only [A2, kill, hA n hn, Bool.true_and]
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq]
  exact ⟨fun h => this ⟨h.1, .inl h.2⟩, fun h => this ⟨h.1, .inr h.2⟩⟩

theorem G60 : ∀ m p, G 6 0 ≠ some (0, m, p) := by decide +kernel
def A3 : Al 16 12 := kill A2 [(13, 10)]
theorem ev3 (B : Bon r) : Ev r A3 := by
  obtain ⟨n0, hA⟩ := ev2 B
  have hL := borderL B.run hA (by decide +kernel)
  obtain ⟨n1, h01, hb⟩ := blanks 10 B.run hA (by decide) hL (by decide +kernel)
  have key : ∀ l n L s x R, n1 ≤ n → L.length ≤ l → (x = 7 ∨ x = 10) → 10 ∈ x :: R → r n = (6, L, s, x :: R) → False := by
    intro l
    induction l with
    | zero =>
      intro n L s x R hn hl hx h10 e
      obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
      have h1 := hA n (by omega)
      rw [e] at h1
      have table : ∀ s, A2 6 s = true → s = 0 ∨ ((s = 7 ∨ s = 10) ∧ G 6 s = some (s, false, 6)) ∨ G 6 s = some (s, true, 6) := by decide +kernel
      have tx : ∀ x, (x = 7 ∨ x = 10) → G 6 x = some (x, false, 6) := by decide +kernel
      rcases table s h1 with rfl | ⟨hs, h⟩ | h
      · exact hb n hn (by rw [e]; exact ⟨rfl, h10, G60⟩)
      · exact hL n (by omega) s 6 (by rw [e]; exact h) (by rw [e])
      · have e2 := step_of B.run e h
        have e3 := step_of B.run (show r (n + 1) = (6, [s], x, R) from e2) (tx x hx)
        exact B.nl n (n + 2) (by omega) (by rw [e, e3]; rfl)
    | succ l ih =>
      intro n L s x R hn hl hx h10 e
      have h1 := hA n (by omega)
      rw [e] at h1
      have table : ∀ s, A2 6 s = true → s = 0 ∨ ((s = 7 ∨ s = 10) ∧ G 6 s = some (s, false, 6)) ∨ G 6 s = some (s, true, 6) := by decide +kernel
      have tx : ∀ x, (x = 7 ∨ x = 10) → G 6 x = some (x, false, 6) := by decide +kernel
      rcases table s h1 with rfl | ⟨hs, h⟩ | h
      · exact hb n hn (by rw [e]; exact ⟨rfl, h10, G60⟩)
      · exact ih (n + 1) L.tail _ s (x :: R) (by omega) (by rw [List.length_tail]; omega) hs (List.mem_cons_of_mem _ h10) (step_of B.run e h)
      · have e2 := step_of B.run e h
        have e3 := step_of B.run (show r (n + 1) = (6, s :: L, x, R) from e2) (tx x hx)
        exact B.nl n (n + 2) (by omega) (by rw [e, e3]; rfl)
  refine ⟨n1, fun n hn => ?_⟩
  have : ¬ ((r n).1 = 13 ∧ (r n).2.2.1 = 10) := by
    rintro ⟨h1, h2⟩
    have e : r n = (13, (r n).2.1, 10, (r n).2.2.2) := by rw [← h1, ← h2]
    exact key _ (n + 1) _ _ 10 _ (by omega) (le_refl _) (.inr rfl) (by simp)
      (step_of B.run e (show G 13 10 = some (10, false, 6) by decide +kernel))
  simp only [A3, kill, hA n (by omega), Bool.true_and]
  simpa [Prod.ext_iff, not_and_or, imp_iff_not_or] using this

end M16x12
