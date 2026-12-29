import IntermediateMachine.M16x12.EliminationMN
import IntermediateMachine.M16x12.Raises
/-! A run that never enters state O is decided: remaining eliminations. -/

namespace M16x12
open IntermediateMachine Mach Elim
variable {r : ℕ → Cfg 16 12}

def A4 : Al 16 12 := kill (killSt (kill (killSt (kill (killSt (kill (kill (killSt A3 13) [(3, 0), (5, 0), (7, 0)]) [(11, 6)]) 11)
  [(4, 8), (4, 12), (10, 8), (10, 12), (10, 10)]) 10) [(1, 5), (1, 6), (1, 9), (7, 9), (15, 0)]) 15) [(4, 5), (4, 10)]
theorem ev4 (B : Bon r) : Ev r A4 := by
  have h1 := deadEnd B.run (status B.run B.nl (ev3 B) 13 (by decide +kernel) (by decide +kernel)) [(3, 0), (5, 0), (7, 0)] (by decide +kernel)
  have h2 := status B.run B.nl (weight B.run h1 (w [6]) [(11, 6)] (.inl rfl) (by decide +kernel)) 11 (by decide +kernel) (by decide +kernel)
  have h3 := status B.run B.nl (deadEnd B.run h2 [(4, 8), (4, 12), (10, 8), (10, 12), (10, 10)] (by decide +kernel)) 10 (by decide +kernel) (by decide +kernel)
  exact deadEnd B.run (status B.run B.nl (deadEnd B.run h3 [(1, 5), (1, 6), (1, 9), (7, 9), (15, 0)] (by decide +kernel)) 15
    (by decide +kernel) (by decide +kernel)) _ (by decide +kernel)

def A5 : Al 16 12 := killSt (killSt (killSt (killSt (killSt (killSt (killSt (kill (killSt (kill A4 [(1, 1), (1, 2), (2, 1), (2, 2)]) 1)
  [(9, 3), (9, 4)]) 0) 2) 3) 5) 7) 4) 6
theorem ev5 (B : Bon r) : Ev r A5 := by
  have h1 := status B.run B.nl (weight B.run (ev4 B) (w [1, 2]) [(1, 1), (1, 2), (2, 1), (2, 2)] (.inl rfl) (by decide +kernel)) 1
    (by decide +kernel) (by decide +kernel)
  have h2 := status B.run B.nl (deadEnd B.run h1 [(9, 3), (9, 4)] (by decide +kernel)) 0 (by decide +kernel) (by decide +kernel)
  have h3 := status B.run B.nl h2 2 (by decide +kernel) (by decide +kernel)
  have h4 := status B.run B.nl h3 3 (by decide +kernel) (by decide +kernel)
  have h5 := status B.run B.nl h4 5 (by decide +kernel) (by decide +kernel)
  have h6 := status B.run B.nl h5 7 (by decide +kernel) (by decide +kernel)
  have h7 := status B.run B.nl h6 4 (by decide +kernel) (by decide +kernel)
  exact status B.run B.nl h7 6 (by decide +kernel) (by decide +kernel)

theorem contra (B : Bon r) : False := by
  have h5 := ev5 B
  have hb : Confined G r := by
    obtain ⟨n0, hA⟩ := h5
    have h1 := borderL B.run hA (by decide +kernel)
    have h2 := borderR B.run hA (by decide +kernel)
    exact ⟨n0, fun n hn y m p h => ⟨by rintro rfl; exact h1 n hn _ _ h, by rintro rfl; exact h2 n hn _ _ h⟩⟩
  have h6 := status B.run B.nl (weight B.run h5 (w [0]) [(9, 0)] (.inr hb) (by decide +kernel)) 9 (by decide +kernel) (by decide +kernel)
  obtain ⟨n0, h7⟩ := status B.run B.nl (deadEnd B.run h6 [(8, 5), (8, 9)] (by decide +kernel)) 8 (by decide +kernel) (by decide +kernel)
  have := h7 n0 (le_refl _)
  revert this
  generalize (r n0).1 = q
  generalize (r n0).2.2.1 = s
  revert q s
  decide +kernel

theorem it_succ (n : ℕ) (c : Cfg 16 11) : it M (n + 1) c = (step M (it M n c)).getD (it M n c) := Function.iterate_succ_apply' _ _ _

theorem reachesO (c : Cfg 16 11) : ∃ m, Decide c m ∨ (it M m c).1 = 14 := by
  by_contra hc
  push Not at hc
  have hr : Run M (fun n => it M n c) := by
    intro n
    show step M (it M n c) = some (it M (n + 1) c)
    rw [it_succ]
    cases h : step M (it M n c) with
    | none => exact absurd (.inl h) (hc n).1
    | some d => rfl
  obtain ⟨g, h1, h2, h3⟩ := ghost hr
  have hs : ∀ n, (g n).1 = (it M n c).1 := fun n => by rw [← h3 n]; rfl
  have ho : ∀ n, (g n).1 ≠ 14 := fun n => by rw [hs]; exact (hc n).2
  refine contra (r := g) ⟨h1, fun i j hij e => ?_, ho, fun n h => ?_, fun n => ?_⟩
  · exact (hc j).1 (.inr (.inl ⟨i, hij, by rw [← h3 i, ← h3 j, e]⟩))
  · refine (hc n).1 (.inr (.inr ((drifts_iff _).2 (.inr ?_))))
    rw [← h3 n]
    refine ⟨h.1, ?_, ?_⟩
    · show dn (g n).2.2.1 = 0
      rw [h.2.1]; rfl
    · show ∀ x ∈ (g n).2.2.2.map dn, x = 0
      rw [h.2.2]; simp
  · induction n with
    | zero => rw [h2]; exact inv_uc _
    | succ n ih => exact inv_step (h1 n) ih (ho n) (ho (n + 1))

theorem pathO : ∀ l (c : Cfg 16 11), c.2.1.length ≤ l → c.1 = 14 → ∃ m, Decide c m ∨ Overflowing (it M m c) ∨ Rel (it M m c) := by
  have table : ∀ s, M 14 s = none ∨ (∃ y, M 14 s = some (y, false, 14)) ∨ s = 10 ∨ (s = 1 ∨ s = 5 ∨ s = 11) := by decide +kernel
  have go : ∀ c : Cfg 16 11, c.1 = 14 → (∃ m, Decide c m ∨ Overflowing (it M m c) ∨ Rel (it M m c)) ∨
      ∃ y, it M 1 c = (14, c.2.1.tail, c.2.1.headD 0, y :: c.2.2.2) := by
    intro c h
    rcases table c.2.2.1 with h1 | ⟨y, h1⟩ | h1 | h1
    · exact .inl ⟨0, .inl (.inl (by show step M c = none; unfold step; rw [h, h1]))⟩
    · refine .inr ⟨y, ?_⟩
      show (step M c).getD c = _
      unfold step; rw [h, h1]; rfl
    · exact .inl ⟨0, .inr (.inl ⟨h, h1⟩)⟩
    · exact .inl ⟨0, .inr (.inr ⟨h, h1⟩)⟩
  intro l
  induction l with
  | zero =>
    intro c hl h
    rcases go c h with h1 | ⟨y, h1⟩
    · exact h1
    · refine ⟨1, .inl (.inr (.inr ((drifts_iff _).2 (.inl ?_))))⟩
      rw [h1, List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)]
      exact ⟨rfl, rfl, by simp⟩
  | succ l ih =>
    intro c hl h
    rcases go c h with h1 | ⟨y, h1⟩
    · exact h1
    · obtain ⟨m, h2⟩ := ih (it M 1 c) (by rw [h1]; simp only [List.length_tail]; omega) (by rw [h1])
      refine ⟨m + 1, h2.imp decide_add ?_⟩
      rw [it_add]; exact id

theorem withoutO : NoO := by
  intro c
  obtain ⟨m, h | h⟩ := reachesO (it M 1 c)
  · exact ⟨m + 1, .inl (decide_add h)⟩
  · obtain ⟨k, h1⟩ := pathO _ _ (le_refl _) h
    rcases h1 with h1 | h1 | h1
    · exact ⟨k + m + 1, .inl (decide_add (decide_add h1))⟩
    · exact ⟨k + m + 1, .inr (.inl (by rw [it_add, it_add]; exact h1))⟩
    · exact ⟨k + m, .inr (.inr (by rw [it_add, it_add]; exact h1))⟩

theorem reachesA_of_finiteRaises (h : FiniteRaises) : ReachesA := reachesA_of withoutO h
end M16x12
