import IntermediateMachine.M16x12.LeftClean
import IntermediateMachine.M16x12.BorderBridge
/-! `LeftClean` stated on configurations. -/

namespace M16x12.F
open IntermediateMachine Mach

def isK (s : Fin 12) : Bool := s == 0 || s == 5 || s == 6 || s == 7 || s == 8 || s == 9 || s == 11
def LeftK (c : Cfg 16 11) (T1 : Nat) (p : Int) : Prop :=
  pos (fun n => Mach.it M16x12.M n c) T1 = p ∧ ∀ x, x < p → isK (tape (fun n => Mach.it M16x12.M n c) T1 x) = true

theorem fo_isK : ∀ s : Fin 12, fo s = false → (s = 0 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 11) ∧ isK s = true := by decide +kernel

theorem left_bad (c : Cfg 16 11) (hb : M16x12Over.Bad c) : ∃ T0 T1 p, FixedBorder c T0 p ∧ T0 ≤ T1 ∧ LeftK c T1 p ∧
    ∀ x, x < p → fo (tape (fun n => Mach.it M16x12.M n c) T1 x) = false := by
  have hr := (M16x12Over.bad_run hb).1
  obtain ⟨T0, p, hB, hO⟩ := border_bad c hb
  have pp := pas_pos hr
  have g : Bd (fun n => (it M (n + T0) c).1) (fun n => pos (fun n => it M n c) (n + T0)) (fun n => tape (fun n => it M n c) (n + T0)) p := by
    refine ⟨fun n => ?_, fun n => hB.1 _ (by omega), fun n => (hO _ (by omega)).1, fun n => (hO _ (by omega)).2, fun n hn => ?_, fun n => ?_, fun n => finite_tape _ _⟩
    · have := pp (n + T0); unfold StepAt at *; beta_reduce; rw [show n + 1 + T0 = n + T0 + 1 by omega]; exact this
    · refine hB.2 (n + T0) (by omega) ⟨hn.1, ?_⟩
      have := hn.2; beta_reduce at this; rwa [tape_head] at this
    · obtain ⟨m, h1, h2, h3⟩ := hb.2.2.2 (n + T0)
      refine ⟨m - T0, by omega, ?_⟩
      unfold Ov; simp only [show m - T0 + T0 = m by omega]
      exact ⟨h2, by rw [tape_head]; exact h3⟩
  obtain ⟨n, h1, h2⟩ := left_clean g

  obtain ⟨m, m1, m2⟩ := g.i n
  obtain ⟨k, k1, k2, k3⟩ := least (P := fun k => pos (fun n => it M n c) (k + T0) = p) n ⟨m, m1, g.ov m m2⟩
  have key : ∀ d, n + d ≤ k → p ≤ pos (fun n => it M n c) (n + d + T0) ∧ ∀ x, x < p → tape (fun n => it M n c) (n + d + T0) x = tape (fun n => it M n c) (n + T0) x := by
    intro d
    induction d with
    | zero => exact fun _ => ⟨Int.le_of_lt h1, fun _ _ => rfl⟩
    | succ d ih =>
      intro hd
      obtain ⟨a1, a2⟩ := ih (by omega)
      have a3 := k3 (n + d) (by omega) (by omega)
      obtain ⟨y, m', _, ht, hh⟩ := pp (n + d + T0)
      rw [show n + (d + 1) + T0 = n + d + T0 + 1 by omega]
      refine ⟨?_, fun x hx => ?_⟩
      · rw [hh]; split <;> omega
      · rw [ht, ite_eq_right (by omega)]; exact a2 x hx
  have hk := (key (k - n) (by omega)).2
  rw [show n + (k - n) = k by omega] at hk
  have cl : ∀ x, x < p → fo (tape (fun n => it M n c) (k + T0) x) = false := fun x hx => by rw [hk x hx]; exact h2 x hx
  exact ⟨T0, k + T0, p, hB, by omega, ⟨k2, fun x hx => (fo_isK _ (cl x hx)).2⟩, cl⟩
end M16x12.F
