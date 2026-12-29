import IntermediateMachine.M16x12.Climb
import IntermediateMachine.M16x12.Infinite
/-! The fixed border of a bad run, stated on configurations. -/

namespace M16x12.F
open IntermediateMachine Mach

def dir (c : Cfg 16 11) : Int :=
  match M16x12.M c.1 c.2.2.1 with
  | some (_, true, _) => 1
  | some (_, false, _) => -1
  | none => 0
def cell (c : Cfg 16 11) (p x : Int) : Fin 12 :=
  if x < p then c.2.1.getD (p - 1 - x).toNat 0 else if x = p then c.2.2.1 else c.2.2.2.getD (x - p - 1).toNat 0
def pos (r : Nat → Cfg 16 11) : Nat → Int
  | 0 => 0
  | n + 1 => pos r n + dir (r n)
def tape (r : Nat → Cfg 16 11) (n : Nat) : Int → Fin 12 := cell (r n) (pos r n)
def FixedBorder (c : Cfg 16 11) (T0 : Nat) (p : Int) : Prop :=
  (∀ n, T0 ≤ n → tape (fun n => Mach.it M16x12.M n c) n p = 8 ∨ tape (fun n => Mach.it M16x12.M n c) n p = 10) ∧
  (∀ n, T0 ≤ n → M16x12.Overflowing (Mach.it M16x12.M n c) → pos (fun n => Mach.it M16x12.M n c) n = p)

theorem tape_head (r : Nat → Cfg 16 11) (n) : tape r n (pos r n) = (r n).2.2.1 := by unfold tape cell; simp

theorem pas_pos {r : ℕ → Cfg 16 11} (hr : ∀ n, step M (r n) = some (r (n + 1))) (n : ℕ) : StepAt (fun n => (r n).1) (pos r) (tape r) n := by
  have e := hr n
  have hs : pos r (n + 1) = pos r n + dir (r n) := rfl
  unfold step at e
  show ∃ y m, M (r n).1 (tape r n (pos r n)) = some (y, m, (r (n + 1)).1) ∧ _
  rw [tape_head]
  split at e
  · cases e
  · rename_i y p e1
    have e2 := (Option.some.inj e).symm
    have hd : dir (r n) = 1 := by unfold dir; rw [e1]
    refine ⟨y, true, by rw [e1, e2], fun x => ?_, by rw [hs, hd]; rfl⟩
    show cell (r (n + 1)) (pos r (n + 1)) x = _
    rw [hs, hd, e2]; exact ru_right _ _ _ _ _ _
  · rename_i y p e1
    have e2 := (Option.some.inj e).symm
    have hd : dir (r n) = -1 := by unfold dir; rw [e1]
    refine ⟨y, false, by rw [e1, e2], fun x => ?_, by rw [hs, hd]; rfl⟩
    show cell (r (n + 1)) (pos r (n + 1)) x = _
    rw [hs, hd, e2]; exact ru_left _ _ _ _ _ _

theorem finite_tape (r : Nat → Cfg 16 11) (n : ℕ) :
    ∃ a b, a < pos r n ∧ pos r n < b ∧ (∀ x, x < a → tape r n x = 0) ∧ ∀ x, b < x → tape r n x = 0 := by
  refine ⟨pos r n - 1 - (r n).2.1.length, pos r n + 1 + (r n).2.2.2.length, by omega, by omega, fun x hx => ?_, fun x hx => ?_⟩
  · unfold tape cell; rw [ite_eq_left (by omega), getD_out]; omega
  · unfold tape cell; rw [ite_eq_right (by omega), ite_eq_right (by omega), getD_out]; omega

theorem border_bad (c : Cfg 16 11) (hb : M16x12Over.Bad c) : ∃ T0 p, FixedBorder c T0 p ∧ ∀ n, T0 ≤ n →
    ((it M n c).1 = 14 → p ≤ pos (fun n => it M n c) n) ∧ ((it M n c).1 = 0 → p < pos (fun n => it M n c) n) := by
  have hr := (M16x12Over.bad_run hb).1
  obtain ⟨p, T0, h⟩ := fixed_border (pas_pos hr) (finite_tape _) (fun n => by
    obtain ⟨m, h1, h2, h3⟩ := hb.2.2.2 n
    exact ⟨m, h1, h2, by rw [tape_head]; exact h3⟩)
  exact ⟨T0, p, ⟨fun n hn => (h n hn).2.1, fun n hn hd => (h n hn).1 ⟨hd.1, by rw [tape_head]; exact hd.2⟩⟩, fun n hn => (h n hn).2.2⟩

theorem exists_fixedBorder (c : Cfg 16 11) (hb : M16x12Over.Bad c) : ∃ T0 p, FixedBorder c T0 p := by
  obtain ⟨T0, p, h, _⟩ := border_bad c hb; exact ⟨T0, p, h⟩
end M16x12.F
