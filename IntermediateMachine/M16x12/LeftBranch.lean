import IntermediateMachine.M16x12.LeftCleanConfig
import IntermediateMachine.M16x12.LeftBridge
/-! The left side of a bad run is clean: the two cases put together. -/

namespace M16x12
open IntermediateMachine Mach

theorem dir_eq (c : Cfg 16 11) : F.dir c = M16x12Left.dir c := rfl
theorem pos_eq (r : ℕ → Cfg 16 11) : ∀ n, F.pos r n = M16x12Left.pos r n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => show F.pos r n + F.dir (r n) = M16x12Left.pos r n + M16x12Left.dir (r n); rw [ih, dir_eq]
theorem tape_eq (r : ℕ → Cfg 16 11) (n : ℕ) : F.tape r n = M16x12Left.tape r n := by
  show F.cell (r n) (F.pos r n) = M16x12Left.cell (r n) (M16x12Left.pos r n)
  rw [pos_eq]; rfl
theorem fixedBorder_G {c : Cfg 16 11} {T0 : ℕ} {p : ℤ} (h : F.FixedBorder c T0 p) : M16x12Left.FixedBorder c T0 p :=
  ⟨fun n hn => by rw [← tape_eq]; exact h.1 n hn, fun n hn hd => by rw [← pos_eq]; exact h.2 n hn hd⟩
theorem leftK_G {c : Cfg 16 11} {T1 : ℕ} {p : ℤ} (h : F.LeftK c T1 p) : M16x12Left.LeftK c T1 p :=
  ⟨by rw [← pos_eq]; exact h.1, fun x hx => by rw [← tape_eq]; exact h.2 x hx⟩

theorem leftSide (c : Cfg 16 11) (hb : M16x12Over.Bad c) :
    ∃ m, M16x12Over.Bad (it M m c) ∧ ∀ m', m ≤ m' → Overflowing (it M m' c) → M16x12Over.ma (it M m' c) = 0 := by
  obtain ⟨T0, T1, p, hA, hT, hB, _⟩ := F.left_bad c hb
  exact M16x12Left.left_of_AB c hb (fixedBorder_G hA) hT (leftK_G hB)
end M16x12
