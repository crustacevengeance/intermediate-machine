import IntermediateMachine.M16x12.DigitMain
import IntermediateMachine.M16x12.LeftShift
/-! Shifted form of `DigitMain`. -/

namespace M16x12Digit
open M16x12Left

section
variable {q : Nat → Fin 16} {h : Nat → Int} {τ : Nat → Int → Fin 12}

theorem leftD_at (R : Run q h τ) (NL : NoLoop2 q h τ) (T0 : Nat) (p : Int)
    (hp : ∀ n, T0 ≤ n → τ n p = 8 ∨ τ n p = 10) (h0 : h T0 = p) (hz : ∀ x, x < p → isKD (τ T0 x) = true)
    {lam : Int} (hlam : lam ≤ 0) (hs : ∀ x, x < p + lam → τ T0 x = 0) :
    ∃ m, ∀ n, m ≤ n → h n = p → q n = 14 → τ n p = 10 → Clean (fun x => τ n (x + p)) := by
  obtain ⟨m, hm⟩ := leftD (run_shift R T0 p) (noloop_shift NL T0 p)
    (fun n => by simpa using hp (n + T0) (by omega)) hlam (by simp [h0])
    (fun x hx => by simpa using hz (x + p) (by omega)) (fun x hx => by simpa using hs (x + p) (by omega))
  refine ⟨m + T0, fun n hn e1 e2 e3 => ?_⟩
  have := hm (n - T0) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at this
  exact this (by simp [e1]) e2 (by simpa using e3)
end
end M16x12Digit
