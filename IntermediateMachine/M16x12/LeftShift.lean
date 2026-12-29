import IntermediateMachine.M16x12.LeftEnd
/-! Shifts in time and position of the previous theorem. -/

namespace M16x12Left

section
variable {q : Nat → Fin 16} {h : Nat → Int} {τ : Nat → Int → Fin 12}

theorem run_shift (R : Run q h τ) (T0 : Nat) (p : Int) :
    Run (fun n => q (n + T0)) (fun n => h (n + T0) - p) (fun n x => τ (n + T0) (x + p)) := by
  intro n
  obtain ⟨y, d, hM, hτ, hh⟩ := R (n + T0)
  refine ⟨y, d, ?_, ?_, ?_⟩
  · show M (q (n + T0)) (τ (n + T0) (h (n + T0) - p + p)) = some (y, d, q (n + 1 + T0))
    rw [Int.sub_add_cancel, Nat.add_right_comm]; exact hM
  · funext x
    show τ (n + 1 + T0) (x + p) = upd (fun x => τ (n + T0) (x + p)) (h (n + T0) - p) y x
    rw [Nat.add_right_comm, hτ]
    by_cases e : x = h (n + T0) - p
    · subst e; rw [upd_eq, Int.sub_add_cancel, upd_eq]
    · rw [upd_ne _ _ e, upd_ne _ _ (by omega)]
  · show h (n + 1 + T0) - p = _
    rw [Nat.add_right_comm, hh]; cases d <;> simp <;> omega

theorem noloop_shift (NL : NoLoop2 q h τ) (T0 : Nat) (p : Int) :
    NoLoop2 (fun n => q (n + T0)) (fun n => h (n + T0) - p) (fun n x => τ (n + T0) (x + p)) := by
  intro n h1 h2 h3 h4 h5
  simp only at h1 h2 h3 h4 h5
  rw [show n + 1 + T0 = n + T0 + 1 by omega] at h1
  rw [show n + 2 + T0 = n + T0 + 2 by omega] at h3 h4 h5
  refine NL (n + T0) (by omega) (by rw [show h (n + T0) + 1 = h (n + T0) - p + 1 + p by omega]; exact h2) h3 (by omega) ?_
  funext x
  have := congrFun h5 (x - p)
  simp only [Int.sub_add_cancel] at this
  exact this

theorem left_at (R : Run q h τ) (NL : NoLoop2 q h τ) (T0 : Nat) (p : Int)
    (hp : ∀ n, T0 ≤ n → τ n p = 8 ∨ τ n p = 10) (h0 : h T0 = p) (hz : ∀ x, x < p → isK (τ T0 x) = true)
    {lam : Int} (hlam : lam ≤ 0) (hs : ∀ x, x < p + lam → τ T0 x = 0) :
    ∃ m, ∀ n, m ≤ n → h n = p → q n = 14 → τ n p = 10 → Clean (fun x => τ n (x + p)) := by
  obtain ⟨m, hm⟩ := left_cj (run_shift R T0 p) (noloop_shift NL T0 p)
    (fun n => by simpa using hp (n + T0) (by omega)) hlam (by simp [h0])
    (fun x hx => by simpa using hz (x + p) (by omega)) (fun x hx => by simpa using hs (x + p) (by omega))
  refine ⟨m + T0, fun n hn e1 e2 e3 => ?_⟩
  have := hm (n - T0) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at this
  exact this (by simp [e1]) e2 (by simpa using e3)
end
end M16x12Left
