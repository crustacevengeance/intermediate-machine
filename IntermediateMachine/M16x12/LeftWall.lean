import IntermediateMachine.M16x12.LeftEnd
/-! Contact lemma: the case where a wall of another letter lies further left. -/

namespace M16x12Left

section
variable {q : Nat → Fin 16} {h : Nat → Int} {τ : Nat → Int → Fin 12}

theorem frozen (R : Run q h τ) {T0 : Nat} {w : Int} (hw : ∀ n, T0 ≤ n → w < h n) :
    ∀ k x, x ≤ w → τ (T0 + k) x = τ T0 x := by
  intro k x hx
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, unch R (by have := hw (T0 + k) (by omega); omega), ih]

def wallAt (τ : Nat → Int → Fin 12) (T0 : Nat) (w : Int) : Nat → Int → Fin 12 :=
  fun n x => if x < w then 0 else if x = w then 5 else τ (n + T0) x

theorem wall_hi {τ : Nat → Int → Fin 12} {T0 n} {w x : Int} (hx : w < x) : wallAt τ T0 w n x = τ (n + T0) x := by
  simp [wallAt, show ¬ x < w by omega, show x ≠ w by omega]

theorem run_wall (R : Run q h τ) {T0 : Nat} {w : Int} (hw : ∀ n, T0 ≤ n → w < h n) :
    Run (fun n => q (n + T0)) (fun n => h (n + T0)) (wallAt τ T0 w) := by
  intro n
  obtain ⟨y, d, hM, hτ, hh⟩ := R (n + T0)
  have hn := hw (n + T0) (by omega)
  refine ⟨y, d, ?_, ?_, ?_⟩
  · show M (q (n + T0)) (wallAt τ T0 w n (h (n + T0))) = some (y, d, q (n + 1 + T0))
    rw [wall_hi hn, Nat.add_right_comm]; exact hM
  · funext x
    by_cases hx : w < x
    · rw [wall_hi hx]
      show τ (n + 1 + T0) x = _
      rw [Nat.add_right_comm, hτ]
      by_cases e : x = h (n + T0)
      · subst e; rw [upd_eq, upd_eq]
      · rw [upd_ne _ _ e, upd_ne _ _ e, wall_hi hx]
    · rw [upd_ne _ _ (show x ≠ h (n + T0) by omega)]
      by_cases a : x < w
      · simp [wallAt, a]
      · simp [wallAt, a, show x = w by omega]
  · show h (n + 1 + T0) = _
    rw [Nat.add_right_comm, hh]

theorem noloop_wall (R : Run q h τ) (NL : NoLoop2 q h τ) {T0 : Nat} {w : Int} (hw : ∀ n, T0 ≤ n → w < h n) :
    NoLoop2 (fun n => q (n + T0)) (fun n => h (n + T0)) (wallAt τ T0 w) := by
  intro n h1 h2 h3 h4 h5
  simp only at h1 h2 h3 h4
  rw [show n + 1 + T0 = n + T0 + 1 by omega] at h1
  rw [show n + 2 + T0 = n + T0 + 2 by omega] at h3 h4
  have hn := hw (n + T0) (by omega)
  refine NL (n + T0) h1 (by have := h2; rw [wall_hi (show w < h (n + T0) + 1 by omega)] at this; exact this) h3 h4 ?_
  funext x
  by_cases hx : w < x
  · have := congrFun h5 x
    rw [wall_hi hx, wall_hi hx, show n + 2 + T0 = n + T0 + 2 by omega] at this; exact this
  · have a := frozen R hw (n + T0 + 2 - T0) x (by omega)
    have b := frozen R hw (n + T0 - T0) x (by omega)
    rw [Nat.add_sub_cancel' (by omega)] at a b
    rw [a, b]

theorem contact (R : Run q h τ) (NL : NoLoop2 q h τ) {T0 : Nat} (hp : ∀ n, T0 ≤ n → τ n 0 = 8 ∨ τ n 0 = 10)
    (h0 : h T0 = 0) {w : Int} (hw0 : w < 0) (hz : ∀ x, w < x → x < 0 → isK (τ T0 x) = true)
    (hw : ∀ n, T0 ≤ n → w < h n) :
    ∃ m, ∀ n, m ≤ n → ¬ (h n = 0 ∧ q n = 14 ∧ τ n 0 = 10) := by
  obtain ⟨m, hm⟩ := left_cj (run_wall R hw) (noloop_wall R NL hw)
    (fun n => by rw [wall_hi hw0]; exact hp (n + T0) (by omega)) (lam := w) (by omega) (by simpa using h0)
    (fun x hx => by
      simp only [wallAt]
      by_cases a : x < w
      · simp [a]; rfl
      · by_cases b : x = w
        · simp [a, b]; rfl
        · simp [a, b]; exact hz x (by omega) hx)
    (fun x hx => by simp [wallAt, hx])
  refine ⟨m + T0, fun n hn ⟨e1, e2, e3⟩ => ?_⟩
  obtain ⟨e, he, h1, h2⟩ := hm (n - T0) (by omega) (by rw [Nat.sub_add_cancel (by omega)]; exact e1)
    (by show q (n - T0 + T0) = 14; rw [Nat.sub_add_cancel (by omega)]; exact e2) (by rw [wall_hi hw0, Nat.sub_add_cancel (by omega)]; exact e3)
  by_cases a : e ≤ w
  · have := h1 w a hw0; simp [wallAt] at this; exact absurd this (by decide)
  · have := h2 w (by omega); simp [wallAt] at this
end
end M16x12Left
