import IntermediateMachine.M16x12.Phase3
/-! After the first phase, state M turns the mark of the border into `#`; the end of the sweep. -/

namespace M16x12.F
open IntermediateMachine
variable {q : ℕ → Fin 16} {h : ℕ → ℤ} {t : ℕ → ℤ → Fin 12} {p : ℤ}

theorem runR (hp : ∀ n, StepAt q h t n) (q0 : Fin 16) (w : Fin 12 → Fin 12) (L : Fin 12 → Prop) (hM : ∀ s, L s → M q0 s = some (w s, true, q0)) :
    ∀ (d m : ℕ), q m = q0 → (∀ x, h m ≤ x → x < h m + d → L (t m x)) → q (m + d) = q0 ∧ h (m + d) = h m + d ∧
      (∀ x, h m ≤ x → x < h m + d → t (m + d) x = w (t m x)) ∧ (∀ x, x < h m ∨ h m + d ≤ x → t (m + d) x = t m x) ∧ ∀ j, m ≤ j → j < m + d → q j = q0 := by
  intro d
  induction d with
  | zero => intro m h1 _; exact ⟨h1, by simp, fun x x1 x2 => by omega, fun _ _ => rfl, fun j j1 j2 => by omega⟩
  | succ d ih =>
    intro m h1 h2
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih m h1 (fun x x1 x2 => h2 x x1 (by omega))
    obtain ⟨z, mv, e1, ht, hh⟩ := hp (m + d)
    have hl := h2 (h m + d) (by omega) (by omega)
    rw [i1, i2, i4 _ (.inr (Int.le_refl _)), hM _ hl] at e1
    obtain ⟨e2, rfl, e3⟩ : w (t m (h m + d)) = z ∧ true = mv ∧ q0 = q (m + d + 1) := by have := Option.some.inj e1; simpa only [Prod.mk.injEq] using this
    rw [ite_eq_left rfl] at hh
    rw [show m + (d + 1) = m + d + 1 by omega]
    refine ⟨e3.symm, by rw [hh, i2]; omega, fun x x1 x2 => ?_, fun x hx => ?_, fun j j1 j2 => ?_⟩
    · rw [ht]; by_cases k : x = h m + d
      · rw [ite_eq_left (by omega), ← e2, k]
      · rw [ite_eq_right (by omega)]; exact i3 x x1 (by omega)
    · rw [ht, ite_eq_right (by omega)]; exact i4 x (by omega)
    · by_cases k : j = m + d
      · rw [k]; exact i1
      · exact i5 j j1 (by omega)

theorem runJ (hp : ∀ n, StepAt q h t n) : ∀ (d m : ℕ), q m = 9 → (∀ x, h m - d < x → x ≤ h m → t m x = 6 ∨ t m x = 11) → q (m + d) = 9 ∧ h (m + d) = h m - d ∧ t (m + d) = t m ∧ ∀ j, m ≤ j → j < m + d → q j = 9 := by
  have tab : M 9 6 = some (6, false, 9) ∧ M 9 11 = some (11, false, 9) := by decide +kernel
  intro d
  induction d with
  | zero => intro m h1 _; exact ⟨h1, by simp, rfl, fun j j1 j2 => by omega⟩
  | succ d ih =>
    intro m h1 h2
    obtain ⟨i1, i2, i3, i4⟩ := ih m h1 (fun x x1 x2 => h2 x (by omega) x2)
    obtain ⟨z, mv, e1, ht, hh⟩ := hp (m + d)
    have : t m (h m - d) = z ∧ false = mv ∧ 9 = q (m + d + 1) := by
      rw [i1, i2, i3] at e1
      rcases h2 (h m - d) (by omega) (by omega) with k | k <;> rw [k] at e1 ⊢
      · rw [tab.1] at e1; have := Option.some.inj e1; simpa only [Prod.mk.injEq] using this
      · rw [tab.2] at e1; have := Option.some.inj e1; simpa only [Prod.mk.injEq] using this
    obtain ⟨e2, rfl, e3⟩ := this
    rw [ite_eq_right (by decide)] at hh
    rw [show m + (d + 1) = m + d + 1 by omega]
    refine ⟨e3.symm, by rw [hh, i2]; omega, funext fun x => ?_, fun j j1 j2 => ?_⟩
    · rw [ht, i3]; by_cases k : x = h (m + d)
      · rw [ite_eq_left k, ← e2, k, i2]
      · rw [ite_eq_right k]
    · by_cases k : j = m + d
      · rw [k]; exact i1
      · exact i4 j j1 (by omega)
def wM (s : Fin 12) : Fin 12 := if s = 7 then 6 else s
def wI (s : Fin 12) : Fin 12 := if s = 6 then 8 else s

theorem flip (hp : ∀ n, StepAt q h t n) {m : ℕ} (hq : q m = 12) (hm : h m ≤ p) (h8 : t m p = 8) (hg : ∀ x, h m ≤ x → x < p → gs (t m x)) :
    (t m (h m - 1) = 8 → ∃ m', m < m' ∧ q m' = 12 ∧ h m' = h m ∧ t m' p = 10 ∧ t m' (h m - 1) = 6 ∧ (∀ x, h m ≤ x → x < p → t m' x = wM (t m x)) ∧ (∀ x, x < h m - 1 ∨ p < x → t m' x = t m x) ∧ ∀ j, m ≤ j → j ≤ m' → q j ≠ 14) ∧
    (t m (h m - 1) = 0 → t m (h m - 2) = 0 → ∃ m', m < m' ∧ q m' = 12 ∧ h m' = p + 1 ∧ t m' p = 10 ∧ t m' (h m - 1) = 11 ∧ t m' (h m - 2) = 8 ∧ (∀ x, h m ≤ x → x < p → t m' x = wI (wM (t m x))) ∧
      (∀ x, x < h m - 2 ∨ p < x → t m' x = t m x) ∧ ∀ j, m ≤ j → j ≤ m' → q j ≠ 14) := by
  have tab : M 12 7 = some (6, true, 12) ∧ M 12 11 = some (11, true, 12) ∧ M 12 8 = some (10, false, 9) ∧ M 9 8 = some (6, true, 12) ∧ M 9 0 = some (11, false, 8) ∧ M 8 0 = some (8, true, 8) ∧
      M 8 6 = some (8, true, 8) ∧ M 8 11 = some (11, true, 8) ∧ M 8 10 = some (10, true, 12) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  obtain ⟨tb1, tb2, tb3, tb4, tb5, tb6, tb7, tb8, tb9⟩ := tab

  obtain ⟨a1, a2, a3, a4, a5⟩ := runR hp 12 wM gs (fun s hs => by rcases hs with rfl | rfl; exact tb1; exact tb2) (p - h m).toNat m hq (fun x x1 x2 => hg x x1 (by omega))
  generalize hu : m + (p - h m).toNat = u at *
  have a2 : h u = p := by omega
  obtain ⟨z, mv, e1, ht, hh⟩ := hp u
  rw [a1, a2, a4 p (.inr (by omega)), h8, tb3] at e1
  obtain ⟨rfl, rfl, e3⟩ : (10 : Fin 12) = z ∧ false = mv ∧ 9 = q (u + 1) := by have := Option.some.inj e1; simpa only [Prod.mk.injEq] using this
  rw [ite_eq_right (by decide), a2] at hh
  rw [a2] at ht
  have b0 : ∀ x, h m ≤ x → x < p → t (u + 1) x = wM (t m x) := fun x x1 x2 => by rw [ht, ite_eq_right (by omega)]; exact a3 x x1 (by omega)
  have b1 : ∀ x, x < h m ∨ p < x → t (u + 1) x = t m x := fun x hx => by rw [ht, ite_eq_right (by omega)]; exact a4 x (by omega)
  have bw : ∀ x, h m ≤ x → x < p → t (u + 1) x = 6 ∨ t (u + 1) x = 11 := fun x x1 x2 => by
    rw [b0 x x1 x2]; rcases hg x x1 x2 with k | k <;> rw [k]
    · exact .inl rfl
    · exact .inr rfl

  obtain ⟨c1, c2, c3, c4⟩ := runJ hp (p - h m).toNat (u + 1) e3.symm (fun x x1 x2 => bw x (by omega) (by omega))
  generalize hv : u + 1 + (p - h m).toNat = v at *
  have c2 : h v = h m - 1 := by omega
  have n12 : ∀ j, m ≤ j → j < u + 1 → q j ≠ 14 := fun j j1 j2 => by
    by_cases k : j = u
    · rw [k, a1]; decide
    · rw [a5 j j1 (by omega)]; decide
  have n9 : ∀ j, m ≤ j → j ≤ v → q j ≠ 14 := fun j j1 j2 => by
    by_cases k : j < u + 1
    · exact n12 j j1 k
    · by_cases k2 : j = v
      · rw [k2, c1]; decide
      · rw [c4 j (by omega) (by omega)]; decide
  obtain ⟨z, mv, f1, gt, gh⟩ := hp v
  rw [c1, c2, c3, b1 _ (.inl (by omega))] at f1
  rw [c2] at gt gh
  have tp : t (u + 1) p = 10 := by rw [ht, ite_eq_left rfl]
  constructor
  · intro hx
    rw [hx, tb4] at f1
    obtain ⟨rfl, rfl, f3⟩ : (6 : Fin 12) = z ∧ true = mv ∧ 12 = q (v + 1) := by have := Option.some.inj f1; simpa only [Prod.mk.injEq] using this
    rw [ite_eq_left rfl] at gh
    refine ⟨v + 1, by omega, f3.symm, by omega, by rw [gt, ite_eq_right (by omega), c3]; exact tp, by rw [gt, ite_eq_left rfl], fun x x1 x2 => by rw [gt, ite_eq_right (by omega), c3]; exact b0 x x1 x2,
      fun x hx => by rw [gt, ite_eq_right (by omega), c3]; exact b1 x (by omega), fun j j1 j2 => ?_⟩
    by_cases k : j = v + 1
    · rw [k, ← f3]; decide
    · exact n9 j j1 (by omega)
  · intro hx hx2
    rw [hx, tb5] at f1
    obtain ⟨rfl, rfl, f3⟩ : (11 : Fin 12) = z ∧ false = mv ∧ 8 = q (v + 1) := by have := Option.some.inj f1; simpa only [Prod.mk.injEq] using this
    rw [ite_eq_right (by decide)] at gh
    have t1 : ∀ x, x ≠ h m - 1 → t (v + 1) x = t (u + 1) x := fun x hx => by rw [gt, ite_eq_right hx, c3]

    obtain ⟨d1, d2, d3, d4, d5⟩ := runR hp 8 (fun s => if s = 0 then 8 else wI s) (fun s => s = 0 ∨ s = 6 ∨ s = 11) (fun s hs => by rcases hs with rfl | rfl | rfl; exact tb6; exact tb7; exact tb8)
      (p - (h m - 2)).toNat (v + 1) f3.symm (fun x x1 x2 => by
        by_cases k : x = h m - 1
        · right; right; rw [gt, ite_eq_left k]
        · by_cases k2 : x = h m - 2
          · left; rw [t1 x k, b1 x (.inl (by omega)), k2]; exact hx2
          · right; rw [t1 x k]; exact bw x (by omega) (by omega))
    generalize hr : v + 1 + (p - (h m - 2)).toNat = r at *
    have d2 : h r = p := by omega
    obtain ⟨z, mv, g1, kt, kh⟩ := hp r
    rw [d1, d2, d4 p (.inr (by omega)), t1 p (by omega), tp, tb9] at g1
    obtain ⟨rfl, rfl, g3⟩ : (10 : Fin 12) = z ∧ true = mv ∧ 12 = q (r + 1) := by have := Option.some.inj g1; simpa only [Prod.mk.injEq] using this
    rw [ite_eq_left rfl, d2] at kh
    rw [d2] at kt
    refine ⟨r + 1, by omega, g3.symm, kh, by rw [kt, ite_eq_left rfl], ?_, ?_, fun x x1 x2 => ?_, fun x hx => ?_, fun j j1 j2 => ?_⟩
    · rw [kt, ite_eq_right (by omega), d3 _ (by omega) (by omega), gt, ite_eq_left rfl]; rfl
    · rw [kt, ite_eq_right (by omega), d3 _ (by omega) (by omega), t1 _ (by omega), b1 _ (.inl (by omega)), hx2]; rfl
    · rw [kt, ite_eq_right (by omega), d3 _ (by omega) (by omega), t1 _ (by omega), ← b0 x x1 x2]
      rcases bw x x1 x2 with k | k <;> rw [k] <;> rfl
    · rw [kt, ite_eq_right (by omega), d4 _ (by omega), t1 _ (by omega)]; exact b1 x (by omega)
    · by_cases k : j = r + 1
      · rw [k, ← g3]; decide
      · by_cases k2 : j ≤ v
        · exact n9 j j1 k2
        · by_cases k3 : j = r
          · rw [k3, d1]; decide
          · rw [d5 j (by omega) (by omega)]; decide
end M16x12.F
