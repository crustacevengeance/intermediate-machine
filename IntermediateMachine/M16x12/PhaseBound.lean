import IntermediateMachine.M16x12.Phase0
/-! First phase of a sweep (continued). -/

namespace M16x12.F
open IntermediateMachine
variable {q : ℕ → Fin 16} {h : ℕ → ℤ} {t : ℕ → ℤ → Fin 12} {p : ℤ}

def Tag (p : ℤ) (τ : ℤ → ℕ) : Prop := τ = tau p ∨ ∃ y e, p + 1 < y ∧ y < e ∧ τ = tY p y e
theorem Tag.lt {τ : ℤ → ℕ} (h : Tag p τ) (x : ℤ) : τ x < 7 := by
  rcases h with rfl | ⟨y, e, _, _, rfl⟩
  · exact tau_lt7 x
  · exact tY_lt p y e x
theorem Tag.nx {τ : ℤ → ℕ} (h : Tag p τ) (x : ℤ) : (τ x, τ (x + 1)) ∈ hnx := by
  rcases h with rfl | ⟨y, e, h1, h2, rfl⟩
  · exact tau_nx7 x
  · exact tY_nx h1 h2 x
theorem Tag.z {τ : ℤ → ℕ} (h : Tag p τ) {x : ℤ} (hx : x < p) : τ x = 0 := by
  rcases h with rfl | ⟨y, e, h1, h2, rfl⟩
  · exact tau0 hx
  · rw [tYtau (by omega) (by omega)]; exact tau0 hx
theorem Tag.pp {τ : ℤ → ℕ} (h : Tag p τ) : τ p = 1 := by
  rcases h with rfl | ⟨y, e, h1, h2, rfl⟩
  · exact tau1 p
  · rw [tYtau (by omega) (by omega)]; exact tau1 p
theorem Tag.w {τ : ℤ → ℕ} (h : Tag p τ) {x : ℤ} (hx : p < x) : 2 ≤ τ x := by
  rcases h with rfl | ⟨y, e, h1, h2, rfl⟩
  · rw [tau2 hx]
  · rcases tY_or (e := e) (x := x) (show p < y by omega) with k | k
    · rw [k, tau2 hx]
    · exact k.2

theorem start7 {n0 n1 : ℕ} {b : ℤ} (T : SweepInfo q h t p n0 n1 b) : ∃ τ, Tag p τ ∧ ∃ cL cR, A7.Inv τ (q (n0 + 1)) (h (n0 + 1)) (t (n0 + 1)) cL cR := by
  have hr := T.g.ov n0 T.h0
  obtain ⟨y, m, e', ht, hh⟩ := T.g.p_ n0
  rw [T.h0.1, T.h0.2] at e'
  obtain ⟨rfl, rfl, e3⟩ : (8 : Fin 12) = y ∧ true = m ∧ 0 = q (n0 + 1) := by
    have := Option.some.inj e'; simpa only [Prod.mk.injEq] using this
  rw [ite_eq_left rfl, hr] at hh
  rw [hr] at ht
  have tp : t (n0 + 1) p = 8 := by rw [ht, ite_eq_left rfl]
  have tz0 : ∀ x, x ≠ p → t (n0 + 1) x = t n0 x := fun x hx => by rw [ht, ite_eq_right hx]
  obtain ⟨c, e, c1, c2, c3, c4, c5, c6⟩ := word1 T

  have key : ∀ (τ : ℤ → ℕ) (a : ℤ) (c0 : ℕ), Tag p τ → c0 ≤ 1 → e ≤ a → (∀ x, a < x → A7.dR (τ x) (t n0 x).val c0 = c0) → (∀ x, p < x → x ≤ a → τ x = 2) → (∀ x, e < x → x ≤ a → t n0 x = 0) →
      ∃ cL cR, A7.Inv τ (q (n0 + 1)) (h (n0 + 1)) (t (n0 + 1)) cL cR := by
    intro τ a c0 hτ hc0 hea h1 h2 h3
    have two : ∀ c : ℕ, c ≤ 1 → A7.dR 2 0 c = 1 := fun c hc => by
      rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
      · exact kg2.2.2.2.2.2.2.1
      · exact kg2.2.2.2.2.2.2.2.1
    have g := kg2.2.2.2.2.2.2.2.2
    obtain ⟨C, pC, eC⟩ := exL (fun X k => if X < -(p + 1) then A7.dR (τ (-X)) (t n0 (-X)).val k else c0)
      (fun X k => (X ≤ -e → k ≤ 1) ∧ (-e < X → X ≤ -(c - 1) → k = 1 ∨ k = 3) ∧ (-e < X → X ≤ -(p + 1) → k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4)) (-a) c0
      (fun X hX => ⟨fun _ => hc0, fun _ _ => by omega, fun _ _ => by omega⟩) (fun X hX => by rw [ite_eq_left (by omega)]; exact h1 _ (by omega))
      (fun X k hX hk => by
        by_cases hz : X < -(p + 1)
        · rw [ite_eq_left hz, h2 (-X) (by omega) (by omega)]
          by_cases k1 : X < -e
          · rw [h3 (-X) (by omega) (by omega)]
            have : A7.dR 2 (0 : Fin 12).val k = 1 := two k (hk.1 (by omega))
            rw [this]; exact ⟨fun _ => by omega, fun _ _ => by omega, fun _ _ => by omega⟩
          · by_cases k2 : X = -e
            · rw [k2, Int.neg_neg, c6]
              have : A7.dR 2 (0 : Fin 12).val k = 1 := two k (hk.1 (by omega))
              rw [this]; exact ⟨fun _ => by omega, fun _ _ => .inl rfl, fun _ _ => .inl rfl⟩
            · by_cases k3 : -X < c
              · rw [c4 (-X) (by omega) k3]
                refine ⟨fun _ => by omega, fun _ _ => by omega, fun _ _ => ?_⟩
                show A7.dR 2 1 k = 1 ∨ A7.dR 2 1 k = 2 ∨ A7.dR 2 1 k = 3 ∨ A7.dR 2 1 k = 4
                rcases hk.2.2 (by omega) (by omega) with j | j | j | j <;> rw [j]
                · exact .inr (.inl g.2.2.1)
                · exact .inr (.inl g.2.2.2.1)
                · exact .inr (.inr (.inr g.2.2.2.2.1))
                · exact .inr (.inr (.inr g.2.2.2.2.2))
              · rw [c5 (-X) (by omega) (by omega)]
                have : A7.dR 2 (6 : Fin 12).val k = 3 := by
                  show A7.dR 2 6 k = 3
                  rcases hk.2.1 (by omega) (by omega) with j | j <;> rw [j]
                  · exact g.1
                  · exact g.2.1
                rw [this]
                exact ⟨fun _ => by omega, fun _ _ => .inr rfl, fun _ _ => .inr (.inr (.inl rfl))⟩
        · rw [ite_eq_right hz]; exact ⟨fun _ => hc0, fun _ _ => by omega, fun _ _ => by omega⟩)
    refine ⟨fun x => if x ≤ p then 0 else 1, fun x => C (-x), fun x _ => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
    · show (if x ≤ p then 0 else 1) < 9
      split <;> omega
    · rw [hh] at hx
      show C (-x) < 27
      by_cases k : e ≤ x
      · have := (pC (-x)).1 (by omega); omega
      · have := (pC (-x)).2.2 (by omega) (by omega); omega
    · rw [hh] at hx
      show (if x + 1 ≤ p then 0 else 1) = A7.dL _ _ (if x ≤ p then 0 else 1)
      rw [ite_eq_left (c := x ≤ p) (by omega)]
      by_cases hx2 : x = p
      · rw [ite_eq_right (by omega), hx2, hτ.pp, tp]; exact kg1.2.2.symm
      · rw [ite_eq_left (by omega), hτ.z (by omega), tz0 x hx2]; exact (kg1.2.1 _ (T.hl x (by omega))).symm
    · rw [hh] at hx
      have := eC (-x)
      show C (-(x - 1)) = _
      rw [show -(x - 1) = -x + 1 by omega, this, ite_eq_left (by omega), Int.neg_neg, tz0 x (by omega)]
    · rw [hh, ← e3, h2 (p + 1) (by omega) (by omega), tz0 (p + 1) (by omega), c4 (p + 1) (by omega) c1]
      show A7.mem 0 1 2 (if p + 1 ≤ p then 0 else 1) (C (-(p + 1))) = true
      rw [ite_eq_right (by omega)]
      have k := (pC (-(p + 1))).2.2 (by omega) (Int.le_refl _)
      refine kg1.1 ⟨_, by omega⟩ ?_
      rcases k with j | j | j | j
      · exact .inl (Fin.ext j)
      · exact .inr (.inl (Fin.ext j))
      · exact .inr (.inr (.inl (Fin.ext j)))
      · exact .inr (.inr (.inr (Fin.ext j)))
  rcases bloc (t' := t n0) (e := e) (b := b) (fun x hx => T.pur x (by omega)) (fun x _ hx => T.sup x hx) with k0 | ⟨y, e', y1, y2, y3, y4⟩
  · exact ⟨tau p, .inl rfl, key _ e 1 (.inl rfl) (Nat.le_refl _) (Int.le_refl _) (fun x hx => by rw [k0 x hx, tau2 (by omega)]; exact kg2.2.2.2.2.2.2.2.1) (fun x x1 x2 => tau2 x1) (fun x x1 x2 => by omega)⟩
  · obtain ⟨z1, z2, z3, z4⟩ := y3
    have hT : Tag p (tY p y e') := .inr ⟨y, e', by omega, z1, rfl⟩
    refine ⟨tY p y e', hT, key _ (y - 1) 0 hT (Nat.zero_le _) (by omega) (fun x hx => ?_) (fun x x1 x2 => tY2 x1 (by omega)) (fun x x1 x2 => y2 x x1 (by omega))⟩
    rcases Int.lt_trichotomy x y with k | k | k
    · omega
    · rw [k, tY3 (by omega)]; rcases z2 with k | k <;> rw [k]
      · exact kg2.2.2.2.2.1
      · exact kg2.2.2.2.2.2.1
    · rcases Int.lt_trichotomy x e' with k1 | k1 | k1
      · rw [tY4 (by omega) k k1]; rcases z3 x k k1 with k | k <;> rw [k]
        · exact kg2.2.2.1
        · exact kg2.2.2.2.1
      · rw [k1, tY5 (by omega) z1, z4]; exact kg2.2.1
      · rw [tY6 (by omega) z1 k1]; exact kg2.1 _
end M16x12.F
