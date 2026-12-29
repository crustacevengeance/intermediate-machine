import IntermediateMachine.M16x12.RightSweep
/-! If the head goes arbitrarily far right, some later overflow has a clean right side. -/

namespace M16x12.F
open IntermediateMachine
variable {q : ℕ → Fin 16} {h : ℕ → ℤ} {t : ℕ → ℤ → Fin 12} {p : ℤ}

theorem ovInd {n0 : ℕ} {P : ℕ → Prop} (h0 : P n0) (o0 : Ov q h t n0)
    (hs : ∀ n n', n0 ≤ n → Ov q h t n → P n → n < n' → Ov q h t n' → (∀ m, n < m → m < n' → ¬ Ov q h t m) → P n') : ∀ n, n0 ≤ n → Ov q h t n → P n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn o
    by_cases k : n = n0
    · rw [k]; exact h0
    · obtain ⟨d, _, ⟨d1, d2⟩, d3⟩ := least (P := fun d => d ≤ n - 1 - n0 ∧ Ov q h t (n - 1 - d)) 0 ⟨n - 1 - n0, Nat.zero_le _, Nat.le_refl _, by rw [show n - 1 - (n - 1 - n0) = n0 by omega]; exact o0⟩
      refine hs (n - 1 - d) n (by omega) d2 (ih _ (by omega) (by omega) d2) (by omega) o (fun m m1 m2 om => ?_)
      exact d3 (n - 1 - m) (Nat.zero_le _) (by omega) ⟨by omega, by rw [show n - 1 - (n - 1 - m) = m by omega]; exact om⟩

theorem slow (hp : ∀ n, StepAt q h t n) (n : ℕ) : ∀ d : ℕ, h (n + d) ≤ h n + d := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨_, _, _, _, hh⟩ := hp (n + d)
    rw [show n + (d + 1) = n + d + 1 by omega, hh]
    split <;> omega

theorem passes (hp : ∀ n, StepAt q h t n) {n : ℕ} {x : ℤ} (hn : h n < x) : ∀ d : ℕ, x ≤ h (n + d) → ∃ m, n < m ∧ m ≤ n + d ∧ h m = x := by
  intro d
  induction d with
  | zero => intro h1; simp at h1; omega
  | succ d ih =>
    intro h1
    by_cases k : x ≤ h (n + d)
    · obtain ⟨m, m1, m2, m3⟩ := ih k; exact ⟨m, m1, by omega, m3⟩
    · obtain ⟨_, _, _, _, hh⟩ := hp (n + d)
      rw [show n + (d + 1) = n + d + 1 by omega] at h1 ⊢
      refine ⟨n + d + 1, by omega, Nat.le_refl _, ?_⟩
      revert h1
      rw [hh]
      split
      · intro h1; omega
      · intro h1; omega
theorem unchanged (hp : ∀ n, StepAt q h t n) {n : ℕ} {x : ℤ} : ∀ d : ℕ, (∀ m, n ≤ m → m < n + d → h m ≠ x) → t (n + d) x = t n x := by
  intro d
  induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro h1
    obtain ⟨_, _, _, ht, _⟩ := hp (n + d)
    rw [show n + (d + 1) = n + d + 1 by omega, ht, ite_eq_right (fun e => h1 (n + d) (by omega) (by omega) e.symm)]
    exact ih (fun m m1 m2 => h1 m m1 (by omega))
theorem Bd.next (g : Bd q h t p) (n : ℕ) : ∃ n', n < n' ∧ Ov q h t n' := by
  obtain ⟨m, m1, m2⟩ := g.i (n + 1); exact ⟨m, by omega, m2⟩

theorem visited (g : Bd q h t p) {n0 : ℕ} (h0 : Ov q h t n0) (hl : ∀ x, x < p → clp (t n0 x)) :
    ∀ n, n0 ≤ n → Ov q h t n → (∀ x, x < p → clp (t n x)) ∧ ∀ x, p < x → (∃ m, n0 < m ∧ m < n ∧ h m = x) → pur3 (t n x) := by
  refine ovInd ⟨hl, fun x _ ⟨m, m1, m2, _⟩ => by omega⟩ h0 (fun n n' hn o ⟨i1, i2⟩ hnn o' hno => ?_)
  obtain ⟨b1, b2⟩ := sweeping g o i1 hnn o' hno
  refine ⟨b1, fun x hx ⟨m, m1, m2, m3⟩ => ?_⟩
  by_cases k : ∃ m, n < m ∧ m < n' ∧ h m = x
  · obtain ⟨m, k1, k2, k3⟩ := k
    have := b2 m k1 k2 (by omega)
    rw [k3] at this; exact this
  · have := unchanged g.p_ (n := n) (x := x) (n' - n) (fun j j1 j2 e => by
      by_cases k1 : j = n
      · rw [k1, g.ov n o] at e; omega
      · exact k ⟨j, by omega, by omega, e⟩)
    rw [show n + (n' - n) = n' by omega] at this
    rw [this]
    refine i2 x hx ⟨m, m1, ?_, m3⟩
    rcases Nat.lt_trichotomy m n with k1 | k1 | k1
    · exact k1
    · rw [k1, g.ov n o] at m3; omega
    · exact absurd ⟨m, k1, m2, m3⟩ k

theorem right_if_far (g : Bd q h t p) {n0 : ℕ} (h0 : Ov q h t n0) (hl : ∀ x, x < p → clp (t n0 x)) (hU : ∀ b : ℤ, ∃ m, n0 ≤ m ∧ b < h m) :
    ∃ n, n0 ≤ n ∧ Ov q h t n ∧ (∀ x, x < p → clp (t n x)) ∧ Sweeping (t n) p := by
  have hp0 := g.ov n0 h0
  obtain ⟨_, b0, _, hb0, _, fb0⟩ := g.f n0
  rw [hp0] at hb0
  obtain ⟨m, m1, m2⟩ := hU b0

  obtain ⟨n1, o1, o2⟩ := g.next m
  have v1 := visited g h0 hl n1 (by omega) o2
  have pur : ∀ x, p < x → pur3 (t n1 x) := fun x hx => by
    by_cases k : ∃ m, n0 < m ∧ m < n1 ∧ h m = x
    · exact v1.2 x hx k
    · have hx0 : b0 < x := by
        by_cases k1 : b0 < x
        · exact k1
        · exfalso
          obtain ⟨j, j1, j2, j3⟩ := passes g.p_ (n := n0) (x := x) (by omega) (m - n0) (by rw [show n0 + (m - n0) = m by omega]; omega)
          exact k ⟨j, j1, by omega, j3⟩
      have := unchanged g.p_ (n := n0) (x := x) (n1 - n0) (fun j j1 j2 e => by
        by_cases k1 : j = n0
        · rw [k1, hp0] at e; omega
        · exact k ⟨j, by omega, by omega, e⟩)
      rw [show n0 + (n1 - n0) = n1 by omega] at this
      rw [this]; exact .inl (fb0 x hx0)
  have hp1 := g.ov n1 o2
  obtain ⟨_, b1, _, hb1, _, fb1⟩ := g.f n1
  rw [hp1] at hb1

  have key := ovInd (q := q) (h := h) (t := t) (n0 := n1)
    (P := fun n => (∃ n', n1 ≤ n' ∧ n' ≤ n ∧ Ov q h t n' ∧ Sweeping (t n') p) ∨ ((∀ x, p < x → pur3 (t n x)) ∧ (∀ x, b1 < x → t n x = 0) ∧ ∀ j, n1 ≤ j → j ≤ n → h j ≤ b1 + 1))
    (.inr ⟨pur, fb1, fun j j1 j2 => by rw [show j = n1 by omega]; omega⟩) o2 (fun n n' hn o i hnn o' hno => by
      rcases i with ⟨n2, a1, a2, a3, a4⟩ | ⟨i1, i2, i3⟩
      · exact .inl ⟨n2, a1, by omega, a3, a4⟩
      · have cln := (visited g h0 hl n (by omega) o).1
        rcases fullSweep (⟨g, o, cln, hnn, o', hno, i1, i2, hb1⟩ : SweepInfo q h t p n n' b1) with r | ⟨r1, r2⟩
        · exact .inl ⟨n', by omega, Nat.le_refl _, o', r⟩
        · refine .inr ⟨fun x hx => ?_, r2, fun j j1 j2 => ?_⟩
          · by_cases k : ∃ m, n < m ∧ m < n' ∧ h m = x
            · obtain ⟨m, k1, k2, k3⟩ := k
              have := (sweeping g o cln hnn o' hno).2 m k1 k2 (by omega)
              rw [k3] at this; exact this
            · have := unchanged g.p_ (n := n) (x := x) (n' - n) (fun j j1 j2 e => by
                by_cases k1 : j = n
                · rw [k1, g.ov n o] at e; omega
                · exact k ⟨j, by omega, by omega, e⟩)
              rw [show n + (n' - n) = n' by omega] at this
              rw [this]; exact i1 x hx
          · by_cases k : j ≤ n
            · exact i3 j j1 k
            · exact r1 j (by omega) j2)
  obtain ⟨m', u1, u2⟩ := hU (max (b1 + 1) (p + (n1 - n0 : ℕ)))
  have u3 : b1 + 1 < h m' := by omega
  have u4 : n1 < m' := by
    by_cases k : n1 < m'
    · exact k
    · have := slow g.p_ n0 (m' - n0)
      rw [show n0 + (m' - n0) = m' by omega, hp0] at this; omega
  obtain ⟨n3, w1, w2⟩ := g.next m'
  rcases key n3 (by omega) w2 with ⟨n', a1, _, a3, a4⟩ | ⟨_, _, a3⟩
  · exact ⟨n', by omega, a3, (visited g h0 hl n' (by omega) a3).1, a4⟩
  · have := a3 m' (by omega) (by omega); omega
end M16x12.F
