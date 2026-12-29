import IntermediateMachine.M16x12.LeftFrozen
/-! Endless run without 2-cycle and with a stable border: the left of the border is eventually cleaned. -/

namespace M16x12Left

def Clean (t : Int → Fin 12) : Prop :=
  ∃ e, e ≤ 0 ∧ (∀ x, e ≤ x → x < 0 → isRu (t x) = true) ∧ ∀ x, x < e → t x = 0

section
variable {q : Nat → Fin 16} {h : Nat → Int} {τ : Nat → Int → Fin 12}

theorem inv0 {lam : Int} (hlam : lam ≤ 0) {q0 : Fin 16} {t : Int → Fin 12} (hz : Z t) (hs : ∀ x, x < lam → t x = 0) :
    Inv lam q0 t 0 :=
  ⟨⟨lam, Int.le_refl _, by omega, hs, fun x h1 h2 => absurd h2 (by omega)⟩, fun _ => hz, fun e => absurd e (by omega)⟩

theorem inv_all (R : Run q h τ) (NL : NoLoop2 q h τ) (hp : ∀ n, τ n 0 = 8 ∨ τ n 0 = 10) {lam : Int} (hlam : lam ≤ 0)
    (h0 : h 0 = 0) (hz : Z (τ 0)) (hs : ∀ x, x < lam → τ 0 x = 0) : ∀ n, Inv lam (q n) (τ n) (h n) := by
  intro n
  induction n with
  | zero => rw [h0]; exact inv0 hlam hz hs
  | succ n ih => exact inv_step R NL hp hlam n ih

theorem unch (R : Run q h τ) {n : Nat} {x : Int} (hx : x ≠ h n) : τ (n + 1) x = τ n x := by
  obtain ⟨_, _, _, hτ, _⟩ := R n; rw [hτ, upd_ne _ _ hx]

theorem GS_ru : ∀ s : Fin 12, isGS s = true → isRu s = true := by decide

theorem crossing (φ : Nat → Fin 12) (hφ : ∀ n, φ n = 8 ∨ φ n = 10) (a : Nat) (ha : φ a = 8) :
    ∀ k, φ (a + k) = 10 → ∃ j, a ≤ j ∧ j < a + k ∧ φ j = 8 ∧ φ (j + 1) = 10 := by
  intro k
  induction k with
  | zero => intro e; rw [Nat.add_zero, ha] at e; exact absurd e (by decide)
  | succ k ih =>
    intro e
    rcases hφ (a + k) with e2 | e2
    · exact ⟨a + k, by omega, by omega, e2, by rw [← Nat.add_assoc] at e; exact e⟩
    · obtain ⟨j, h1, h2, h3, h4⟩ := ih e2; exact ⟨j, h1, by omega, h3, h4⟩

theorem left_pos (R : Run q h τ) (hp : ∀ n, τ n 0 = 8 ∨ τ n 0 = 10) {lam : Int} (hlam : lam ≤ 0)
    (hI : ∀ n, Inv lam (q n) (τ n) (h n)) :
    ∃ m, ∀ n, m ≤ n → h n = 0 → q n = 14 → τ n 0 = 10 → Clean (τ n) := by

  have zone : ∀ n, h n < 0 → inZone (q n) (τ n (h n)) = true := fun n e => zone_of_St ((hI n).2.2 e) e
  have rkst : ∀ n x, x < 0 → rk (τ n x) ≤ rk (τ (n + 1) x) := by
    intro n x hx
    by_cases e : x = h n
    · subst e
      obtain ⟨y, d, hM, hτ, _⟩ := R n
      rw [hτ, upd_eq]; exact rk_mono (zone n hx) hM
    · rw [unch R e]; exact Nat.le_refl _
  obtain ⟨T, -, hT⟩ := freeze (fun n x => rk (τ n x)) 2 (fun n x => rk_le _) 0 lam (fun n x _ _ hx => rkst n x hx)
  by_cases hall : ∀ x, lam ≤ x → x < 0 → rk (τ T x) = 2
  ·
    refine ⟨T, fun n hn _ _ _ => ?_⟩
    obtain ⟨m, hm, _, hb, hr⟩ := (hI n).1
    refine ⟨m, by omega, fun x h1 h2 => ?_, hb⟩
    by_cases hx : x < lam
    · exact hr x h1 hx
    · exact rk_ru (by rw [hT n hn x (by omega) h2]; exact hall x (by omega) h2)

  have ex : ∃ x, lam ≤ x ∧ x < 0 ∧ rk (τ T x) ≠ 2 := Classical.byContradiction fun hc =>
    hall fun x h1 h2 => Classical.byContradiction fun e => hc ⟨x, h1, h2, e⟩
  obtain ⟨γ, g1, g2, g3, g4⟩ := max_case (fun x => rk (τ T x) ≠ 2) lam ex
  have Fγ : ∀ n, T ≤ n → rk (τ n γ) ≠ 2 := fun n hn => by rw [hT n hn γ g1 g2]; exact g3
  have Fru : ∀ n, T ≤ n → ∀ x, γ < x → x < 0 → isRu (τ n x) = true := fun n hn x h1 h2 =>
    rk_ru (by rw [hT n hn x (by omega) h2]; exact Classical.byContradiction (g4 x h1 h2))
  by_cases hneg : ∀ n, T ≤ n → h n < 0
  · exact ⟨T, fun n hn e => absurd e (by have := hneg n hn; omega)⟩
  have : ∃ T1, T ≤ T1 ∧ 0 ≤ h T1 := Classical.byContradiction fun hc =>
    hneg fun n hn => Classical.byContradiction fun e => hc ⟨n, hn, by omega⟩
  obtain ⟨T1, hT1, hh1⟩ := this

  have noI : ∀ k, q (T1 + k) = 8 → γ < h (T1 + k) → h (T1 + k) < 0 → False := by
    intro k
    induction k with
    | zero => intro _ _ e; rw [Nat.add_zero] at e; omega
    | succ k ih =>
      intro hq h1 h2
      obtain ⟨y, d, hM, hτ, hh⟩ := R (T1 + k)
      rw [← Nat.add_assoc] at hq h1 h2
      rw [hq] at hM
      rcases toI hM with e | ⟨e, rfl⟩
      · cases d with
        | true =>
          simp only [ite_true] at hh
          by_cases hg : γ < h (T1 + k)
          · exact ih e hg (by omega)
          · have eg : h (T1 + k) = γ := by omega
            have hk : isK (τ (T1 + k) (h (T1 + k))) = true := by
              have := zone (T1 + k) (by omega); rw [e] at this; simpa [inZone] using this
            rw [e] at hM
            have ru := I_right hk hM
            apply Fγ (T1 + k + 1) (by omega)
            rw [hτ, ← eg, upd_eq]; exact rk_of_ru ru
        | false =>
          simp only [Bool.false_eq_true, ite_false] at hh
          by_cases hs : h (T1 + k) < 0
          · exact ih e (by omega) hs
          · have e0 : h (T1 + k) = 0 := by omega
            rw [e] at hM
            have := hp (T1 + k); rw [← e0] at this
            exact I_border this hM
      · simp only [Bool.false_eq_true, ite_false] at hh
        by_cases hs : h (T1 + k) < 0
        · have := Fru (T1 + k) (by omega) _ (by omega) hs; rw [e] at this; exact absurd this (by decide)
        · have e0 : h (T1 + k) = 0 := by omega
          have := hp (T1 + k); rw [← e0, e] at this; exact absurd this (by decide)
  have noI' : ∀ n, T1 ≤ n → q n = 8 → γ < h n → h n < 0 → False := fun n hn => by
    have := noI (n - T1); rw [Nat.add_sub_cancel' hn] at this; exact this

  obtain ⟨T2, hT2, hiT⟩ := freeze (fun n x => if τ n x = 8 then 0 else 1) 1 (fun n x => by split <;> omega) T1 (γ + 1)
    (fun n x hn h1 h2 => by
      by_cases a : τ n x = 8
      · simp [a]
      · by_cases b : τ (n + 1) x = 8
        · exfalso
          have ex : x = h n := Classical.byContradiction fun e => a (by rw [← unch R e]; exact b)
          obtain ⟨y, d, hM, hτ, _⟩ := R n
          rw [hτ, ← ex, upd_eq] at b
          have z := zone n (by omega); rw [← ex] at z hM
          exact noI' n hn (i_by_I z hM b a) (by omega) (by omega)
        · simp [a, b])
  have iFix : ∀ n, T2 ≤ n → ∀ x, γ < x → x < 0 → τ n x = 8 → τ (n + 1) x = 8 := by
    intro n hn x h1 h2 e
    have u := hiT n hn x (by omega) h2; have v := hiT (n + 1) (by omega) x (by omega) h2
    simp only [e, ite_true] at u
    rw [← u] at v
    exact Classical.byContradiction fun hc => by simp [hc] at v

  have trap : ∀ n, T2 ≤ n → h n = 0 → q n = 12 → τ n 0 = 8 → ∀ k, n < k → h k < 0 := by
    intro n hn e0 eq e8
    obtain ⟨y0, d0, hM0, hτ0, hh0⟩ := R n
    have e8' : τ n (h n) = 8 := by rw [e0]; exact e8
    rw [eq, e8', M_12_8] at hM0
    simp only [Option.some.injEq, Prod.mk.injEq] at hM0
    obtain ⟨rfl, rfl, hq0⟩ := hM0
    simp only [Bool.false_eq_true, ite_false, e0] at hh0

    have walk : ∀ j : Nat, γ ≤ -1 - (j : Int) → q (n + 1 + j) = 9 ∧ h (n + 1 + j) = -1 - j := by
      intro j
      induction j with
      | zero => intro _; exact ⟨hq0.symm, by rw [hh0]; rfl⟩
      | succ j ih =>
        intro hj
        obtain ⟨iq, ih2⟩ := ih (by omega)
        have ht : T2 ≤ n + 1 + j := by omega
        have ru := Fru (n + 1 + j) (by omega) (h (n + 1 + j)) (by omega) (by omega)
        obtain ⟨y, d, hM, hτ, hh⟩ := R (n + 1 + j)
        rw [iq] at hM
        by_cases e : τ (n + 1 + j) (h (n + 1 + j)) = 8
        · exfalso
          rw [e, M_9_8] at hM
          simp only [Option.some.injEq, Prod.mk.injEq] at hM
          obtain ⟨rfl, rfl, _⟩ := hM
          have := iFix _ ht _ (by omega) (by omega) e
          rw [hτ, upd_eq] at this; exact absurd this (by decide)
        · rw [J_ru _ ru e] at hM
          simp only [Option.some.injEq, Prod.mk.injEq] at hM
          obtain ⟨_, rfl, hq1⟩ := hM
          simp only [Bool.false_eq_true, ite_false] at hh
          refine ⟨hq1.symm, ?_⟩
          rw [show n + 1 + (j + 1) = n + 1 + j + 1 by omega, hh, ih2]; omega
    let j0 := (-1 - γ).toNat
    have hj0 : (j0 : Int) = -1 - γ := by omega
    obtain ⟨q0, hpos⟩ := walk j0 (by omega)
    have hpos' : h (n + 1 + j0) = γ := by rw [hpos]; omega
    have tT : T ≤ n + 1 + j0 := by omega

    have hk : isK (τ (n + 1 + j0) γ) = true := by
      have := zone (n + 1 + j0) (by omega); rw [q0, hpos'] at this; simpa [inZone] using this
    have nr : isRu (τ (n + 1 + j0) γ) = false := by
      have := Fγ _ tT; cases e : isRu (τ (n + 1 + j0) γ)
      · rfl
      · exact absurd (rk_of_ru e) this
    obtain ⟨y, d, hM, hτ, hh⟩ := R (n + 1 + j0)
    rw [q0, hpos'] at hM
    rcases J_nr _ hk nr with e | cj
    · exfalso
      rw [e, M_9_0] at hM
      simp only [Option.some.injEq, Prod.mk.injEq] at hM
      obtain ⟨rfl, _, _⟩ := hM
      apply Fγ (n + 1 + j0 + 1) (by omega)
      rw [hτ, hpos', upd_eq]; rfl
    have Fcj : ∀ k, T ≤ k → isCJ (τ k γ) = true := by
      intro k hk'
      have r0 : rk (τ (n + 1 + j0) γ) = 0 := by simp [rk, nr, cj]
      exact rk_cj (by rw [hT k hk' γ g1 g2, ← hT _ tT γ g1 g2, r0])
    rw [J_cj _ cj] at hM
    simp only [Option.some.injEq, Prod.mk.injEq] at hM
    obtain ⟨_, rfl, hq1⟩ := hM
    simp only [Bool.false_eq_true, ite_false, hpos'] at hh

    have P : ∀ i, h (n + 1 + j0 + 1 + i) < γ ∨ (h (n + 1 + j0 + 1 + i) = γ ∧ q (n + 1 + j0 + 1 + i) = 8) := by
      intro i
      induction i with
      | zero => exact .inl (by rw [Nat.add_zero, hh]; omega)
      | succ i ih =>
        rw [← Nat.add_assoc]
        generalize hk' : n + 1 + j0 + 1 + i = k at ih
        have kT : T ≤ k := by omega
        obtain ⟨y, d, hM, hτ, hh'⟩ := R k
        rcases ih with lt | ⟨eqγ, qI⟩
        · by_cases e1 : h k < γ - 1
          · left; rw [hh']; cases d <;> simp <;> omega
          · have e2 : h k = γ - 1 := by omega
            cases d with
            | false => left; rw [hh']; simp; omega
            | true =>
              simp only [ite_true] at hh'
              have st := (hI k).2.2 (by omega)
              have z := zone k (by omega)
              have nrk : isRu (τ k γ) = false := by
                have := Fγ k kT; cases e : isRu (τ k γ)
                · rfl
                · exact absurd (rk_of_ru e) this
              have eγ : γ = h k + 1 := by omega
              rcases st with ⟨hq, _, sg⟩ | ⟨hq, _, sg⟩ | ⟨hq, _, sg⟩ | ⟨hq, _, _⟩ | ⟨hq, _, _⟩
              · exfalso; have := sg γ (by omega) g2
                rw [GS_ru _ this] at nrk; cases nrk
              · exfalso; have := sg γ (by omega) g2
                rw [GS_ru _ this] at nrk; cases nrk
              · exfalso; have := sg γ (by omega) g2
                have : τ k γ = 7 := by simpa [isG] using this
                rw [this] at nrk; exact Bool.noConfusion nrk
              all_goals
                rcases right_JIM z (by first | exact (hq.elim .inl (fun e => .inr (.inl e))) | exact .inr (.inr hq)) hM with e | e
                · right; exact ⟨by rw [hh']; omega, e⟩
                · exfalso
                  obtain ⟨y', d', hM', hτ', _⟩ := R (k + 1)
                  rw [e, hh', ← eγ] at hM'
                  have c1 := Fcj (k + 1) (by omega)
                  have := M_cj c1 hM'
                  apply this
                  have u := hT (k + 1 + 1) (by omega) γ g1 g2
                  have v := hT (k + 1) (by omega) γ g1 g2
                  rw [hτ', hh', ← eγ, upd_eq] at u
                  rw [u, v]
        · rw [qI, eqγ, I_cj _ (Fcj k kT)] at hM
          simp only [Option.some.injEq, Prod.mk.injEq] at hM
          obtain ⟨_, rfl, _⟩ := hM
          left; rw [hh']; simp; omega
    intro k hk
    by_cases kk : k ≤ n + 1 + j0
    · have := (walk (k - (n + 1)) (by omega)).2
      rw [Nat.add_sub_cancel' (by omega)] at this
      rw [this]; omega
    · have := P (k - (n + 1 + j0 + 1))
      rw [Nat.add_sub_cancel' (by omega)] at this
      rcases this with e | ⟨e, _⟩ <;> omega

  by_cases exd : ∃ n1, T2 ≤ n1 ∧ h n1 = 0 ∧ q n1 = 14 ∧ τ n1 0 = 10
  · obtain ⟨n1, d1, d2, d3, d4⟩ := exd
    refine ⟨n1 + 1, fun n hn e0 _ e10 => ?_⟩
    exfalso
    have a8 : τ (n1 + 1) 0 = 8 := by
      obtain ⟨y, d, hM, hτ, _⟩ := R n1
      have d4' : τ n1 (h n1) = 10 := by rw [d2]; exact d4
      rw [d3, d4', M_14_10] at hM
      simp only [Option.some.injEq, Prod.mk.injEq] at hM
      obtain ⟨rfl, _, _⟩ := hM
      rw [hτ, ← d2, upd_eq]
    obtain ⟨j, j1, j2, j3, j4⟩ := crossing (fun n => τ n 0) hp (n1 + 1) a8 (n - (n1 + 1))
      (by show τ _ 0 = 10; rw [Nat.add_sub_cancel' hn]; exact e10)
    have hj : h j = 0 := Classical.byContradiction fun e => by
      rw [unch R (Ne.symm e), j3] at j4; exact absurd j4 (by decide)
    obtain ⟨y, d, hM, hτ, _⟩ := R j
    rw [hj, j3] at hM
    rw [hτ, hj, upd_eq] at j4
    have := trap j (by omega) hj (hashMark hM j4) j3 n (by omega)
    omega
  · exact ⟨T2, fun n hn e0 e14 e10 => absurd ⟨n, hn, e0, e14, e10⟩ exd⟩

theorem left_cj (R : Run q h τ) (NL : NoLoop2 q h τ) (hp : ∀ n, τ n 0 = 8 ∨ τ n 0 = 10) {lam : Int} (hlam : lam ≤ 0)
    (h0 : h 0 = 0) (hz : Z (τ 0)) (hs : ∀ x, x < lam → τ 0 x = 0) :
    ∃ m, ∀ n, m ≤ n → h n = 0 → q n = 14 → τ n 0 = 10 → Clean (τ n) :=
  left_pos R hp hlam (inv_all R NL hp hlam h0 hz hs)
end
end M16x12Left
