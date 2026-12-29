import IntermediateMachine.M16x12.Border
import IntermediateMachine.M16x12.Checks4
/-! In an endless run the positions of the overflows never decrease, so the border changes only finitely often. -/

namespace M16x12.F
open IntermediateMachine
variable {q : ℕ → Fin 16} {h : ℕ → ℤ} {t : ℕ → ℤ → Fin 12}

def Ov (q : ℕ → Fin 16) (h : ℕ → ℤ) (t : ℕ → ℤ → Fin 12) (n : ℕ) : Prop := q n = 14 ∧ t n (h n) = 10

theorem v1 : ∀ (s : Fin 12) (r : Fin 15), wv.dR 2 s.val r.val < 15 ∧ wv.dR 2 0 0 = 0 := by decide +kernel
theorem v2 : ∀ (s : Fin 12) (r : Fin 30), r.val < 15 → wv.mem 0 s.val 2 1 r.val = true := by decide +kernel
theorem v3 : ∀ s : Fin 12, wv.dL 0 s.val 0 = 0 ∧ wv.dL 1 8 0 = 1 := by decide +kernel

theorem v4 : ∀ (s : Fin 12), (∀ l : Fin 7, wv.dL 1 s.val l.val < 7 → s = 8) ∧ (∀ r : Fin 30, wv.dR 1 s.val r.val < 30 → s = 8) := by decide +kernel
theorem v5 : ∀ (q : Fin 16) (s : Fin 12) (l : Fin 7) (r : Fin 30), wv.mem q.val s.val 1 l.val r.val = true → s = 8 ∧ q ≠ 9 := by decide +kernel
theorem v6 : ∀ q : Fin 16, q ≠ 14 → ∀ y m p, M q 10 = some (y, m, p) → y = 10 := by decide +kernel
theorem v7 : ∀ y m p, M 12 8 = some (y, m, p) → y = 10 := by decide +kernel
theorem u1 : ∀ (s : Fin 12) (l : Fin 5), (l.val < 4 → zv.dL 0 s.val l.val < 4) ∧ (l.val < 4 → zv.dL 1 8 l.val = 4) ∧ zv.dL 0 0 3 = 3 := by decide +kernel
theorem u2 : ∀ (q : Fin 16) (s : Fin 12), zv.mem q.val s.val 2 4 0 = true ∧ zv.dR 2 s.val 0 = 0 := by decide +kernel

def fat (r : ℕ) : Prop := r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5
instance (r) : Decidable (fat r) := by unfold fat; infer_instance
theorem u3 : ∀ (l : Fin 5) (r : Fin 8), zv.mem 14 10 0 l.val r.val = true → fat r.val := by decide +kernel
theorem u4 : ∀ (s : Fin 12) (r : Fin 8), fat (zv.dR 0 s.val r.val) → ∀ y m p, M 0 s = some (y, m, p) → m = true ∧ p = 0 ∧ fat r.val := by decide +kernel
theorem u5 : ∀ s : Fin 12, s = 8 ∨ s = 10 → M 0 s = none := by decide +kernel

theorem border_kept (hp : ∀ n, StepAt q h t n) {n0 n1 : ℕ} (hf : ∃ b, h n0 < b ∧ ∀ x, b < x → t n0 x = 0) (h0 : Ov q h t n0)
    (hno : ∀ m, n0 < m → m < n1 → ¬ Ov q h t m) :
    ∀ m, n0 < m → m ≤ n1 → (t m (h n0) = 8 ∨ t m (h n0) = 10) ∧ ¬ (h m = h n0 ∧ q m = 9 ∧ t m (h m) = 8) := by
  generalize hr : h n0 = r at *
  obtain ⟨y, m, e, ht, hh⟩ := hp n0
  rw [h0.1, h0.2] at e
  obtain ⟨rfl, rfl, e3⟩ : (8 : Fin 12) = y ∧ true = m ∧ 0 = q (n0 + 1) := by
    have := Option.some.inj e; simpa only [Prod.mk.injEq] using this
  rw [ite_eq_left rfl, hr] at hh
  rw [hr] at ht
  have i0 : ∃ cL cR, wv.Inv (tau r) (q (n0 + 1)) (h (n0 + 1)) (t (n0 + 1)) cL cR := by
    obtain ⟨b, hb, fb⟩ := hf
    obtain ⟨cR, pR, eR⟩ := exL (fun x c => wv.dR 2 (t (n0 + 1) (-x)).val c) (fun _ c => c < 15) (-b) 0 (fun _ _ => by omega)
      (fun x hx => by rw [ht, ite_eq_right (by omega), fb _ (by omega)]; exact (v1 0 0).2) (fun x c _ hc => (v1 _ ⟨c, hc⟩).1)
    refine ⟨fun x => if x ≤ r then 0 else 1, fun x => cR (-x), fun x _ => ?_, fun x _ => Nat.lt_trans (pR _) (by decide), fun x hx => ?_, fun x hx => ?_, ?_⟩
    · show (if x ≤ r then 0 else 1) < 7
      split <;> omega
    · rw [hh] at hx
      show (if x + 1 ≤ r then 0 else 1) = wv.dL _ _ (if x ≤ r then 0 else 1)
      rw [ite_eq_left (c := x ≤ r) (by omega)]
      by_cases hx2 : x = r
      · rw [ite_eq_right (by omega), hx2, tau1, ht, ite_eq_left rfl]; exact ((v3 0).2).symm
      · rw [ite_eq_left (by omega), tau0 (by omega)]; exact ((v3 _).1).symm
    · rw [hh] at hx
      have := eR (-x)
      simp only [Int.neg_neg] at this
      show cR (-(x - 1)) = _
      rw [show -(x - 1) = -x + 1 by omega, tau2 (by omega)]; exact this
    · rw [hh, ← e3, tau2 (by omega)]
      show wv.mem 0 _ 2 (if r + 1 ≤ r then 0 else 1) _ = true
      rw [ite_eq_right (by omega)]
      exact v2 _ ⟨_, Nat.lt_trans (pR _) (by decide)⟩ (pR _)
  have key : ∀ d, n0 + 1 + d ≤ n1 → (∃ cL cR, wv.Inv (tau r) (q (n0 + 1 + d)) (h (n0 + 1 + d)) (t (n0 + 1 + d)) cL cR) ∨ t (n0 + 1 + d) r = 10 := by
    intro d
    induction d with
    | zero => exact fun _ => .inl i0
    | succ d ih =>
      intro hd
      have hov := hno (n0 + 1 + d) (by omega) (by omega)
      rcases ih (by omega) with ⟨cL, cR, i⟩ | h10
      · by_cases hk : h (n0 + 1 + d) = r ∧ q (n0 + 1 + d) = 12
        · right
          obtain ⟨y, m, e, ht, _⟩ := hp (n0 + 1 + d)
          have im := i.m
          rw [hk.1, tau1] at im
          have h8 := (v5 _ _ ⟨_, i.bL r (by omega)⟩ ⟨_, i.bR r (by omega)⟩ im).1
          rw [hk.1, hk.2, h8] at e
          show t (n0 + 1 + d + 1) r = 10
          rw [ht, ite_eq_left hk.1.symm]; exact v7 _ _ _ e
        · left
          refine Aut.inv_step wv_chk (tau_lt r) (tau_nx r) (hp _) i ?_
          unfold okv
          rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true']
          constructor
          · apply Bool.eq_false_iff.2
            intro hz
            simp only [Bool.and_eq_true] at hz
            refine hk ⟨?_, Fin.ext (Nat.eq_of_beq_eq_true hz.2)⟩
            have : tau r (h (n0 + 1 + d)) = 1 := Nat.eq_of_beq_eq_true hz.1
            rcases Int.lt_trichotomy (h (n0 + 1 + d)) r with k | k | k
            · rw [tau0 k] at this; omega
            · exact k
            · rw [tau2 k] at this; omega
          · apply Bool.eq_false_iff.2
            intro hz
            simp only [Bool.and_eq_true] at hz
            exact hov ⟨Fin.ext (Nat.eq_of_beq_eq_true hz.1), Fin.ext (Nat.eq_of_beq_eq_true hz.2)⟩
      · right
        obtain ⟨y, m, e, ht, _⟩ := hp (n0 + 1 + d)
        show t (n0 + 1 + d + 1) r = 10
        rw [ht]
        by_cases hx : r = h (n0 + 1 + d)
        · rw [ite_eq_left hx]
          rw [← hx, h10] at e
          exact v6 _ (fun h14 => hov ⟨h14, by rw [← hx]; exact h10⟩) _ _ _ e
        · rw [ite_eq_right hx]; exact h10
  intro m hm hm1
  obtain ⟨d, rfl⟩ : ∃ d, m = n0 + 1 + d := ⟨m - (n0 + 1), by omega⟩
  rcases key d hm1 with ⟨cL, cR, i⟩ | h10
  · rcases Int.lt_trichotomy (h (n0 + 1 + d)) r with k | k | k
    · refine ⟨.inl ?_, fun h => by omega⟩
      have e := i.eR r k
      have b := i.bR (r - 1) (by omega)
      rw [e, tau1] at b
      exact (v4 _).2 ⟨_, i.bR r (by omega)⟩ b
    · have im := i.m
      rw [k, tau1] at im
      have := v5 _ _ ⟨_, i.bL r (by omega)⟩ ⟨_, i.bR r (by omega)⟩ im
      exact ⟨.inl this.1, fun h => this.2 h.2.1⟩
    · refine ⟨.inl ?_, fun h => by omega⟩
      have e := i.eL r k
      have b := i.bL (r + 1) (by omega)
      rw [e, tau1] at b
      exact (v4 _).1 ⟨_, i.bL r (by omega)⟩ b
  · refine ⟨.inr h10, fun h => ?_⟩
    rw [h.1, h10] at h; exact absurd h.2.2 (by decide)

theorem fatal (hp : ∀ n, StepAt q h t n) {n1 : ℕ} {r : ℤ} {cR : ℤ → ℕ} (hr : t n1 r = 8 ∨ t n1 r = 10)
    (bR : ∀ x, h n1 ≤ x → cR x < 8) (eR : ∀ x, h n1 < x → cR (x - 1) = zv.dR (tau r x) (t n1 x).val (cR x)) :
    ∀ k m y, q m = 0 → h m = y → h n1 < y → r - y = (k : ℕ) → (∀ x, y ≤ x → t m x = t n1 x) → fat (cR (y - 1)) → False := by
  intro k
  induction k with
  | zero =>
    intro m y h1 h2 h3 h4 h5 _
    obtain ⟨y', m', e, _, _⟩ := hp m
    rw [h1, h2, h5 y (by omega), show y = r by omega, u5 _ hr] at e
    cases e
  | succ k ih =>
    intro m y h1 h2 h3 h4 h5 h6
    obtain ⟨y', m', e, ht, hh⟩ := hp m
    rw [h1, h2, h5 y (by omega)] at e
    rw [eR y h3, tau0 (by omega)] at h6
    obtain ⟨rfl, e2, h7⟩ := u4 _ ⟨_, bR y (by omega)⟩ h6 _ _ _ e
    rw [ite_eq_left rfl, h2] at hh
    refine ih (m + 1) (y + 1) e2 hh (by omega) (by omega) (fun x hx => ?_) (by rw [show y + 1 - 1 = y by omega]; exact h7)
    rw [ht, ite_eq_right (by omega)]; exact h5 x (by omega)

theorem climb (hp : ∀ n, StepAt q h t n) {n0 n1 : ℕ} (hf : ∃ a b, a < h n0 ∧ h n0 < b ∧ (∀ x, x < a → t n0 x = 0) ∧ ∀ x, b < x → t n0 x = 0)
    (h0 : Ov q h t n0) (hn : n0 < n1) (h1 : Ov q h t n1) (hno : ∀ m, n0 < m → m < n1 → ¬ Ov q h t m) : h n0 ≤ h n1 := by
  obtain ⟨a, b, ha, hb, fa, fb⟩ := hf
  have gar := border_kept hp ⟨b, hb, fb⟩ h0 hno
  generalize hr : h n0 = r at *
  obtain ⟨y, m, e, ht, hh⟩ := hp n0
  rw [h0.1, h0.2] at e
  obtain ⟨rfl, rfl, e3⟩ : (8 : Fin 12) = y ∧ true = m ∧ 0 = q (n0 + 1) := by
    have := Option.some.inj e; simpa only [Prod.mk.injEq] using this
  rw [ite_eq_left rfl, hr] at hh
  rw [hr] at ht
  have i0 : ∃ cL cR, zv.Inv (tau r) (q (n0 + 1)) (h (n0 + 1)) (t (n0 + 1)) cL cR := by
    obtain ⟨cL, pL, eL⟩ := exL (fun x c => zv.dL 0 (t (n0 + 1) x).val c) (fun _ c => c < 4) a 3 (fun _ _ => by omega)
      (fun x hx => by rw [ht, ite_eq_right (by omega), fa _ hx]; exact (u1 0 0).2.2) (fun x c _ hc => (u1 _ ⟨c, by omega⟩).1 hc)
    refine ⟨fun x => if x ≤ r then cL x else 4, fun _ => 0, fun x _ => ?_, fun x _ => by decide, fun x hx => ?_, fun x hx => ?_, ?_⟩
    · show (if x ≤ r then cL x else 4) < 5
      split
      · exact Nat.lt_trans (pL x) (by decide)
      · omega
    · rw [hh] at hx
      show (if x + 1 ≤ r then cL (x + 1) else 4) = zv.dL _ _ (if x ≤ r then cL x else 4)
      rw [ite_eq_left (c := x ≤ r) (by omega)]
      by_cases hx2 : x = r
      · rw [ite_eq_right (by omega), hx2, tau1, ht, ite_eq_left rfl]
        exact ((u1 0 ⟨_, Nat.lt_trans (pL r) (by decide)⟩).2.1 (pL r)).symm
      · rw [ite_eq_left (by omega), tau0 (by omega)]; exact eL x
    · rw [hh] at hx
      rw [tau2 (by omega)]; exact ((u2 0 _).2).symm
    · rw [hh, tau2 (by omega)]
      show zv.mem _ _ 2 (if r + 1 ≤ r then cL (r + 1) else 4) 0 = true
      rw [ite_eq_right (by omega)]; exact (u2 _ _).1
  obtain ⟨cL, cR, i⟩ := Aut.inv_until zv_chk (tau_lt r) (tau_nx r) (n0 := n0 + 1) (fun n _ => hp n) i0 n1 hn (fun m k1 k2 cL cR i => by
    unfold oky
    rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true']
    constructor
    · apply Bool.eq_false_iff.2
      intro hz
      simp only [Bool.and_eq_true] at hz
      refine (gar m (by omega) (by omega)).2 ⟨?_, Fin.ext (Nat.eq_of_beq_eq_true hz.2.1), Fin.ext (Nat.eq_of_beq_eq_true hz.2.2)⟩
      have := Nat.eq_of_beq_eq_true hz.1
      rcases Int.lt_trichotomy (h m) r with k | k | k
      · rw [tau0 k] at this; omega
      · exact k
      · rw [tau2 k] at this; omega
    · apply Bool.eq_false_iff.2
      intro hz
      simp only [Bool.and_eq_true] at hz
      exact hno m (by omega) k2 ⟨Fin.ext (Nat.eq_of_beq_eq_true hz.2.1), Fin.ext (Nat.eq_of_beq_eq_true hz.2.2)⟩)
  by_cases hx : r ≤ h n1
  · exact hx
  · exfalso
    have im := i.m
    rw [tau0 (by omega), h1.1, h1.2] at im
    have hfat := u3 ⟨_, i.bL _ (Int.le_refl _)⟩ ⟨_, i.bR _ (Int.le_refl _)⟩ im
    obtain ⟨y, m, e, ht, hh⟩ := hp n1
    rw [h1.1, h1.2] at e
    obtain ⟨rfl, rfl, e3⟩ : (8 : Fin 12) = y ∧ true = m ∧ 0 = q (n1 + 1) := by
      have := Option.some.inj e; simpa only [Prod.mk.injEq] using this
    rw [ite_eq_left rfl] at hh
    exact fatal hp (gar n1 hn (Nat.le_refl _)).1 i.bR i.eR (r - (h n1 + 1)).toNat (n1 + 1) (h n1 + 1) e3.symm hh (by omega) (by omega)
      (fun x hx => by rw [ht, ite_eq_right (by omega)]) (by rw [show h n1 + 1 - 1 = h n1 by omega]; exact hfat)

theorem climb' (hp : ∀ n, StepAt q h t n) (hf : ∀ n, ∃ a b, a < h n ∧ h n < b ∧ (∀ x, x < a → t n x = 0) ∧ ∀ x, b < x → t n x = 0)
    {n0 : ℕ} (h0 : Ov q h t n0) : ∀ n1, n0 ≤ n1 → Ov q h t n1 → h n0 ≤ h n1 := by
  intro n1
  induction n1 using Nat.strongRecOn with
  | ind n1 ih =>
    intro hn h1
    by_cases hex : ∃ m, n0 < m ∧ m < n1 ∧ Ov q h t m
    ·
      obtain ⟨m, k1, k2, k3⟩ := hex
      obtain ⟨d, _, kd, kmin⟩ := least (P := fun d => d < n1 - n0 ∧ Ov q h t (n1 - 1 - d)) 0 ⟨n1 - 1 - m, by omega, by omega, by
        rw [show n1 - 1 - (n1 - 1 - m) = m by omega]; exact k3⟩
      have a1 := ih (n1 - 1 - d) (by omega) (by omega) kd.2
      have a2 := climb hp (hf _) kd.2 (by omega) h1 (fun k j1 j2 j3 => kmin (n1 - 1 - k) (Nat.zero_le _) (by omega) ⟨by omega, by
        rw [show n1 - 1 - (n1 - 1 - k) = k by omega]; exact j3⟩)
      omega
    · rcases Nat.lt_or_ge n0 n1 with k | k
      · exact climb hp (hf _) h0 k h1 (fun m j1 j2 j3 => hex ⟨m, j1, j2, j3⟩)
      · rw [show n0 = n1 by omega]

theorem fixed_border (hp : ∀ n, StepAt q h t n) (hf : ∀ n, ∃ a b, a < h n ∧ h n < b ∧ (∀ x, x < a → t n x = 0) ∧ ∀ x, b < x → t n x = 0)
    (hi : ∀ n, ∃ m, n ≤ m ∧ Ov q h t m) :
    ∃ R T, ∀ n, T ≤ n → (Ov q h t n → h n = R) ∧ (t n R = 8 ∨ t n R = 10) ∧ (q n = 14 → R ≤ h n) ∧ (q n = 0 → R < h n) := by

  obtain ⟨a, b, ha, hb, fa, fb⟩ := hf 0
  have hI : ∀ n, ¬ (q n = 8 ∧ ∀ x, h n ≤ x → t n x = 0) := by
    rintro n ⟨h1, h2⟩
    obtain ⟨m, k1, k2⟩ := hi n
    obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
    clear k1
    induction d generalizing n with
    | zero => rw [Nat.add_zero, Ov, h1] at k2; exact absurd k2.1 (by decide)
    | succ d ih =>
      obtain ⟨y, m, e, ht, hh⟩ := hp n
      rw [h1, h2 _ (Int.le_refl _)] at e
      obtain ⟨rfl, rfl, e3⟩ : (8 : Fin 12) = y ∧ true = m ∧ 8 = q (n + 1) := by
        have := Option.some.inj e; simpa only [Prod.mk.injEq] using this
      rw [ite_eq_left rfl] at hh
      refine ih (n + 1) e3.symm (fun x hx => ?_) (by rw [show n + 1 + d = n + (d + 1) by omega]; exact k2)
      rw [ht, ite_eq_right (by omega)]; exact h2 _ (by omega)
  have bd : ∀ n, Ov q h t n → h n ≤ b := by
    intro n hn
    by_cases hx : h n ≤ b
    · exact hx
    · have := (right_zone hp hI hb fb ⟨a, ha, fa⟩ n).1 (h n) (by omega)
      exact absurd hn.2 this.2.2.1

  obtain ⟨n0, _, hn0⟩ := hi 0
  have top : ∀ (k n : ℕ), Ov q h t n → b - h n ≤ k → ∃ m, Ov q h t m ∧ ∀ n', m ≤ n' → Ov q h t n' → h n' = h m := by
    intro k
    induction k with
    | zero =>
      intro n hn hk
      exact ⟨n, hn, fun n' j1 j2 => by have := climb' hp hf hn n' j1 j2; have := bd n' j2; omega⟩
    | succ k ih =>
      intro n hn hk
      by_cases hex : ∃ n', n ≤ n' ∧ Ov q h t n' ∧ h n' ≠ h n
      · obtain ⟨n', j1, j2, j3⟩ := hex
        have := climb' hp hf hn n' j1 j2
        exact ih n' j2 (by omega)
      · refine ⟨n, hn, fun n' j1 j2 => ?_⟩
        by_cases hx : h n' = h n
        · exact hx
        · exact absurd ⟨n', j1, j2, hx⟩ hex
  obtain ⟨n1, hn1, hc⟩ := top (b - h n0).toNat n0 hn0 (by have := bd n0 hn0; omega)

  have hA : ∀ d, q (n1 + d) = 0 → h n1 < h (n1 + d) := by
    have tab : ∀ (q : Fin 16) (s : Fin 12) y m, M q s = some (y, m, 0) → (q = 14 ∧ s = 10 ∧ m = true) ∨ (q = 0 ∧ m = true) := by decide +kernel
    intro d
    induction d with
    | zero => intro h0; rw [Nat.add_zero, hn1.1] at h0; exact absurd h0 (by decide)
    | succ d ih =>
      intro h0
      obtain ⟨y, m, e, ht, hh⟩ := hp (n1 + d)
      rw [show n1 + d + 1 = n1 + (d + 1) by omega, h0] at e
      rcases tab _ _ _ _ e with ⟨k1, k2, rfl⟩ | ⟨k1, rfl⟩
      · have := hc (n1 + d) (by omega) ⟨k1, k2⟩
        rw [ite_eq_left rfl] at hh
        rw [show n1 + (d + 1) = n1 + d + 1 by omega, hh]; omega
      · have := ih k1
        rw [ite_eq_left rfl] at hh
        rw [show n1 + (d + 1) = n1 + d + 1 by omega, hh]; omega

  have g : RegB (fun n => q (n + n1)) (fun n => h (n + n1)) (fun n => t (n + n1)) (h n1) := by
    refine ⟨fun n => ?_, fun n k1 k2 => ?_, fun n k1 => ?_, fun n => ?_, ?_⟩
    · have := hp (n + n1); unfold StepAt at *; beta_reduce; rw [show n + 1 + n1 = n + n1 + 1 by omega]; exact this
    · exact Int.le_of_eq (hc (n + n1) (by omega) ⟨k1, k2⟩).symm
    · have := hA n (by rw [Nat.add_comm]; exact k1)
      show h n1 < h (n + n1)
      rw [Nat.add_comm]; exact this
    · obtain ⟨m, k1, k2⟩ := hi (n + n1)
      exact ⟨m - n1, by omega, .inr (by simp only [show m - n1 + n1 = m by omega]; exact k2)⟩
    · obtain ⟨a, _, j1, _, j2, _⟩ := hf n1
      exact ⟨a, by simp only [Nat.zero_add]; exact j1, by simp only [Nat.zero_add]; exact j2⟩
  obtain ⟨T, hT⟩ := noO_left g
  refine ⟨h n1, T + n1 + 1, fun n hn => ⟨hc n (by omega), ?_, fun k => ?_, fun k => ?_⟩⟩
  ·
    obtain ⟨d, _, kd, kmin⟩ := least (P := fun d => d < n - n1 ∧ Ov q h t (n - 1 - d)) 0 ⟨n - 1 - n1, by omega, by omega, by
      rw [show n - 1 - (n - 1 - n1) = n1 by omega]; exact hn1⟩
    obtain ⟨_, b', _, j3, _, j5⟩ := hf (n - 1 - d)
    have := (border_kept hp (n1 := n) ⟨b', j3, j5⟩ kd.2 (fun k j1 j2 j3 => kmin (n - 1 - k) (by omega) (by omega) ⟨by omega, by
      rw [show n - 1 - (n - 1 - k) = k by omega]; exact j3⟩) n (by omega) (Nat.le_refl _)).1
    rwa [hc (n - 1 - d) (by omega) kd.2] at this
  · have := hT (n - n1) (by omega) (by simp only [show n - n1 + n1 = n by omega]; exact k)
    simp only [show n - n1 + n1 = n by omega] at this; exact this
  · have := hA (n - n1) (by rw [show n1 + (n - n1) = n by omega]; exact k)
    rwa [show n1 + (n - n1) = n by omega] at this
end M16x12.F
