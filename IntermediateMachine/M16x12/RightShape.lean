import IntermediateMachine.M16x12.CleanSweep
import IntermediateMachine.M16x12.Facts22
/-! The shape of the right side between two overflows. -/

namespace M16x12.F
open IntermediateMachine
variable {q : ℕ → Fin 16} {h : ℕ → ℤ} {t : ℕ → ℤ → Fin 12} {p : ℤ}

def Sweeping (t : ℤ → Fin 12) (p : ℤ) : Prop := ∃ a b, p ≤ a ∧ a ≤ b ∧ (∀ x, p < x → x ≤ a → t x = 1) ∧ (∀ x, a < x → x ≤ b → t x = 6) ∧ ∀ x, b < x → t x = 0
def pur3 (s : Fin 12) : Prop := s = 0 ∨ s = 1 ∨ s = 6

structure SweepInfo (q : ℕ → Fin 16) (h : ℕ → ℤ) (t : ℕ → ℤ → Fin 12) (p : ℤ) (n0 n1 : ℕ) (b : ℤ) : Prop where
  g : Bd q h t p
  h0 : Ov q h t n0
  hl : ∀ x, x < p → clp (t n0 x)
  hn : n0 < n1
  h1 : Ov q h t n1
  hno : ∀ m, n0 < m → m < n1 → ¬ Ov q h t m
  pur : ∀ x, p < x → pur3 (t n0 x)
  sup : ∀ x, b < x → t n0 x = 0
  pb : p < b

def tY (p y e x : ℤ) : ℕ := if x < p then 0 else if x = p then 1 else if x < y then 2 else if x = y then 3 else if x < e then 4 else if x = e then 5 else 6
section
variable {y e x : ℤ}
theorem tYtau (hx : x < y) (hp : p < y) : tY p y e x = tau p x := by
  unfold tY tau; rw [ite_eq_left (c := x < y) hx]
theorem tY2 (h1 : p < x) (h2 : x < y) : tY p y e x = 2 := by unfold tY; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem tY3 (h1 : p < y) : tY p y e y = 3 := by unfold tY; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
theorem tY4 (h1 : p < y) (h2 : y < x) (h3 : x < e) : tY p y e x = 4 := by
  unfold tY; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h3]
theorem tY5 (h1 : p < y) (h2 : y < e) : tY p y e e = 5 := by
  unfold tY; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
theorem tY6 (h1 : p < y) (h2 : y < e) (h3 : e < x) : tY p y e x = 6 := by
  unfold tY; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem tY_lt (p y e x : ℤ) : tY p y e x < 7 := by
  unfold tY
  repeat' split
  all_goals omega
theorem tY_nx (h1 : p + 1 < y) (h2 : y < e) (x : ℤ) : (tY p y e x, tY p y e (x + 1)) ∈ hnx := by
  have H : ∀ a b : ℕ, ((a = 0 ∧ (b = 0 ∨ b = 1)) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ (b = 2 ∨ b = 3)) ∨ (a = 3 ∧ (b = 4 ∨ b = 5)) ∨ (a = 4 ∧ (b = 4 ∨ b = 5)) ∨ (a = 5 ∧ b = 6) ∨ (a = 6 ∧ b = 6)) →
      (a, b) ∈ hnx := by
    rintro a b (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  apply H
  rcases Int.lt_trichotomy x y with k | k | k
  · by_cases k2 : x + 1 = y
    · rw [k2, tY3 (by omega), tY2 (by omega) k]; omega
    · unfold tY
      repeat' split
      all_goals omega
  · subst k
    rw [tY3 (by omega)]
    by_cases k2 : x + 1 = e
    · rw [k2, tY5 (by omega) h2]; omega
    · rw [tY4 (by omega) (by omega) (by omega)]; omega
  · rcases Int.lt_trichotomy x e with k1 | k1 | k1
    · rw [tY4 (by omega) k k1]
      by_cases k2 : x + 1 = e
      · rw [k2, tY5 (by omega) h2]; omega
      · rw [tY4 (by omega) (by omega) (by omega)]; omega
    · rw [k1, tY5 (by omega) h2, tY6 (by omega) h2 (by omega)]; omega
    · rw [tY6 (by omega) h2 k1, tY6 (by omega) h2 (by omega)]; omega
end
theorem tau_lt7 (x : ℤ) : tau p x < 7 := by have := tau_lt p x; omega
theorem tau_nx7 (x : ℤ) : (tau p x, tau p (x + 1)) ∈ hnx := by
  have H : ∀ e ∈ [((0 : ℕ), (0 : ℕ)), (0, 1), (1, 2), (2, 2)], e ∈ hnx := by decide
  exact H _ (tau_nx p x)

theorem ok_base (g : Bd q h t p) {n : ℕ} (hov : ¬ Ov q h t n) {k : ℕ} (hk : k = tau p (h n) ∨ (p < h n ∧ 2 ≤ k)) :
    okp (q n).val (t n (h n)).val k = true ∧ opP (q n).val (t n (h n)).val k = true := by
  have h1 := okp_true g hov
  rcases hk with rfl | ⟨k1, k2⟩
  · refine ⟨h1, ?_⟩
    unfold opP
    rcases Int.lt_trichotomy (h n) p with j | j | j
    · rw [tau0 j]; rfl
    · rw [j, tau1]; rcases g.k n with e | e <;> rw [e] <;> rfl
    · rw [tau2 j]; rfl
  · rw [tau2 k1] at h1
    have b0 : Nat.beq k 0 = false := by apply Bool.eq_false_iff.2; intro h; have := Nat.eq_of_beq_eq_true h; omega
    have b1 : Nat.beq k 1 = false := by apply Bool.eq_false_iff.2; intro h; have := Nat.eq_of_beq_eq_true h; omega
    constructor
    · unfold okp at h1 ⊢
      rw [b0, b1]
      exact h1
    · unfold opP; rw [b1]; rfl
theorem beqF {k j : ℕ} (h : k ≠ j) : Nat.beq k j = false := by apply Bool.eq_false_iff.2; intro e; exact h (Nat.eq_of_beq_eq_true e)

theorem sweeping_inf {n0 n1 : ℕ} {b : ℤ} (T : SweepInfo q h t p n0 n1 b) {m : ℕ} (hm : n0 < m) (hm1 : m ≤ n1)
    (i0 : ∃ cL cR, A2.Inv (tau p) (q m) (h m) (t m) cL cR) : Sweeping (t n1) p := by
  obtain ⟨cL, cR, i⟩ := AutS.inv_until A2_comp A2_chk (tau_lt7 (p := p)) tau_nx7 (fun n _ => T.g.p_ n) i0 n1 hm1 (fun k k1 k2 _ _ _ => by
    have := ok_base T.g (T.hno k (by omega) k2) (.inl rfl)
    have l := tau_lt p (h k)
    unfold ok2
    rw [this.1, this.2, beqF (show tau p (h k) ≠ 3 by omega), beqF (show tau p (h k) ≠ 5 by omega)]; rfl)
  have hp1 := T.g.ov n1 T.h1
  have im := i.m
  rw [hp1, tau1, T.h1.1, ← hp1, T.h1.2, hp1] at im
  have f0 := fw14 ⟨_, i.bL p (by omega)⟩ ⟨_, i.bR p (by omega)⟩ im
  have st : ∀ x, p ≤ x → cR x = A2.dR 2 (t n1 (x + 1)).val (cR (x + 1)) := fun x hx => by
    have := i.eR (x + 1) (by omega)
    rwa [show x + 1 - 1 = x by omega, tau2 (by omega)] at this
  have nz : ∀ x, p ≤ x → cR x ≠ 0 := fun x hx => by rw [st x hx]; exact (fw15 _ ⟨_, i.bR (x + 1) (by omega)⟩).2.2.2
  have F : ∀ x, p ≤ x → (pha (cR x) = 0 → t n1 (x + 1) = 1 ∧ pha (cR (x + 1)) ≤ 2) ∧ (pha (cR x) = 1 → t n1 (x + 1) = 6 ∧ (pha (cR (x + 1)) = 1 ∨ pha (cR (x + 1)) = 2)) ∧
      (pha (cR x) = 2 → t n1 (x + 1) = 0 ∧ pha (cR (x + 1)) = 2) := fun x hx => by
    have w := fw15 (t n1 (x + 1)) ⟨_, i.bR (x + 1) (by omega)⟩
    rw [← st x hx] at w
    have z : (⟨cR (x + 1), i.bR (x + 1) (by omega)⟩ : Fin 247) ≠ 0 := fun e => nz (x + 1) (by omega) (congrArg Fin.val e)
    exact ⟨fun e => ⟨(w.1 e).1, (w.1 e).2.resolve_left z⟩, fun e => ⟨(w.2.1 e).1, (w.2.1 e).2.resolve_left z⟩, fun e => ⟨(w.2.2.1 e).1, (w.2.2.1 e).2.resolve_left z⟩⟩
  obtain ⟨_, c, _, hc, _, fc⟩ := T.g.f n1
  rw [hp1] at hc
  have blank : ∀ d : ℕ, t n1 (c + d + 1) = 0 := fun d => fc _ (by omega)

  obtain ⟨d, _, a1, a2⟩ := least (P := fun d => pha (cR (p + d)) ≠ 0) 0 ⟨(c - p).toNat, Nat.zero_le _, fun e => by
    have := ((F (p + (c - p).toNat) (by omega)).1 e).1
    rw [show p + ((c - p).toNat : ℤ) + 1 = c + (0 : ℕ) + 1 by omega, blank 0] at this; exact absurd this (by decide)⟩
  have a3 : pha (cR (p + d)) = 1 ∨ pha (cR (p + d)) = 2 := by
    cases d with
    | zero => exfalso; apply a1; rw [show p + ((0 : ℕ) : ℤ) = p by omega]; exact f0
    | succ d =>
      have e0 : pha (cR (p + d)) = 0 := Classical.not_not.1 (a2 d (Nat.zero_le _) (by omega))
      have := ((F (p + d) (by omega)).1 e0).2
      rw [show p + ((d + 1 : ℕ) : ℤ) = p + d + 1 by omega] at a1 ⊢
      omega
  obtain ⟨d', _, b1, b2⟩ := least (P := fun d' => pha (cR (p + d + d')) ≠ 1) 0 ⟨(c - p).toNat, Nat.zero_le _, fun e => by
    have := ((F (p + d + (c - p).toNat) (by omega)).2.1 e).1
    rw [show p + (d : ℤ) + ((c - p).toNat : ℤ) + 1 = c + d + 1 by omega, blank d] at this; exact absurd this (by decide)⟩
  have b3 : pha (cR (p + d + d')) = 2 := by
    cases d' with
    | zero => rw [show p + (d : ℤ) + ((0 : ℕ) : ℤ) = p + d by omega] at b1 ⊢; exact a3.resolve_left b1
    | succ d' =>
      have e0 : pha (cR (p + d + d')) = 1 := Classical.not_not.1 (b2 d' (Nat.zero_le _) (by omega))
      have := ((F (p + d + d') (by omega)).2.1 e0).2
      rw [show p + (d : ℤ) + ((d' + 1 : ℕ) : ℤ) = p + d + d' + 1 by omega] at b1 ⊢
      exact this.resolve_left b1
  have b4 : ∀ j : ℕ, pha (cR (p + d + d' + j)) = 2 := by
    intro j
    induction j with
    | zero => rw [show p + (d : ℤ) + d' + ((0 : ℕ) : ℤ) = p + d + d' by omega]; exact b3
    | succ j ih =>
      have := ((F (p + d + d' + j) (by omega)).2.2 ih).2
      rw [show p + (d : ℤ) + d' + ((j + 1 : ℕ) : ℤ) = p + d + d' + j + 1 by omega]; exact this
  refine ⟨p + d, p + d + d', by omega, by omega, fun x h1 h2 => ?_, fun x h1 h2 => ?_, fun x h1 => ?_⟩
  · have := ((F (x - 1) (by omega)).1 (by
      have := Classical.not_not.1 (a2 (x - 1 - p).toNat (Nat.zero_le _) (by omega))
      rwa [show p + ((x - 1 - p).toNat : ℤ) = x - 1 by omega] at this)).1
    rwa [show x - 1 + 1 = x by omega] at this
  · have := ((F (x - 1) (by omega)).2.1 (by
      have := Classical.not_not.1 (b2 (x - 1 - (p + d)).toNat (Nat.zero_le _) (by omega))
      rwa [show p + (d : ℤ) + ((x - 1 - (p + d)).toNat : ℤ) = x - 1 by omega] at this)).1
    rwa [show x - 1 + 1 = x by omega] at this
  · have := ((F (x - 1) (by omega)).2.2 (by
      have := b4 (x - 1 - (p + d + d')).toNat
      rwa [show p + (d : ℤ) + d' + ((x - 1 - (p + d + d')).toNat : ℤ) = x - 1 by omega] at this)).1
    rwa [show x - 1 + 1 = x by omega] at this

theorem cons {t' : ℤ → Fin 12} {τ : ℤ → ℕ} {z e a : ℤ} {c0 : ℕ} (hc0 : c0 ≤ 1) (hze : z ≤ e) (hea : e ≤ a) (h1 : ∀ x, a < x → A2.dR (τ x) (t' x).val c0 = c0)
    (h2 : ∀ x, z < x → x ≤ a → τ x = 2) (h3 : ∀ x, e < x → x ≤ a → t' x = 0) (h4 : ∀ x, z < x → x < e → t' x = 1 ∨ t' x = 6) (h5 : z < e → t' e = 0) :
    ∃ cR : ℤ → ℕ, (∀ x, z ≤ x → cR x < 247) ∧ (∀ x, z < x → cR (x - 1) = A2.dR (τ x) (t' x).val (cR x)) ∧ (∀ x, e ≤ x → cR x ≤ 1) ∧ (z < e → 1 ≤ cR z ∧ cR z < 7) := by
  have two : ∀ c : ℕ, c ≤ 1 → A2.dR 2 0 c = 1 := fun c hc => by
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · exact fw3.2.2.2.2.2.2.1
    · exact fw3.2.2.2.2.2.2.2
  obtain ⟨C, pC, eC⟩ := exL (fun X c => if X < -z then A2.dR (τ (-X)) (t' (-X)).val c else c0) (fun X c => (X ≤ -e → c ≤ 1) ∧ (-e < X → X ≤ -z → 1 ≤ c ∧ c < 7)) (-a) c0
    (fun X hX => ⟨fun _ => hc0, fun _ _ => by omega⟩) (fun X hX => by rw [ite_eq_left (by omega)]; exact h1 _ (by omega))
    (fun X c hX hc => by
      by_cases hz : X < -z
      · rw [ite_eq_left hz, h2 (-X) (by omega) (by omega)]
        by_cases k : X < -e
        · rw [h3 (-X) (by omega) (by omega)]
          have : A2.dR 2 (0 : Fin 12).val c = 1 := two c (hc.1 (by omega))
          rw [this]; exact ⟨fun _ => by omega, fun _ _ => by omega⟩
        · by_cases k2 : X = -e
          · rw [k2, Int.neg_neg, h5 (by omega)]
            have : A2.dR 2 (0 : Fin 12).val c = 1 := two c (hc.1 (by omega))
            rw [this]; exact ⟨fun _ => by omega, fun _ _ => by omega⟩
          · have c1 := hc.2 (by omega) (by omega)
            have w := fw3c ⟨c, c1.2⟩ c1.1
            refine ⟨fun _ => by omega, fun _ _ => ?_⟩
            rcases h4 (-X) (by omega) (by omega) with e | e <;> rw [e]
            · have := w.2; show 1 ≤ A2.dR 2 1 c ∧ A2.dR 2 1 c < 7
              simp only at this; omega
            · exact w.1
      · rw [ite_eq_right hz]; exact ⟨fun _ => hc0, fun _ _ => by omega⟩)
  refine ⟨fun x => C (-x), fun x hx => ?_, fun x hx => ?_, fun x hx => (pC (-x)).1 (by omega), fun hx => (pC (-z)).2 (by omega) (by omega)⟩
  · show C (-x) < 247
    by_cases k : e ≤ x
    · have := (pC (-x)).1 (by omega); omega
    · have := (pC (-x)).2 (by omega) (by omega); omega
  · have := eC (-x)
    show C (-(x - 1)) = _
    rw [show -(x - 1) = -x + 1 by omega, this, ite_eq_left (by omega), Int.neg_neg]

def Block (t : ℤ → Fin 12) (y e : ℤ) : Prop := y < e ∧ (t y = 1 ∨ t y = 6) ∧ (∀ x, y < x → x < e → t x = 1 ∨ t x = 6) ∧ t e = 0

theorem bloc {t' : ℤ → Fin 12} {e b : ℤ} (hp : ∀ x, e < x → pur3 (t' x)) (hs : ∀ x, e < x → b < x → t' x = 0) :
    (∀ x, e < x → t' x = 0) ∨ ∃ y e', e < y ∧ (∀ x, e < x → x < y → t' x = 0) ∧ Block t' y e' ∧ e' ≤ b + 1 := by
  by_cases h0 : ∀ x, e < x → t' x = 0
  · exact .inl h0
  · right
    obtain ⟨x, h0⟩ := Classical.not_forall.1 h0
    obtain ⟨hx, hx0⟩ := Classical.not_imp.1 h0
    obtain ⟨d, _, d1, d2⟩ := least (P := fun d => t' (e + 1 + d) ≠ 0) 0 ⟨(x - e - 1).toNat, Nat.zero_le _, by rw [show e + 1 + ((x - e - 1).toNat : ℤ) = x by omega]; exact hx0⟩
    have hy : e + 1 + (d : ℤ) ≤ b := by
      by_cases k : e + 1 + (d : ℤ) ≤ b
      · exact k
      · exact absurd (hs _ (by omega) (by omega)) d1
    obtain ⟨d', _, d3, d4⟩ := least (P := fun d' => t' (e + 1 + d + 1 + d') = 0) 0 ⟨(b + 1 - (e + 1 + d + 1)).toNat, Nat.zero_le _, hs _ (by omega) (by omega)⟩
    refine ⟨e + 1 + d, e + 1 + d + 1 + d', by omega, fun z z1 z2 => ?_, ⟨by omega, (hp _ (by omega)).resolve_left d1, fun z z1 z2 => ?_, d3⟩, ?_⟩
    · have := Classical.not_not.1 (d2 (z - e - 1).toNat (Nat.zero_le _) (by omega))
      rwa [show e + 1 + ((z - e - 1).toNat : ℤ) = z by omega] at this
    · have := d4 (z - (e + 1 + d + 1)).toNat (Nat.zero_le _) (by omega)
      rw [show e + 1 + (d : ℤ) + 1 + ((z - (e + 1 + d + 1)).toNat : ℤ) = z by omega] at this
      exact (hp z (by omega)).resolve_left this
    · by_cases k : e + 1 + (d : ℤ) + 1 + d' ≤ b + 1
      · exact k
      · exact absurd (hs (b + 1) (by omega) (by omega)) (by
          have := d4 (b + 1 - (e + 1 + d + 1)).toNat (Nat.zero_le _) (by omega)
          rwa [show e + 1 + (d : ℤ) + 1 + ((b + 1 - (e + 1 + d + 1)).toNat : ℤ) = b + 1 by omega] at this)

structure SweepData (q : ℕ → Fin 16) (h : ℕ → ℤ) (t : ℕ → ℤ → Fin 12) (p : ℤ) (n0 : ℕ) (b : ℤ) (m : ℕ) (y e : ℤ) : Prop where
  a1 : p + 1 < y
  a2 : Block (t n0) y e
  a3 : e ≤ b + 1
  a4 : t m y = t n0 y
  a8 : ∀ x, e < x → t m x = t n0 x
  a9 : t n0 y = 1 → h m ≤ y ∧ ∀ x, y ≤ x → t m x = t n0 x
  i : ∃ cL cR, A2.Inv (tY p y e) (q m) (h m) (t m) cL cR
def Res (h : ℕ → ℤ) (t : ℕ → ℤ → Fin 12) (p : ℤ) (n1 : ℕ) (b : ℤ) (m : ℕ) : Prop :=
  Sweeping (t n1) p ∨ ((∀ j, m ≤ j → j ≤ n1 → h j ≤ b + 1) ∧ ∀ x, b < x → t n1 x = 0)

theorem restart {n0 n1 : ℕ} {b : ℤ} (T : SweepInfo q h t p n0 n1 b) {m : ℕ} (hm : n0 < m) (hm1 : m ≤ n1) {e : ℤ} {cL : ℤ → ℕ} (hz : p < h m) (hze : h m ≤ e)
    (bL : ∀ x, x ≤ h m → cL x < 52) (eL : ∀ x, x < h m → cL (x + 1) = A2.dL (tau p x) (t m x).val (cL x))
    (h4 : ∀ x, h m < x → x < e → t m x = 1 ∨ t m x = 6) (h5 : h m < e → t m e = 0) (h8 : ∀ x, e < x → t m x = t n0 x)
    (hmem : ∀ cR : ℤ → ℕ, (∀ x, e ≤ x → cR x ≤ 1) → (h m < e → 1 ≤ cR (h m) ∧ cR (h m) < 7) → (∀ x, h m < x → x ≤ e → cR (x - 1) = A2.dR 2 (t m x).val (cR x)) → (∀ x, h m ≤ x → cR x < 247) →
      A2.mem (q m).val (t m (h m)).val 2 (cL (h m)) (cR (h m)) = true)
    (hs : ∀ y e', e < y → SweepData q h t p n0 b m y e' → Res h t p n1 b m) : Res h t p n1 b m := by
  have key : ∀ τ : ℤ → ℕ, (∀ x, x ≤ e → τ x = tau p x) → (∃ cR : ℤ → ℕ, (∀ x, h m ≤ x → cR x < 247) ∧ (∀ x, h m < x → cR (x - 1) = A2.dR (τ x) (t m x).val (cR x)) ∧ (∀ x, e ≤ x → cR x ≤ 1) ∧
      (h m < e → 1 ≤ cR (h m) ∧ cR (h m) < 7)) → ∃ cL cR, A2.Inv τ (q m) (h m) (t m) cL cR := by
    rintro τ h1 ⟨cR, c1, c2, c3, c4⟩
    refine ⟨cL, cR, bL, c1, fun x hx => ?_, c2, ?_⟩
    · rw [h1 x (by omega)]; exact eL x hx
    · rw [h1 _ hze, tau2 hz]
      exact hmem cR c3 c4 (fun x x1 x2 => by have := c2 x x1; rwa [h1 x x2, tau2 (by omega)] at this) c1
  rcases bloc (t' := t m) (e := e) (b := b) (fun x hx => by rw [h8 x hx]; exact T.pur x (by omega)) (fun x hx1 hx => by rw [h8 x hx1]; exact T.sup x hx) with h0 | ⟨y, e', y1, y2, y3, y4⟩
  · left
    exact sweeping_inf T hm hm1 (key (tau p) (fun _ _ => rfl) (cons (a := e) (c0 := 1) (Nat.le_refl _) hze (Int.le_refl _) (fun x hx => by
      rw [h0 x hx, tau2 (by omega)]; exact fw3.2.2.2.2.2.2.2) (fun x x1 x2 => tau2 (by omega)) (fun x x1 x2 => by omega) h4 h5))
  · refine hs y e' y1 ⟨by omega, ?_, y4, h8 y y1, fun x hx => h8 x (by have := y3.1; omega), fun _ => ⟨by omega, fun x hx => h8 x (by omega)⟩, ?_⟩
    · obtain ⟨z1, z2, z3, z4⟩ := y3
      exact ⟨z1, by rw [← h8 y y1]; exact z2, fun x x1 x2 => by rw [← h8 x (by omega)]; exact z3 x x1 x2, by rw [← h8 e' (by omega)]; exact z4⟩
    · obtain ⟨z1, z2, z3, z4⟩ := y3
      refine key (tY p y e') (fun x hx => tYtau (by omega) (by omega)) (cons (a := y - 1) (c0 := 0) (Nat.zero_le _) hze (by omega) (fun x hx => ?_) (fun x x1 x2 => tY2 (by omega) (by omega)) (fun x x1 x2 => y2 x x1 (by omega)) h4 h5)
      rcases Int.lt_trichotomy x y with k | k | k
      · omega
      · rw [k, tY3 (by omega)]; rcases z2 with k | k <;> rw [k]
        · exact fw3.2.2.2.2.1
        · exact fw3.2.2.2.2.2.1
      · rcases Int.lt_trichotomy x e' with k1 | k1 | k1
        · rw [tY4 (by omega) k k1]; rcases z3 x k k1 with k | k <;> rw [k]
          · exact fw3.2.2.1
          · exact fw3.2.2.2.1
        · rw [k1, tY5 (by omega) z1, z4]; exact fw3.2.1
        · rw [tY6 (by omega) z1 k1]; exact fw3.1 _
end M16x12.F
