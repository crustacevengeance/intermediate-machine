import IntermediateMachine.M16x12.Pairs
import IntermediateMachine.M16x12.Flip
/-! From this moment to the next overflow only `f` and `g` change left of the border, and no `g` is left. -/

namespace M16x12.F
open IntermediateMachine
variable {q : ℕ → Fin 16} {h : ℕ → ℤ} {t : ℕ → ℤ → Fin 12} {p : ℤ}

def Ctg (T : ℤ → Fin 12) (p : ℤ) : Prop := ∀ x y, y < x → x < p → T x = 0 → T y = 0

theorem withoutI {n0 n1 : ℕ} {b : ℤ} (T : SweepInfo q h t p n0 n1 b) : ∀ j, n0 ≤ j → j ≤ n1 → ∀ x, p < x → t j x ≠ 8 := by
  have P := pairsList T
  intro j
  induction j with
  | zero => intro h1 _ x hx e; have := T.pur x hx; rw [show n0 = 0 by omega, e] at this; rcases this with k | k | k <;> exact absurd k (by decide)
  | succ j ih =>
    intro h1 h2 x hx
    by_cases k : n0 = j + 1
    · intro e; have := T.pur x hx; rw [k, e] at this; rcases this with k | k | k <;> exact absurd k (by decide)
    · obtain ⟨y, mv, e1, ht, _⟩ := T.g.p_ j
      rw [ht]
      by_cases kx : x = h j
      · rw [ite_eq_left kx]
        by_cases kn : j = n0
        · have := T.g.ov n0 T.h0; rw [← kn] at this; omega
        · have w := (P j (by omega) (by omega)).1 (by omega)
          have := parI3 _ _ w.1 w.2
          rw [e1] at this
          exact of_decide_eq_true this
      · rw [ite_eq_right kx]; exact ih (by omega) (by omega) x hx

theorem ngFin {n0 n1 : ℕ} {b : ℤ} (T : SweepInfo q h t p n0 n1 b) {m : ℕ} (hm : n0 < m) (hm1 : m ≤ n1) (hh : h m = p + 1) (hs : (q m = 0 ∧ t m p = 8) ∨ (q m = 12 ∧ t m p = 10))
    (hc : ∀ x, x < p → t m x = 0 ∨ t m x = 6 ∨ t m x = 8 ∨ t m x = 11) (hct : Ctg (t m) p) : ∀ x, x < p → t n1 x ≠ 7 := by
  have P := pairsList T
  have hI := withoutI T m (by omega) hm1
  obtain ⟨a, c, ha, hc', fa, fc⟩ := T.g.f m
  rw [hh] at ha hc'
  have i0 : ∃ cL cR, ng.Inv (tau p) (q m) (h m) (t m) cL cR := by
    obtain ⟨L, pL, eL⟩ := exL (fun x k => if x < p then ng.dL 0 (t m x).val k else k) (fun x k => (k = 0 ∧ (x ≤ p → ∀ y, y < x → t m y = 0)) ∨ (k = 1 ∧ (x ≤ p → ∃ y, y < x ∧ t m y ≠ 0))) (min a p) 0
      (fun x hx => .inl ⟨rfl, fun _ y hy => fa y (by omega)⟩) (fun x hx => by rw [ite_eq_left (by omega), fa x (by omega)]; exact ng3.1)
      (fun x k hx hk => by
        by_cases hp : x < p
        · rw [ite_eq_left hp]
          rcases hc x hp with z | z
          · rw [z]
            rcases hk with ⟨rfl, k2⟩ | ⟨_, k2⟩
            · exact .inl ⟨ng3.1, fun _ y hy => by
                by_cases ky : y = x
                · rw [ky]; exact z
                · exact k2 (by omega) y (by omega)⟩
            · obtain ⟨y, y1, y2⟩ := k2 (by omega)
              exact absurd (hct x y y1 hp z) y2
          · right
            have n0 : t m x ≠ 0 := by rcases z with z | z | z <;> rw [z] <;> decide
            have := ng3.2.1 _ z
            refine ⟨?_, fun _ => ⟨x, by omega, n0⟩⟩
            rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact this.1
            · exact this.2
        · rw [ite_eq_right hp]
          rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact .inl ⟨rfl, fun _ => by omega⟩
          · exact .inr ⟨rfl, fun _ => by omega⟩)
    obtain ⟨R, pR, eR⟩ := exL (fun X k => if X < -p then ng.dR 2 (t m (-X)).val k else 0) (fun _ k => k < 3) (-(max c p + 1)) 0 (fun _ _ => by omega)
      (fun X hX => by rw [ite_eq_left (by omega), fc _ (by omega)]; exact ng6.1)
      (fun X k _ hk => by
        show (if X < -p then ng.dR 2 (t m (-X)).val k else 0) < 3
        by_cases hz : X < -p
        · rw [ite_eq_left hz]; exact ng5 _ ⟨k, by omega⟩ (hI _ (by omega)) hk
        · rw [ite_eq_right hz]; omega)
    have hLp : L p = 0 ∨ L p = 1 := by rcases pL p with z | z; exact .inl z.1; exact .inr z.1
    have c34 : ng.dL 1 (t m p).val (L p) = 3 ∨ ng.dL 1 (t m p).val (L p) = 4 := by
      rcases hs with ⟨_, s2⟩ | ⟨_, s2⟩ <;> rw [s2]
      · left; rcases hLp with z | z <;> rw [z]
        · exact ng3.2.2.1
        · exact ng3.2.2.2.1
      · right; rcases hLp with z | z <;> rw [z]
        · exact ng3.2.2.2.2.1
        · exact ng3.2.2.2.2.2
    refine ⟨fun x => if x ≤ p then L x else ng.dL 1 (t m p).val (L p), fun x => R (-x), fun x _ => ?_, fun x _ => Nat.lt_trans (pR _) (by decide), fun x hx => ?_, fun x hx => ?_, ?_⟩
    · show (if x ≤ p then L x else ng.dL 1 (t m p).val (L p)) < 27
      split
      · rcases pL x with z | z <;> omega
      · omega
    · rw [hh] at hx
      show (if x + 1 ≤ p then L (x + 1) else ng.dL 1 (t m p).val (L p)) = ng.dL _ _ (if x ≤ p then L x else ng.dL 1 (t m p).val (L p))
      rw [ite_eq_left (c := x ≤ p) (by omega)]
      by_cases kx : x = p
      · rw [ite_eq_right (by omega), kx, tau1]
      · rw [ite_eq_left (by omega), tau0 (by omega), eL x, ite_eq_left (by omega)]
    · rw [hh] at hx
      have := eR (-x)
      show R (-(x - 1)) = _
      rw [show -(x - 1) = -x + 1 by omega, this, ite_eq_left (by omega), Int.neg_neg, tau2 (by omega)]
    · rw [hh, tau2 (by omega)]
      show ng.mem _ _ 2 (if p + 1 ≤ p then L (p + 1) else ng.dL 1 (t m p).val (L p)) _ = true
      rw [ite_eq_right (by omega)]
      have w := ng6.2 (t m (p + 1)) ⟨R (-(p + 1)), by have := pR (-(p + 1)); omega⟩ (pR _)
      rcases hs with ⟨s1, s2⟩ | ⟨s1, s2⟩
      · have : ng.dL 1 (t m p).val (L p) = 3 := by rw [s2]; rcases hLp with z | z <;> rw [z]; exact ng3.2.2.1; exact ng3.2.2.2.1
        rw [this, s1]; exact w.1
      · have : ng.dL 1 (t m p).val (L p) = 4 := by rw [s2]; rcases hLp with z | z <;> rw [z]; exact ng3.2.2.2.2.1; exact ng3.2.2.2.2.2
        rw [this, s1]; exact w.2
  obtain ⟨cL, cR, i⟩ := Aut.inv_until ng_chk (tau_lt p) (tau_nx p) (fun n _ => T.g.p_ n) i0 n1 hm1 (fun k k1 k2 cL cR i => by
    have a1 := okp_true T.g (T.hno k (by omega) k2)
    have a2 := P k (by omega) k2
    unfold okn
    rw [a1]
    rcases Int.lt_trichotomy (h k) p with z | z | z
    · rw [tau0 z]; rfl
    · rw [z, tau1, a2.2.1 z]; rfl
    · rw [tau2 z, (a2.1 z).1]
      have : (Nat.beq (q k).val 8 && ngFst.any (Nat.beq (cL (h k)))) = false := by
        by_cases z1 : h k = p + 1
        · rw [show Nat.beq (q k).val 8 = false from beqF (fun e => a2.2.2 z1 (Fin.ext e))]; rfl
        · have e := i.eL (h k - 1) (by omega)
          rw [show h k - 1 + 1 = h k by omega, tau2 (by omega)] at e
          have b := i.bL (h k - 1) (by omega)
          rw [e, ng7 _ ⟨_, b⟩, Bool.and_false]
      rw [this]; rfl)
  have hp1 := T.g.ov n1 T.h1
  have im := i.m
  rw [T.h1.1, T.h1.2, hp1, tau1] at im
  have l0 := ng1 ⟨_, i.bL p (by omega)⟩ ⟨_, by have b : cR p < 14 := i.bR p (by omega); omega⟩ im
  have key : ∀ d : ℕ, cL (p - d) ≤ 1 := by
    intro d
    induction d with
    | zero => rw [show p - ((0 : ℕ) : ℤ) = p by omega]; exact l0
    | succ d ih =>
      have e := i.eL (p - (d + 1 : ℕ)) (by omega)
      rw [show p - ((d + 1 : ℕ) : ℤ) + 1 = p - d by omega, tau0 (by omega)] at e
      rw [e] at ih
      exact (ng2 _ ⟨_, i.bL _ (by omega)⟩ ih).2
  intro x hx
  have e := i.eL x (by omega)
  have k := key (p - (x + 1)).toNat
  rw [show p - ((p - (x + 1)).toNat : ℤ) = x + 1 by omega, e, tau0 hx] at k
  exact (ng2 _ ⟨_, i.bL x (by omega)⟩ k).1

theorem deadG (hp : ∀ n, StepAt q h t n) {m : ℕ} (hq : q m = 6) (h0 : t m (h m) = 0) (hc : clp (t m (h m - 1))) : ∀ n, m < n → q n = 8 := by
  have tab : M 6 0 = some (4, false, 8) ∧ M 8 4 = some (4, false, 8) ∧ M 8 0 = some (8, true, 8) ∧ M 8 6 = some (8, true, 8) ∧ M 8 11 = some (11, true, 8) ∧ M 8 7 = none ∧ M 8 8 = none := by decide +kernel
  have key : ∀ d, q (m + 1 + d) = 8 ∧ t (m + 1 + d) (h m) = 4 ∧ clp (t (m + 1 + d) (h m - 1)) ∧ (h (m + 1 + d) = h m ∨ h (m + 1 + d) = h m - 1) := by
    intro d
    induction d with
    | zero =>
      obtain ⟨y, mv, e1, ht, hh⟩ := hp m
      rw [hq, h0, tab.1] at e1
      obtain ⟨rfl, rfl, e3⟩ : (4 : Fin 12) = y ∧ false = mv ∧ 8 = q (m + 1) := by have := Option.some.inj e1; simpa only [Prod.mk.injEq] using this
      rw [ite_eq_right (by decide)] at hh
      exact ⟨e3.symm, by rw [Nat.add_zero, ht, ite_eq_left rfl], by rw [Nat.add_zero, ht, ite_eq_right (by omega)]; exact hc, .inr hh⟩
    | succ d ih =>
      obtain ⟨i1, i2, i3, i4⟩ := ih
      obtain ⟨y, mv, e1, ht, hh⟩ := hp (m + 1 + d)
      rw [show m + 1 + (d + 1) = m + 1 + d + 1 by omega]
      rcases i4 with k | k
      · rw [i1, k, i2, tab.2.1] at e1
        obtain ⟨rfl, rfl, e3⟩ : (4 : Fin 12) = y ∧ false = mv ∧ 8 = q (m + 1 + d + 1) := by have := Option.some.inj e1; simpa only [Prod.mk.injEq] using this
        rw [ite_eq_right (by decide), k] at hh
        rw [k] at ht
        exact ⟨e3.symm, by rw [ht, ite_eq_left rfl], by rw [ht, ite_eq_right (by omega)]; exact i3, .inr hh⟩
      · rw [i1, k] at e1
        have : clp y ∧ true = mv ∧ 8 = q (m + 1 + d + 1) := by
          rcases i3 with z | z | z | z | z <;> rw [z] at e1
          · rw [tab.2.2.1] at e1; have := Option.some.inj e1; simp only [Prod.mk.injEq] at this; exact ⟨by rw [← this.1]; exact .inr (.inr (.inr (.inl rfl))), this.2⟩
          · rw [tab.2.2.2.1] at e1; have := Option.some.inj e1; simp only [Prod.mk.injEq] at this; exact ⟨by rw [← this.1]; exact .inr (.inr (.inr (.inl rfl))), this.2⟩
          · rw [tab.2.2.2.2.2.1] at e1; cases e1
          · rw [tab.2.2.2.2.2.2] at e1; cases e1
          · rw [tab.2.2.2.2.1] at e1; have := Option.some.inj e1; simp only [Prod.mk.injEq] at this; exact ⟨by rw [← this.1]; exact .inr (.inr (.inr (.inr rfl))), this.2⟩
        obtain ⟨e2, rfl, e3⟩ := this
        rw [ite_eq_left rfl, k] at hh
        rw [k] at ht
        exact ⟨e3.symm, by rw [ht, ite_eq_right (by omega)]; exact i2, by rw [ht, ite_eq_left rfl]; exact e2, .inl (by omega)⟩
  intro n hn
  have := (key (n - (m + 1))).1
  rwa [show m + 1 + (n - (m + 1)) = n by omega] at this

theorem eqv_trans {a b c : Fin 12} (h1 : eqv a b) (h2 : eqv b c) : eqv a c := by
  rcases h1 with rfl | ⟨a1, a2⟩
  · exact h2
  · rcases h2 with rfl | ⟨_, b2⟩
    · exact .inr ⟨a1, a2⟩
    · exact .inr ⟨a1, b2⟩
def eqb (a b : Fin 12) : Bool := a == b || ((a == 6 || a == 7) && (b == 6 || b == 7))
theorem eqb_eqv : ∀ a b : Fin 12, eqb a b = true → (a = b ∨ ((a = 6 ∨ a = 7) ∧ (b = 6 ∨ b = 7))) := by decide +kernel
theorem tabZ : ∀ (q : Fin 16) (s : Fin 12), (q = 1 ∨ q = 6 ∨ q = 11 ∨ q = 12) → (s = 0 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 11) → (q = 6 ∧ s = 0) ∨
    (M q s).elim true (fun e => (eqb e.1 s && decide (e.2.2 = 1 ∨ e.2.2 = 6 ∨ e.2.2 = 11 ∨ e.2.2 = 12)) || (!e.2.1 && decide (e.2.2 = 10 ∨ e.2.2 = 14)) || decide (e.1 = 10)) = true := by decide +kernel
theorem tabD : ∀ (q : Fin 16), q ≠ 14 → (M q 10).elim true (fun e => decide (e.1 = 10) && (e.2.1 || decide (e.2.2 = 6 ∨ e.2.2 = 11))) = true := by decide +kernel

theorem left3 {n0 n1 : ℕ} {b : ℤ} (T : SweepInfo q h t p n0 n1 b) {m : ℕ} (hm : n0 < m) (hm1 : m ≤ n1) (h10 : t m p = 10) (hq : h m < p → q m = 12) (hcl : ∀ x, x < p → clp (t m x)) :
    ∀ x, x < p → eqv (t n1 x) (t m x) := by
  have clEnd := (sweeping T.g T.h0 T.hl T.hn T.h1 T.hno).1
  have hp1 := T.g.ov n1 T.h1
  have key : ∀ d, m + d ≤ n1 → t (m + d) p = 10 ∧ (∀ x, x < p → eqv (t (m + d) x) (t m x)) ∧ (h (m + d) < p → q (m + d) = 1 ∨ q (m + d) = 6 ∨ q (m + d) = 11 ∨ q (m + d) = 12) := by
    intro d
    induction d with
    | zero => intro _; exact ⟨h10, fun _ _ => .inl rfl, fun z => .inr (.inr (.inr (hq z)))⟩
    | succ d ih =>
      intro hd
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      obtain ⟨y, mv, e1, ht, hh⟩ := T.g.p_ (m + d)
      rw [show m + (d + 1) = m + d + 1 by omega]
      rcases Int.lt_trichotomy (h (m + d)) p with k | k | k
      · have cl := eqv_cl (i2 _ k) (hcl _ k)
        rcases tabZ _ _ (i3 k) cl with z | z
        ·
          exfalso
          have := deadG T.g.p_ z.1 z.2 (eqv_cl (i2 _ (by omega)) (hcl _ (by omega))) n1 (by omega)
          rw [T.h1.1] at this; exact absurd this (by decide)
        · rw [e1] at z
          have z : ((eqb y (t (m + d) (h (m + d))) && decide (q (m + d + 1) = 1 ∨ q (m + d + 1) = 6 ∨ q (m + d + 1) = 11 ∨ q (m + d + 1) = 12)) || (!mv && decide (q (m + d + 1) = 10 ∨ q (m + d + 1) = 14)) || decide (y = 10)) = true := z
          simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at z
          rcases z with (⟨z1, z2⟩ | ⟨z1, z2⟩) | z
          · refine ⟨by rw [ht, ite_eq_right (by omega)]; exact i1, fun x hx => ?_, fun _ => of_decide_eq_true z2⟩
            rw [ht]; by_cases kx : x = h (m + d)
            · rw [ite_eq_left kx]; exact eqv_trans (eqb_eqv _ _ z1) (by rw [kx]; exact i2 _ k)
            · rw [ite_eq_right kx]; exact i2 x hx
          · exfalso
            rw [z1, ite_eq_right (by decide)] at hh
            obtain ⟨_, _, ii⟩ := prot T.g T.h0 T.hl T.hno (m + d + 1) (by omega) (by omega)
            have w := (prot_use ii).2.1 (by omega)
            rcases of_decide_eq_true z2 with r | r <;> rw [r] at w <;> exact absurd w (by decide)
          · exfalso
            have y10 : y = 10 := of_decide_eq_true z
            have a1 : t (m + d + 1) (h (m + d)) = 10 := by rw [ht, ite_eq_left rfl, y10]
            have a2 := T.g.dies k a1 (n1 - (m + d + 1))
            rw [show m + d + 1 + (n1 - (m + d + 1)) = n1 by omega] at a2
            have a3 := clEnd _ k
            rw [a2] at a3
            rcases a3 with r | r | r | r | r <;> exact absurd r (by decide)
      · have q14 : q (m + d) ≠ 14 := fun e => T.hno (m + d) (by omega) (by omega) ⟨e, by rw [k]; exact i1⟩
        have z := tabD _ q14
        rw [k, i1] at e1
        rw [e1] at z
        have z : (decide (y = 10) && (mv || decide (q (m + d + 1) = 6 ∨ q (m + d + 1) = 11))) = true := z
        rw [Bool.and_eq_true, Bool.or_eq_true] at z
        have y10 := of_decide_eq_true z.1
        refine ⟨by rw [ht, ite_eq_left k.symm, y10], fun x hx => by rw [ht, ite_eq_right (by omega)]; exact i2 x hx, fun hz => ?_⟩
        rcases z.2 with r | r
        · rw [r, ite_eq_left rfl] at hh; omega
        · rcases of_decide_eq_true r with r | r
          · exact .inr (.inl r)
          · exact .inr (.inr (.inl r))
      · refine ⟨by rw [ht, ite_eq_right (by omega)]; exact i1, fun x hx => by rw [ht, ite_eq_right (by omega)]; exact i2 x hx, fun hz => ?_⟩
        rw [hh] at hz; split at hz <;> omega
  have := (key (n1 - m) (by omega)).2.1
  rwa [show m + (n1 - m) = n1 by omega] at this
end M16x12.F
