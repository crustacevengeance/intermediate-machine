import IntermediateMachine.M16x12.PhaseBound
import IntermediateMachine.M16x12.Facts33b
/-! First phase of a sweep: the counts. -/

namespace M16x12.F
open IntermediateMachine
variable {q : ℕ → Fin 16} {h : ℕ → ℤ} {t : ℕ → ℤ → Fin 12} {p : ℤ}

theorem dead9 (hp : ∀ n, StepAt q h t n) {m n1 : ℕ} (hm : m ≤ n1) (h1 : h n1 = p) {τ : ℤ → ℕ} (hτ : Tag p τ) {cL cR : ℤ → ℕ} (i : A6.Inv τ (q m) (h m) (t m) cL cR)
    (h3 : τ (h m) = 3) (hr : cR (h m) = 0) (hmem : ∀ r : Fin 4, 1 ≤ r.val → A9.mem (q m).val (t m (h m)).val 3 (cL (h m)) r.val = true) : False := by
  rcases hτ with rfl | ⟨y, e, a1, by1, rfl⟩
  · have := tau_lt p (h m); omega
  have hy : h m = y := by
    unfold tY at h3; revert h3
    repeat' split
    all_goals omega
  have blk0 : ∀ d : ℕ, y + d < e → cR (y + d) = 0 ∧ (0 < d → t m (y + d) = 1 ∨ t m (y + d) = 6) := by
    intro d
    induction d with
    | zero => intro _; rw [show y + ((0 : ℕ) : ℤ) = y by omega, ← hy]; exact ⟨hr, fun h => by omega⟩
    | succ d ih =>
      intro hd
      have e1 := i.eR (y + (d + 1 : ℕ)) (by omega)
      rw [show y + ((d + 1 : ℕ) : ℤ) - 1 = y + d by omega, (ih (by omega)).1, tY4 (by omega) (by omega) hd] at e1
      have := (kc5 _ ⟨_, i.bR (y + (d + 1 : ℕ)) (by omega)⟩).1 e1.symm
      exact ⟨congrArg Fin.val this.2, fun _ => this.1⟩
  have h4 : ∀ x, y < x → x < e → t m x = 1 ∨ t m x = 6 := fun x x1 x2 => by
    have := (blk0 (x - y).toNat (by omega)).2 (by omega); rwa [show y + ((x - y).toNat : ℤ) = x by omega] at this
  have h5 : t m e = 0 := by
    have e1 := i.eR e (by omega)
    have b1 := i.bR (e - 1) (by omega)
    rw [e1, tY5 (by omega) by1] at b1
    exact (kc5 _ ⟨_, i.bR e (by omega)⟩).2 b1
  have i0 : ∃ cL cR, A9.Inv (tY p y e) (q m) (h m) (t m) cL cR := by
    obtain ⟨C, pC, eC⟩ := exL (fun X c => if X < -y then A9.dR (tY p y e (-X)) (t m (-X)).val c else 1) (fun X c => (X ≤ -e → c = 0) ∧ (-e < X → X ≤ -y → 1 ≤ c ∧ c < 4) ∧ c < 4) (-e) 0
      (fun X hX => ⟨fun _ => rfl, fun _ _ => by omega, by omega⟩) (fun X hX => by rw [ite_eq_left (by omega), tY6 (by omega) by1 (by omega)]; exact kc3.1 _)
      (fun X c hX hc => by
        by_cases hz : X < -y
        · rw [ite_eq_left hz]
          by_cases k2 : X = -e
          · rw [hc.1 (by omega), k2, Int.neg_neg, tY5 (by omega) by1, h5]
            have : A9.dR 5 (0 : Fin 12).val 0 = 1 := kc3.2.1
            rw [this]; exact ⟨fun _ => by omega, fun _ _ => by omega, by omega⟩
          · have c1 := hc.2.1 (by omega) (by omega)
            have w := kc3.2.2 ⟨c, c1.2⟩ c1.1
            rw [tY4 (by omega) (by omega) (by omega)]
            rcases h4 (-X) (by omega) (by omega) with e | e <;> rw [e]
            · exact ⟨fun _ => by omega, fun _ _ => w.1, w.1.2⟩
            · exact ⟨fun _ => by omega, fun _ _ => w.2, w.2.2⟩
        · rw [ite_eq_right hz]; exact ⟨fun _ => by omega, fun _ _ => by omega, by omega⟩)
    refine ⟨cL, fun x => C (-x), i.bL, fun x hx => Nat.lt_trans (pC (-x)).2.2 (by decide), fun x hx => ?_, fun x hx => ?_, ?_⟩
    · have e1 := i.eL x hx
      rw [tYtau (by omega) (by omega)] at e1 ⊢
      rw [kc2 ⟨_, tau_lt p x⟩ _ ⟨_, i.bL x (by omega)⟩ (by have := i.bL (x + 1) (by omega); rw [e1] at this; exact this)]
      exact e1
    · have := eC (-x)
      show C (-(x - 1)) = _
      rw [show -(x - 1) = -x + 1 by omega, this, ite_eq_left (by omega), Int.neg_neg]
    · rw [h3]
      have := (pC (-(h m))).2.1 (by omega) (by omega)
      exact hmem ⟨_, this.2⟩ this.1
  obtain ⟨cL1, cR1, i⟩ := AutS.inv_until comp33.2.2 A9_chk (tY_lt p y e) (tY_nx a1 by1) (fun n _ => hp n) i0 n1 hm (fun _ _ _ _ _ _ => rfl)
  have im := i.m
  rw [h1, tYtau (by omega) (by omega), tau1] at im
  exact rrow0 (kc4 _ _ ⟨_, i.bL p (by omega)⟩) im

theorem toward6 (g : Bd q h t p) {m : ℕ} {τ : ℤ → ℕ} (hτ : Tag p τ) (hq : q m = 1) (hh : h m = p) (h8 : t m p = 8) (hcl : ∀ x, x < p → clp (t m x))
    {cL cR : ℤ → ℕ} (i : A7.Inv τ (q m) (h m) (t m) cL cR) : ∃ cL cR, A6.Inv τ (q m) (h m) (t m) cL cR := by
  have im := i.m
  rw [hq, hh, h8, hτ.pp] at im
  have k := kg3 ⟨_, i.bL p (by omega)⟩ ⟨_, i.bR p (by omega)⟩ im
  have mk : ∀ (a : ℤ) (c0 : ℕ), p ≤ a → c0 < 278 → (∀ x, a ≤ x → rl (cR x) c0 = true) → (∀ x, a < x → A6.dR (τ x) (t m x).val c0 = c0) → ∃ cL cR, A6.Inv τ (q m) (h m) (t m) cL cR := by
    intro a c0 ha hc0 h1 h2
    obtain ⟨C, pC, eC⟩ := exL (fun X c => if X < -p then A6.dR (τ (-X)) (t m (-X)).val c else c0) (fun X c => c < 278 ∧ (X ≤ -p → rl (cR (-X)) c = true)) (-a) c0
      (fun X hX => ⟨hc0, fun _ => h1 _ (by omega)⟩) (fun X hX => by rw [ite_eq_left (by omega)]; exact h2 _ (by omega))
      (fun X c hX hc => by
        by_cases hz : X < -p
        · rw [ite_eq_left hz]
          have e1 := i.eR (-X) (by omega)
          have b1 := i.bR (-X - 1) (by omega)
          rw [e1] at b1
          have w := kr2 _ _ _ c (hτ.lt (-X)) (Fin.isLt (t m (-X))) (hτ.w (by omega)) (hc.2 (by omega)) b1
          refine ⟨w.2, fun _ => ?_⟩
          rw [show -(X + 1) = -X - 1 by omega, e1]; exact w.1
        · rw [ite_eq_right hz]; exact ⟨hc0, fun _ => by omega⟩)
    refine ⟨fun x => 0, fun x => C (-x), fun x _ => by decide, fun x _ => (pC (-x)).1, fun x hx => ?_, fun x hx => ?_, ?_⟩
    · rw [hτ.z (by omega)]; exact (kt1.2.2 _ (hcl x (by omega))).symm
    · have := eC (-x)
      show C (-(x - 1)) = _
      rw [show -(x - 1) = -x + 1 by omega, this, ite_eq_left (by omega), Int.neg_neg]
    · rw [hq, hh, h8, hτ.pp]
      have r := (pC (-p)).2 (Int.le_refl _)
      rw [Int.neg_neg] at r
      exact kr3 _ _ k.2.1 k.2.2 r
  rcases hτ with rfl | ⟨y, e, a1, by1, rfl⟩
  · obtain ⟨_, c, _, hc, _, fc⟩ := g.f m
    refine mk c 1 (by omega) (by decide) (fun x hx => ?_) (fun x hx => ?_)
    · have e1 := i.eR (x + 1) (by omega)
      rw [show x + 1 - 1 = x by omega, tau2 (by omega), fc _ (by omega)] at e1
      have b1 := i.bR x (by omega)
      rw [e1] at b1 ⊢
      have : A7.dR 2 (0 : Fin 12).val (cR (x + 1)) = 1 := kg5 ⟨_, i.bR (x + 1) (by omega)⟩ b1
      rw [this]; exact kr1.2
    · rw [tau2 (by omega), fc _ (by omega)]; exact kg7
  · have ge4 : ∀ x, y < x → 4 ≤ tY p y e x := fun x hx => by
      unfold tY
      repeat' split
      all_goals omega
    refine mk y 0 (by omega) (by decide) (fun x hx => ?_) (fun x hx => ?_)
    · have e1 := i.eR (x + 1) (by omega)
      rw [show x + 1 - 1 = x by omega] at e1
      have b1 := i.bR x (by omega)
      rw [e1] at b1 ⊢
      rw [(kg6 ⟨_, tY_lt p y e (x + 1)⟩ _ ⟨_, i.bR (x + 1) (by omega)⟩ (ge4 _ (by omega)) b1).1]; exact kr1.1
    · have e1 := i.eR x (by omega)
      have b1 := i.bR (x - 1) (by omega)
      rw [e1] at b1
      exact (kg6 ⟨_, tY_lt p y e x⟩ _ ⟨_, i.bR x (by omega)⟩ (ge4 _ hx) b1).2

def isg (s : Fin 12) : ℕ := if s = 7 then 1 else 0
def rkf (s : Fin 12) : ℕ := rk s.val
def eqv (a b : Fin 12) : Prop := a = b ∨ ((a = 6 ∨ a = 7) ∧ (b = 6 ∨ b = 7))
def gs (s : Fin 12) : Prop := s = 7 ∨ s = 11

def Phi (t : ℤ → Fin 12) (s b : ℤ) : ℕ := total rkf t s (b + 1 - s).toNat

structure Ga (q : ℕ → Fin 16) (h : ℕ → ℤ) (t : ℕ → ℤ → Fin 12) (p : ℤ) (n0 j : ℕ) : Prop where
  e : ∀ x, x < p → eqv (t j x) (t n0 x)
  z : h j < p → (∀ y, h j < y → y < p → gs (t j y)) ∧ ((q j = 1 ∧ gs (t j (h j))) ∨ q j = 11)

theorem tabL : M 11 0 = some (0, true, 12) ∧ M 11 6 = some (7, true, 1) ∧ M 11 7 = some (7, false, 11) ∧ M 11 8 = some (8, true, 12) ∧ M 11 11 = some (11, false, 11) ∧
    M 1 7 = some (7, true, 1) ∧ M 1 11 = some (11, true, 1) := by decide +kernel
theorem eqv_cl {a b : Fin 12} (h : eqv a b) (hb : clp b) : clp a := by
  rcases h with rfl | ⟨h | h, _⟩
  · exact hb
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))

theorem gaStep (hp : ∀ n, StepAt q h t n) {n0 j : ℕ} (hl : ∀ x, x < p → clp (t n0 x)) (G : Ga q h t p n0 j) (hz : h j < p) (h12 : q (j + 1) ≠ 12) (a : ℤ) (D : ℕ) :
    Ga q h t p n0 (j + 1) ∧ h (j + 1) ≤ p ∧ (∀ x, p ≤ x → t (j + 1) x = t j x) ∧
      ((q j = 1 ∧ q (j + 1) = 1 ∧ total isg (t (j + 1)) a D = total isg (t j) a D) ∨ (q j = 11 ∧ q (j + 1) = 11 ∧ total isg (t (j + 1)) a D = total isg (t j) a D) ∨
        (q j = 11 ∧ q (j + 1) = 1 ∧ total isg (t (j + 1)) a D ≤ total isg (t j) a D + 1)) := by
  obtain ⟨y, mv, e1, ht, hh⟩ := hp j
  obtain ⟨g1, g2⟩ := G.z hz
  have right : ∀ x, p ≤ x → t (j + 1) x = t j x := fun x hx => by rw [ht, ite_eq_right (by omega)]
  have same : y = t j (h j) → t (j + 1) = t j := fun e => funext fun x => by
    rw [ht]; by_cases k : x = h j
    · rw [ite_eq_left k, k, e]
    · rw [ite_eq_right k]
  rcases g2 with ⟨q1, g3⟩ | q11
  · have : y = t j (h j) ∧ mv = true ∧ q (j + 1) = 1 := by
      rcases g3 with k | k <;> rw [q1, k] at e1 <;> rw [k]
      · rw [tabL.2.2.2.2.2.1] at e1; have := Option.some.inj e1; simp only [Prod.mk.injEq] at this; exact ⟨this.1.symm, this.2.1.symm, this.2.2.symm⟩
      · rw [tabL.2.2.2.2.2.2] at e1; have := Option.some.inj e1; simp only [Prod.mk.injEq] at this; exact ⟨this.1.symm, this.2.1.symm, this.2.2.symm⟩
    obtain ⟨e2, rfl, e3⟩ := this
    have s := same e2
    rw [ite_eq_left rfl] at hh
    refine ⟨⟨by rw [s]; exact G.e, fun hz2 => ?_⟩, by omega, right, .inl ⟨q1, e3, by rw [s]⟩⟩
    rw [s]
    exact ⟨fun z z1 z2 => g1 z (by omega) z2, .inl ⟨e3, by rw [hh]; exact g1 _ (by omega) (by omega)⟩⟩
  · rw [q11] at e1
    rcases eqv_cl (G.e _ hz) (hl _ hz) with k | k | k | k | k <;> rw [k] at e1
    · rw [tabL.1] at e1; have := Option.some.inj e1; simp only [Prod.mk.injEq] at this; exact absurd this.2.2.symm h12
    · rw [tabL.2.1] at e1
      obtain ⟨rfl, rfl, e3⟩ : (7 : Fin 12) = y ∧ true = mv ∧ 1 = q (j + 1) := by have := Option.some.inj e1; simpa only [Prod.mk.injEq] using this
      rw [ite_eq_left rfl] at hh
      refine ⟨⟨fun x hx => ?_, fun hz2 => ⟨fun z z1 z2 => ?_, .inl ⟨e3.symm, ?_⟩⟩⟩, by omega, right, .inr (.inr ⟨q11, e3.symm, ?_⟩)⟩
      · rw [ht]; by_cases kx : x = h j
        · rw [ite_eq_left kx]
          have := G.e x hx
          rw [kx, k] at this
          rw [kx]
          rcases this with j | ⟨_, j⟩
          · exact .inr ⟨.inr rfl, .inl j.symm⟩
          · exact .inr ⟨.inr rfl, j⟩
        · rw [ite_eq_right kx]; exact G.e x hx
      · rw [ht, ite_eq_right (by omega)]; exact g1 z (by omega) z2
      · rw [ht, ite_eq_right (by omega)]; exact g1 _ (by omega) hz2
      · by_cases w : a ≤ h j ∧ h j < a + D
        · have := total_upd (φ := isg) ht (a := a) D w.1 w.2
          have i7 : isg 7 = 1 := rfl
          omega
        · rw [total_congr D (fun x x1 x2 => by rw [ht, ite_eq_right (by omega)])]; omega
    · rw [tabL.2.2.1] at e1
      obtain ⟨rfl, rfl, e3⟩ : (7 : Fin 12) = y ∧ false = mv ∧ 11 = q (j + 1) := by have := Option.some.inj e1; simpa only [Prod.mk.injEq] using this
      rw [ite_eq_right (by decide)] at hh
      have s := same k.symm
      refine ⟨⟨by rw [s]; exact G.e, fun _ => ⟨fun z z1 z2 => ?_, .inr e3.symm⟩⟩, by omega, right, .inr (.inl ⟨q11, e3.symm, by rw [s]⟩)⟩
      rw [s]
      by_cases kz : z = h j
      · rw [kz]; exact .inl k
      · exact g1 z (by omega) z2
    · rw [tabL.2.2.2.1] at e1; have := Option.some.inj e1; simp only [Prod.mk.injEq] at this; exact absurd this.2.2.symm h12
    · rw [tabL.2.2.2.2.1] at e1
      obtain ⟨rfl, rfl, e3⟩ : (11 : Fin 12) = y ∧ false = mv ∧ 11 = q (j + 1) := by have := Option.some.inj e1; simpa only [Prod.mk.injEq] using this
      rw [ite_eq_right (by decide)] at hh
      have s := same k.symm
      refine ⟨⟨by rw [s]; exact G.e, fun _ => ⟨fun z z1 z2 => ?_, .inr e3.symm⟩⟩, by omega, right, .inr (.inl ⟨q11, e3.symm, by rw [s]⟩)⟩
      rw [s]
      by_cases kz : z = h j
      · rw [kz]; exact .inr k
      · exact g1 z (by omega) z2
end M16x12.F
