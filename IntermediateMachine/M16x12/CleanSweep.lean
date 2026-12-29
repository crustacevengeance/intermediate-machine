import IntermediateMachine.M16x12.Climb
import IntermediateMachine.M16x12.Checks16
import IntermediateMachine.M16x12.LeftClean
/-! The clean sweep: with a fixed border and a clean left at an overflow, the left is clean again at the next one. -/

namespace M16x12.F
open IntermediateMachine
variable {q : ℕ → Fin 16} {h : ℕ → ℤ} {t : ℕ → ℤ → Fin 12} {p : ℤ}

def clp (s : Fin 12) : Prop := s = 0 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 11

def Barr (t : ℤ → Fin 12) (p x : ℤ) : Prop := ∃ v, p ≤ v ∧ v < x ∧ (t v = 3 ∨ t v = 4 ∨ t v = 8) ∧ ∀ z, v < z → z < x → t z ≠ 0

theorem okp_true (g : Bd q h t p) {n : ℕ} (hov : ¬ Ov q h t n) : okp (q n).val (t n (h n)).val (tau p (h n)) = true := by
  unfold okp
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> apply Bool.eq_false_iff.2 <;> intro hz <;> simp only [Bool.and_eq_true, Bool.or_eq_true] at hz
  · exact hov ⟨Fin.ext (Nat.eq_of_beq_eq_true hz.1), Fin.ext (Nat.eq_of_beq_eq_true hz.2)⟩
  · have h0 : h n < p := by
      have := Nat.eq_of_beq_eq_true hz.1
      rcases Int.lt_trichotomy (h n) p with k | k | k
      · exact k
      · rw [k, tau1] at this; omega
      · rw [tau2 k] at this; omega
    rcases hz.2 with k | k
    · have := g.o n (Fin.ext (Nat.eq_of_beq_eq_true k)); omega
    · have := g.a n (Fin.ext (Nat.eq_of_beq_eq_true k)); omega
  · have h0 : h n = p := by
      have := Nat.eq_of_beq_eq_true hz.1
      rcases Int.lt_trichotomy (h n) p with k | k | k
      · rw [tau0 k] at this; omega
      · exact k
      · rw [tau2 k] at this; omega
    rcases hz.2 with k | k
    · have := g.a n (Fin.ext (Nat.eq_of_beq_eq_true k)); omega
    · exact g.j n ⟨h0, Fin.ext (Nat.eq_of_beq_eq_true k.1), Fin.ext (Nat.eq_of_beq_eq_true k.2)⟩

theorem prot (g : Bd q h t p) {n0 n1 : ℕ} (h0 : Ov q h t n0) (hl : ∀ x, x < p → clp (t n0 x)) (hno : ∀ m, n0 < m → m < n1 → ¬ Ov q h t m) :
    ∀ m, n0 < m → m ≤ n1 → ∃ cL cR, pr.Inv (tau p) (q m) (h m) (t m) cL cR := by
  have hr := g.ov n0 h0
  obtain ⟨y, m, e, ht, hh⟩ := g.p_ n0
  rw [h0.1, h0.2] at e
  obtain ⟨rfl, rfl, e3⟩ : (8 : Fin 12) = y ∧ true = m ∧ 0 = q (n0 + 1) := by
    have := Option.some.inj e; simpa only [Prod.mk.injEq] using this
  rw [ite_eq_left rfl, hr] at hh
  rw [hr] at ht
  have i0 : ∃ cL cR, pr.Inv (tau p) (q (n0 + 1)) (h (n0 + 1)) (t (n0 + 1)) cL cR := by
    obtain ⟨_, b, _, hb, _, fb⟩ := g.f n0
    rw [hr] at hb
    obtain ⟨cR, pR, eR⟩ := exL (fun x c => pr.dR 2 (t (n0 + 1) (-x)).val c) (fun _ c => c < 3) (-b) 0 (fun _ _ => by omega)
      (fun x hx => by rw [ht, ite_eq_right (by omega), fb _ (by omega)]; exact (p5 0 0).2) (fun x c _ hc => ((p5 _ ⟨c, by omega⟩).1 hc).1)
    refine ⟨fun x => if x ≤ p then 0 else 1, fun x => cR (-x), fun x _ => ?_, fun x _ => Nat.lt_trans (pR _) (by decide), fun x hx => ?_, fun x hx => ?_, ?_⟩
    · show (if x ≤ p then 0 else 1) < 4
      split <;> omega
    · rw [hh] at hx
      show (if x + 1 ≤ p then 0 else 1) = pr.dL _ _ (if x ≤ p then 0 else 1)
      rw [ite_eq_left (c := x ≤ p) (by omega)]
      by_cases hx2 : x = p
      · rw [ite_eq_right (by omega), hx2, tau1, ht, ite_eq_left rfl]; exact p6.2.symm
      · rw [ite_eq_left (by omega), tau0 (by omega), ht, ite_eq_right hx2]; exact (p6.1 _ (hl x (by omega))).symm
    · rw [hh] at hx
      have := eR (-x)
      simp only [Int.neg_neg] at this
      show cR (-(x - 1)) = _
      rw [show -(x - 1) = -x + 1 by omega, tau2 (by omega)]; exact this
    · rw [hh, ← e3, tau2 (by omega)]
      show pr.mem 0 _ 2 (if p + 1 ≤ p then 0 else 1) _ = true
      rw [ite_eq_right (by omega)]
      exact ((p5 _ ⟨_, Nat.lt_trans (pR _) (by decide)⟩).1 (pR _)).2
  intro m h1 h2
  exact Aut.inv_until pr_chk (tau_lt p) (tau_nx p) (n0 := n0 + 1) (fun n _ => g.p_ n) i0 m h1 (fun k k1 k2 _ _ _ => okp_true g (hno k (by omega) (by omega)))

theorem prot_use {q0 : Fin 16} {x0 : ℤ} {t0 : ℤ → Fin 12} {cL cR : ℤ → ℕ} (i : pr.Inv (tau p) q0 x0 t0 cL cR) :
    (∀ x, x < p → x < x0 → clp (t0 x)) ∧ (x0 < p → zst q0.val = true) ∧ (p < x0 → exO q0 (t0 x0) → Barr t0 p x0) := by
  have z0 : ∀ x, x < p → x < x0 → cL (x + 1) = 0 ∧ clp (t0 x) := fun x hx hx0 => by
    have e := i.eL x hx0
    have b := i.bL (x + 1) (by omega)
    rw [e, tau0 hx] at b
    have := p3 _ ⟨_, i.bL x (by omega)⟩ b
    rw [e, tau0 hx]; exact ⟨this.1, this.2.2⟩
  refine ⟨fun x h1 h2 => (z0 x h1 h2).2, fun hx => ?_, fun hx ho => ?_⟩
  · have im := i.m
    rw [tau0 hx] at im
    exact p2 _ _ ⟨_, i.bL _ (Int.le_refl _)⟩ ⟨_, i.bR _ (Int.le_refl _)⟩ im
  · have im := i.m
    rw [tau2 hx] at im
    have hA := p1 _ _ ⟨_, i.bL _ (Int.le_refl _)⟩ ⟨_, i.bR _ (Int.le_refl _)⟩ im ho
    have hA : cL x0 = 1 := congrArg Fin.val hA
    have key : ∀ (d : ℕ) (x : ℤ), x - p = d + 1 → x ≤ x0 → cL x = 1 → Barr t0 p x := by
      intro d
      induction d with
      | zero =>
        intro x h1 h2 h3
        have e := i.eL (x - 1) (by omega)
        rw [show x - 1 + 1 = x by omega, h3, show x - 1 = p by omega, tau1] at e
        exact ⟨p, by omega, by omega, .inr (.inr ((p4 _ ⟨_, i.bL p (by omega)⟩).1 e.symm)), fun z h1 h2 => by omega⟩
      | succ d ih =>
        intro x h1 h2 h3
        have e := i.eL (x - 1) (by omega)
        rw [show x - 1 + 1 = x by omega, h3, tau2 (by omega)] at e
        rcases (p4 _ ⟨_, i.bL (x - 1) (by omega)⟩).2 e.symm with k | k
        · exact ⟨x - 1, by omega, by omega, k, fun z h1 h2 => by omega⟩
        · obtain ⟨v, v1, v2, v3, v4⟩ := ih (x - 1) (by omega) (by omega) (congrArg Fin.val k.1)
          refine ⟨v, v1, by omega, v3, fun z z1 z2 => ?_⟩
          by_cases hz : z = x - 1
          · rw [hz]; exact k.2
          · exact v4 z z1 (by omega)
    exact key (x0 - p - 1).toNat x0 (by omega) (Int.le_refl _) hA

def tq (p x y : ℤ) : ℕ := if y < p then 0 else if y = p then 1 else if y < x then 2 else 3
theorem tq_lt (p x y) : tq p x y < 4 := by unfold tq; split; omega; split; omega; split <;> omega
theorem tq_nx {p x : ℤ} (hx : p < x) (y : ℤ) : (tq p x y, tq p x (y + 1)) ∈ [(0, 0), (0, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)] := by
  have H : ∀ a b : ℕ, ((a = 0 ∧ (b = 0 ∨ b = 1)) ∨ (a = 1 ∧ (b = 2 ∨ b = 3)) ∨ (a = 2 ∧ (b = 2 ∨ b = 3)) ∨ (a = 3 ∧ b = 3)) →
      (a, b) ∈ [(0, 0), (0, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)] := by
    rintro a b (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  apply H
  unfold tq
  repeat' split
  all_goals omega

theorem exitAt (g : Bd q h t p) {n0 n1 m : ℕ} (hno : ∀ k, n0 < k → k < n1 → ¬ Ov q h t k) (h1 : Ov q h t n1)
    (hinv : ∀ k, n0 < k → k ≤ n1 → ∃ cL cR, pr.Inv (tau p) (q k) (h k) (t k) cL cR)
    (hm : n0 < m) (hm1 : m < n1) (hx : p < h m) (hlast : ∀ k, m < k → k ≤ n1 → h k < h m) :
    t (m + 1) (h m) = 0 ∨ t (m + 1) (h m) = 1 ∨ t (m + 1) (h m) = 6 := by
  apply Classical.byContradiction
  intro hbad
  obtain ⟨y, mv, e, ht, hh⟩ := g.p_ m
  have hl1 := hlast (m + 1) (by omega) (by omega)
  have hmv : mv = false := by
    cases mv with
    | false => rfl
    | true => rw [ite_eq_left rfl] at hh; omega
  subst hmv
  rw [ite_eq_right (by decide)] at hh
  rw [ht, ite_eq_left rfl] at hbad
  have hq := q3 _ _ (fun k => hno m hm hm1 k) _ _ e hbad
  generalize hxx : h m = x at *

  obtain ⟨cL, pL, eL⟩ := exL (fun z c => qr.dL (tq p x z) (t (m + 1) z).val c) (fun z c => (z ≤ p → c = 0) ∧ (p < z → z ≤ x → 1 ≤ c ∧ c < 3)) p 0
    (fun z hz => ⟨fun _ => rfl, fun h => by omega⟩) (fun z hz => by unfold tq; rw [ite_eq_left hz]; exact (q2 _).1)
    (fun z c hz hc => by
      refine ⟨fun h => by omega, fun _ hzx => ?_⟩
      by_cases hzp : z = p
      · have ht1 : tq p x z = 1 := by unfold tq; rw [ite_eq_right (by omega), ite_eq_left hzp]
        rw [ht1, hc.1 (by omega), hzp]
        rcases g.k (m + 1) with k | k
        · rw [(q2 _).2.1 k]; exact ⟨by omega, by omega⟩
        · rw [(q2 _).2.2.1 k]; exact ⟨by omega, by omega⟩
      · have ht2 : tq p x z = 2 := by unfold tq; rw [ite_eq_right (by omega), ite_eq_right hzp, ite_eq_left (by omega)]
        have c1 := hc.2 (by omega) (by omega)
        have := (q2 (t (m + 1) z)).2.2.2.2 ⟨c, c1.2⟩ c1.1
        rw [ht2]; exact ⟨this.1, this.2.1⟩)
  have i0 : ∃ cL cR, qr.Inv (tq p x) (q (m + 1)) (h (m + 1)) (t (m + 1)) cL cR := by
    refine ⟨cL, fun _ => 0, fun z hz => ?_, fun _ _ => by decide, fun z _ => eL z, fun z hz => ?_, ?_⟩
    · rw [hh] at hz
      show cL z < 3
      by_cases hzp : z ≤ p
      · rw [(pL z).1 hzp]; omega
      · exact ((pL z).2 (by omega) (by omega)).2
    · rw [hh] at hz
      have ht3 : tq p x z = 3 := by unfold tq; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [ht3]; exact ((q2 _).2.2.2.1).symm
    · rw [hh]
      by_cases hzp : x - 1 = p
      · have ht1 : tq p x (x - 1) = 1 := by unfold tq; rw [ite_eq_right (by omega), ite_eq_left hzp]
        rw [ht1, (pL (x - 1)).1 (by omega)]
        rcases hq with ⟨ho, hq'⟩ | hq'
        · obtain ⟨cL', cR', i⟩ := hinv m hm (by omega)
          rw [hxx] at i
          obtain ⟨v, v1, v2, v3, _⟩ := (prot_use i).2.2 hx ho
          have hv : v = x - 1 := by omega
          have h8 : t m (x - 1) = 8 := by
            rw [hv, hzp] at v3; rw [hzp]
            rcases g.k m with k | k
            · exact k
            · rw [k] at v3; exact absurd v3 (by decide)
          rw [hq', ht, ite_eq_right (by omega), h8]; exact q4.1
        · exact (q5 _ _ hq').1 (by rw [hzp]; exact g.k _)
      · have ht2 : tq p x (x - 1) = 2 := by unfold tq; rw [ite_eq_right (by omega), ite_eq_right hzp, ite_eq_left (by omega)]
        have cx := (pL (x - 1)).2 (by omega) (by omega)
        rw [ht2]
        rcases hq with ⟨ho, hq'⟩ | hq'
        · obtain ⟨cL', cR', i⟩ := hinv m hm (by omega)
          rw [hxx] at i
          obtain ⟨v, v1, v2, v3, v4⟩ := (prot_use i).2.2 hx ho
          have tt : ∀ z, z < x → t (m + 1) z = t m z := fun z hz => by rw [ht, ite_eq_right (by omega)]

          have up : ∀ (d : ℕ) (z : ℤ), z - v = d + 1 → z < x → cL z = 1 := by
            intro d
            induction d with
            | zero =>
              intro z z1 z2
              have e1 := eL v
              rw [show v + 1 = z by omega, tt v v2] at e1
              by_cases hvp : v = p
              · have : tq p x v = 1 := by unfold tq; rw [ite_eq_right (by omega), ite_eq_left hvp]
                rw [e1, this, (pL v).1 (by omega)]
                refine (q2 _).2.1 ?_
                rw [hvp] at v3 ⊢
                rcases g.k m with k | k
                · exact k
                · rw [k] at v3; exact absurd v3 (by decide)
              · have : tq p x v = 2 := by unfold tq; rw [ite_eq_right (by omega), ite_eq_right hvp, ite_eq_left v2]
                have cv := (pL v).2 (by omega) (by omega)
                rw [e1, this]; exact ((q2 _).2.2.2.2 ⟨_, cv.2⟩ cv.1).2.2.1 v3
            | succ d ih =>
              intro z z1 z2
              have e1 := eL (z - 1)
              rw [show z - 1 + 1 = z by omega, tt (z - 1) (by omega)] at e1
              have : tq p x (z - 1) = 2 := by unfold tq; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
              have cv := (pL (z - 1)).2 (by omega) (by omega)
              rw [e1, this]
              exact ((q2 _).2.2.2.2 ⟨_, cv.2⟩ cv.1).2.2.2 (Fin.ext (ih (z - 1) (by omega) (by omega))) (v4 _ (by omega) (by omega))
          rw [hq', tt (x - 1) (by omega)]
          refine q4.2 _ ⟨_, cx.2⟩ cx.1 ?_
          by_cases hv : v = x - 1
          · left; rw [← hv]; exact v3
          · right; exact ⟨Fin.ext (up (x - 1 - v - 1).toNat (x - 1) (by omega) (by omega)), v4 _ (by omega) (by omega)⟩
        · exact (q5 _ _ hq').2 ⟨_, cx.2⟩ cx.1
  obtain ⟨cL1, cR1, i⟩ := Aut.inv_until qr_chk (tq_lt p x) (tq_nx hx) (n0 := m + 1) (fun n _ => g.p_ n) i0 n1 (by omega) (fun k k1 k2 _ _ _ => by
    have hk := hlast k (by omega) (by omega)
    have hb := okp_true g (hno k (by omega) k2)
    unfold okr
    have e1 : tq p x (h k) = tau p (h k) := by
      unfold tq tau; rw [ite_eq_left hk]
    rw [e1, hb]
    rcases Int.lt_trichotomy (h k) p with j | j | j
    · rw [tau0 j]
      obtain ⟨_, _, i⟩ := hinv k (by omega) (by omega)
      rw [(prot_use i).2.1 j]; rfl
    · rw [j, tau1]; rfl
    · rw [tau2 j]; rfl)
  have im := i.m
  have hp1 := g.ov n1 h1
  have ht1 : tq p x (h n1) = 1 := by unfold tq; rw [ite_eq_right (by omega), ite_eq_left hp1]
  rw [ht1, h1.1, h1.2] at im
  exact Bool.noConfusion (im.symm.trans (q1 ⟨_, i.bL _ (Int.le_refl _)⟩ ⟨_, i.bR _ (Int.le_refl _)⟩))

theorem sweeping (g : Bd q h t p) {n0 n1 : ℕ} (h0 : Ov q h t n0) (hl : ∀ x, x < p → clp (t n0 x)) (hn : n0 < n1) (h1 : Ov q h t n1)
    (hno : ∀ m, n0 < m → m < n1 → ¬ Ov q h t m) :
    (∀ x, x < p → clp (t n1 x)) ∧ ∀ m, n0 < m → m < n1 → p < h m → t n1 (h m) = 0 ∨ t n1 (h m) = 1 ∨ t n1 (h m) = 6 := by
  have inv := prot g h0 hl hno
  have hp1 := g.ov n1 h1
  constructor
  · intro x hx
    obtain ⟨cL, cR, i⟩ := inv n1 hn (Nat.le_refl _)
    exact (prot_use i).1 x hx (by omega)
  · intro m m0 m1 hx
    generalize hxx : h m = x at *

    obtain ⟨d, _, ⟨d1, d2⟩, d3⟩ := least (P := fun d => d ≤ n1 - m ∧ h (n1 - d) = x) 0 ⟨n1 - m, by omega, Nat.le_refl _, by rw [show n1 - (n1 - m) = m by omega]; exact hxx⟩
    have hd : d ≠ 0 := fun e => by rw [e, Nat.sub_zero] at d2; omega
    have last : ∀ j, j < d → h (n1 - j) < x := by
      intro j
      induction j with
      | zero => intro _; rw [Nat.sub_zero]; omega
      | succ j ih =>
        intro hj
        have a := ih (by omega)
        have b := d3 (j + 1) (Nat.zero_le _) hj
        obtain ⟨_, mv, _, _, hh⟩ := g.p_ (n1 - (j + 1))
        rw [show n1 - (j + 1) + 1 = n1 - j by omega] at hh
        have c : h (n1 - (j + 1)) ≠ x := fun e => b ⟨by omega, e⟩
        cases mv with
        | true => rw [ite_eq_left rfl] at hh; omega
        | false => rw [ite_eq_right (by decide)] at hh; omega
    have hs := exitAt g hno h1 inv (m := n1 - d) (by omega) (by omega) (by rw [d2]; exact hx) (fun k k1 k2 => by
      have := last (n1 - k) (by omega); rw [show n1 - (n1 - k) = k by omega] at this; rw [d2]; exact this)
    rw [d2] at hs
    have stay : ∀ k, n1 - d + 1 + k ≤ n1 → t (n1 - d + 1 + k) x = t (n1 - d + 1) x := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        obtain ⟨_, _, _, ht, _⟩ := g.p_ (n1 - d + 1 + k)
        have := last (n1 - (n1 - d + 1 + k)) (by omega)
        rw [show n1 - (n1 - (n1 - d + 1 + k)) = n1 - d + 1 + k by omega] at this
        rw [show n1 - d + 1 + (k + 1) = n1 - d + 1 + k + 1 by omega, ht, ite_eq_right (by omega)]; exact ih (by omega)
    have := stay (d - 1) (by omega)
    rw [show n1 - d + 1 + (d - 1) = n1 by omega] at this
    rw [this]; exact hs
end M16x12.F
