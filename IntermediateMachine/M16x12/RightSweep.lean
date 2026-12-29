import IntermediateMachine.M16x12.RightShape
/-! One sweep over a right side made of blanks, `0` and `f`. -/

namespace M16x12.F
open IntermediateMachine
variable {q : ℕ → Fin 16} {h : ℕ → ℤ} {t : ℕ → ℤ → Fin 12} {p : ℤ}

theorem tY_or {y e x : ℤ} (hy : p < y) : tY p y e x = tau p x ∨ (p < x ∧ 2 ≤ tY p y e x) := by
  by_cases k : x < y
  · exact .inl (tYtau k hy)
  · right; refine ⟨by omega, ?_⟩
    unfold tY
    repeat' split
    all_goals omega

theorem dead5 {n0 n1 : ℕ} {b : ℤ} (T : SweepInfo q h t p n0 n1 b) {m : ℕ} (hm : n0 < m) (hm1 : m ≤ n1) {y e : ℤ} {cL : ℤ → ℕ} (hy : p + 1 < y) (hye : y < e) (hh : h m = y)
    (bL : ∀ x, x ≤ y → cL x < 52) (eL : ∀ x, x < y → cL (x + 1) = A2.dL (tau p x) (t m x).val (cL x))
    (h4 : ∀ x, y < x → x < e → t m x = 1 ∨ t m x = 6) (h5 : t m e = 0)
    (hmem : ∀ r5 : Fin 4, 1 ≤ r5.val → A5.mem (q m).val (t m y).val 3 (cL y) r5.val = true) : False := by
  have i0 : ∃ cL cR, A5.Inv (tY p y e) (q m) (h m) (t m) cL cR := by
    obtain ⟨C, pC, eC⟩ := exL (fun X c => if X < -y then A5.dR (tY p y e (-X)) (t m (-X)).val c else 1) (fun X c => (X ≤ -e → c = 0) ∧ (-e < X → X ≤ -y → 1 ≤ c ∧ c < 4) ∧ c < 4) (-e) 0
      (fun X hX => ⟨fun _ => rfl, fun _ _ => by omega, by omega⟩) (fun X hX => by rw [ite_eq_left (by omega), tY6 (by omega) hye (by omega)]; exact fw13.1 _)
      (fun X c hX hc => by
        by_cases hz : X < -y
        · rw [ite_eq_left hz]
          by_cases k2 : X = -e
          · rw [hc.1 (by omega), k2, Int.neg_neg, tY5 (by omega) hye, h5]
            have : A5.dR 5 (0 : Fin 12).val 0 = 1 := fw13.2.1
            rw [this]; exact ⟨fun _ => by omega, fun _ _ => by omega, by omega⟩
          · have c1 := hc.2.1 (by omega) (by omega)
            have w := fw13.2.2 ⟨c, c1.2⟩ c1.1
            rw [tY4 (by omega) (by omega) (by omega)]
            rcases h4 (-X) (by omega) (by omega) with e | e <;> rw [e]
            · exact ⟨fun _ => by omega, fun _ _ => w.1, w.1.2⟩
            · exact ⟨fun _ => by omega, fun _ _ => w.2, w.2.2⟩
        · rw [ite_eq_right hz]; exact ⟨fun _ => by omega, fun _ _ => by omega, by omega⟩)
    refine ⟨cL, fun x => C (-x), fun x hx => bL x (by omega), fun x hx => Nat.lt_trans (pC (-x)).2.2 (by decide), fun x hx => ?_, fun x hx => ?_, ?_⟩
    · rw [hh] at hx
      have e1 := eL x hx
      rw [tYtau hx (by omega), fw12 ⟨_, tau_lt p x⟩ _ ⟨_, bL x (by omega)⟩ (by have := bL (x + 1) (by omega); rw [e1] at this; exact this)]
      exact e1
    · rw [hh] at hx
      have := eC (-x)
      show C (-(x - 1)) = _
      rw [show -(x - 1) = -x + 1 by omega, this, ite_eq_left (by omega), Int.neg_neg]
    · rw [hh, tY3 (by omega)]
      have := (pC (-y)).2.1 (by omega) (by omega)
      exact hmem ⟨_, this.2⟩ this.1
  obtain ⟨cL1, cR1, i⟩ := AutS.inv_until A5_comp A5_chk (tY_lt p y e) (tY_nx hy hye) (fun n _ => T.g.p_ n) i0 n1 hm1 (fun k k1 k2 _ _ _ => by
    have := ok_base T.g (T.hno k (by omega) k2) (tY_or (e := e) (x := h k) (show p < y by omega))
    unfold ok5
    rw [this.1, this.2]
    by_cases j : h k < p
    · obtain ⟨_, _, ii⟩ := prot T.g T.h0 T.hl T.hno k (by omega) (by omega)
      rw [(prot_use ii).2.1 j]; simp
    · have : tY p y e (h k) ≠ 0 := by
        unfold tY; rw [ite_eq_right j]
        repeat' split
        all_goals omega
      rw [beqF this]; rfl)
  have im := i.m
  have hp1 := T.g.ov n1 T.h1
  rw [T.h1.1, T.h1.2, hp1, tYtau (by omega) (by omega), tau1] at im
  exact fw11 ⟨_, i.bL p (by omega)⟩ _ im

theorem nrun (hp : ∀ n, StepAt q h t n) {e : ℤ} : ∀ (d m : ℕ), (q m = 3 ∨ q m = 5 ∨ q m = 7) → h m = e - d → (∀ x, h m ≤ x → x < e → t m x = 1 ∨ t m x = 6) → t m e = 0 →
    ∃ m', m < m' ∧ q m' = 13 ∧ h m' = e - 1 ∧ t m' = t m ∧ ∀ j, m ≤ j → j < m' → q j ≠ 14 ∧ h j ≤ e := by
  have n14 : ∀ q : Fin 16, (q = 3 ∨ q = 5 ∨ q = 7) → q ≠ 14 := by decide
  intro d
  induction d with
  | zero =>
    intro m h1 h2 h3 h4
    obtain ⟨y, mv, e1, ht, hh⟩ := hp m
    have h2 : h m = e := by omega
    rw [h2, h4, (fw16 _ h1).2.2] at e1
    obtain ⟨rfl, rfl, e3⟩ : (0 : Fin 12) = y ∧ false = mv ∧ 13 = q (m + 1) := by
      have := Option.some.inj e1; simpa only [Prod.mk.injEq] using this
    rw [ite_eq_right (by decide)] at hh
    refine ⟨m + 1, by omega, e3.symm, by omega, funext fun x => ?_, fun j j1 j2 => ?_⟩
    · rw [ht]; by_cases k : x = h m
      · rw [ite_eq_left k, k, h2, h4]
      · rw [ite_eq_right k]
    · obtain rfl : j = m := by omega
      exact ⟨n14 _ h1, by omega⟩
  | succ d ih =>
    intro m h1 h2 h3 h4
    obtain ⟨y, mv, e1, ht, hh⟩ := hp m
    have hl := h3 (h m) (Int.le_refl _) (by omega)
    have : t m (h m) = y ∧ true = mv ∧ q m = q (m + 1) := by
      rcases hl with k | k <;> rw [k] at e1 ⊢
      · rw [(fw16 _ h1).1] at e1; have := Option.some.inj e1; simpa only [Prod.mk.injEq] using this
      · rw [(fw16 _ h1).2.1] at e1; have := Option.some.inj e1; simpa only [Prod.mk.injEq] using this
    obtain ⟨e2, rfl, e3⟩ := this
    have et : t (m + 1) = t m := funext fun x => by
      rw [ht]; by_cases k : x = h m
      · rw [ite_eq_left k, k, e2]
      · rw [ite_eq_right k]
    rw [ite_eq_left rfl] at hh
    obtain ⟨m', k1, k2, k3, k4, k5⟩ := ih (m + 1) (by rw [← e3]; exact h1) (by omega) (fun x x1 x2 => by rw [et]; exact h3 x (by omega) x2) (by rw [et]; exact h4)
    refine ⟨m', by omega, k2, k3, by rw [k4, et], fun j j1 j2 => ?_⟩
    by_cases k : j = m
    · rw [k]; exact ⟨n14 _ h1, by omega⟩
    · exact k5 j (by omega) j2
theorem nback (hp : ∀ n, StepAt q h t n) {y : ℤ} : ∀ (d m : ℕ), q m = 13 → h m = y - 1 + d → (∀ x, y ≤ x → x ≤ h m → t m x = 1 ∨ t m x = 6) →
    ∃ m', m ≤ m' ∧ q m' = 13 ∧ h m' = y - 1 ∧ t m' = t m ∧ ∀ j, m ≤ j → j < m' → q j ≠ 14 ∧ h j ≤ h m := by
  intro d
  induction d with
  | zero => intro m h1 h2 h3; exact ⟨m, Nat.le_refl _, h1, by omega, rfl, fun j j1 j2 => by omega⟩
  | succ d ih =>
    intro m h1 h2 h3
    obtain ⟨z, mv, e1, ht, hh⟩ := hp m
    have hl := h3 (h m) (by omega) (Int.le_refl _)
    have : t m (h m) = z ∧ false = mv ∧ 13 = q (m + 1) := by
      rcases hl with k | k <;> rw [k, h1] at e1 <;> rw [k]
      · rw [fw17.1] at e1; have := Option.some.inj e1; simpa only [Prod.mk.injEq] using this
      · rw [fw17.2] at e1; have := Option.some.inj e1; simpa only [Prod.mk.injEq] using this
    obtain ⟨e2, rfl, e3⟩ := this
    have et : t (m + 1) = t m := funext fun x => by
      rw [ht]; by_cases k : x = h m
      · rw [ite_eq_left k, k, e2]
      · rw [ite_eq_right k]
    rw [ite_eq_right (by decide)] at hh
    obtain ⟨m', k1, k2, k3, k4, k5⟩ := ih (m + 1) e3.symm (by omega) (fun x x1 x2 => by rw [et]; exact h3 x x1 (by omega))
    refine ⟨m', by omega, k2, k3, by rw [k4, et], fun j j1 j2 => ?_⟩
    by_cases k : j = m
    · rw [k, h1]; exact ⟨by decide, Int.le_refl _⟩
    · have := k5 j (by omega) j2; exact ⟨this.1, by omega⟩

theorem following {n0 n1 : ℕ} {b : ℤ} (T : SweepInfo q h t p n0 n1 b) : ∀ (k m : ℕ), n1 - m = k → n0 < m → m ≤ n1 → ∀ (j : ℕ) (y e : ℤ), (b + 1 - e).toNat = j → SweepData q h t p n0 b m y e → Res h t p n1 b m := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
  intro m hk hm hm1 j
  induction j using Nat.strongRecOn with
  | ind j ihj =>
  intro y e hj E
  obtain ⟨cL, cR, i⟩ := E.i
  obtain ⟨by1, by2, by3, by4⟩ := E.a2
  have a1 := E.a1
  have a3 := E.a3
  have hhe : h m ≤ e := by
    by_cases k1 : h m ≤ e
    · exact k1
    · exfalso
      have im := i.m
      rw [tY6 (by omega) by1 (by omega)] at im
      exact fw10 _ _ ⟨_, i.bL _ (Int.le_refl _)⟩ _ im

  have eb : h m < e → t m e = 0 := fun k1 => by
    have e1 := i.eR e k1
    have b1 := i.bR (e - 1) (by omega)
    rw [e1, tY5 (by omega) by1] at b1
    exact (fw4 _ ⟨_, i.bR e (by omega)⟩).2.2 b1
  have eLt : ∀ x, x < h m → x < y → cL (x + 1) = A2.dL (tau p x) (t m x).val (cL x) := fun x x1 x2 => by
    have := i.eL x x1; rwa [tYtau x2 (by omega)] at this
  have next : ∀ y' e', e < y' → SweepData q h t p n0 b m y' e' → Res h t p n1 b m := fun y' e' k1 E' => by
    have := E'.a2.1
    have := E'.a3
    exact ihj (b + 1 - e').toNat (by omega) y' e' rfl E'
  by_cases hend : m = n1
  · right
    have hp1 : h m = p := by rw [hend]; exact T.g.ov n1 T.h1
    refine ⟨fun j j1 j2 => by obtain rfl : j = m := by omega
                              omega, fun x hx => ?_⟩
    rw [← hend]
    by_cases k1 : x = e
    · rw [k1]; exact eb (by omega)
    · rw [E.a8 x (by omega)]; exact T.sup x hx
  have hov := T.hno m hm (by omega)
  have hpas := T.g.p_ m
  by_cases ev1 : h m = y ∧ (q m = 6 ∨ t m y = 1)
  ·
    obtain ⟨hy, ev⟩ := ev1
    have im := i.m
    rw [hy, tY3 (by omega)] at im

    have blk0 : cR y = 0 → ∀ x, y < x → x < e → t m x = 1 ∨ t m x = 6 := fun c0 => by
      have : ∀ d : ℕ, y + d < e → cR (y + d) = 0 ∧ (0 < d → t m (y + d) = 1 ∨ t m (y + d) = 6) := by
        intro d
        induction d with
        | zero => intro _; rw [show y + ((0 : ℕ) : ℤ) = y by omega]; exact ⟨c0, fun h => by omega⟩
        | succ d ih =>
          intro hd
          have e1 := i.eR (y + (d + 1 : ℕ)) (by omega)
          rw [show y + ((d + 1 : ℕ) : ℤ) - 1 = y + d by omega, (ih (by omega)).1, tY4 (by omega) (by omega) hd] at e1
          have := (fw4 _ ⟨_, i.bR (y + (d + 1 : ℕ)) (by omega)⟩).2.1 e1.symm
          exact ⟨congrArg Fin.val this.2, fun _ => this.1⟩
      intro x x1 x2
      have := (this (x - y).toNat (by omega)).2 (by omega)
      rwa [show y + ((x - y).toNat : ℤ) = x by omega] at this
    have bLy : ∀ x, x ≤ y → cL x < 52 := fun x hx => i.bL x (by omega)
    have eLy : ∀ x, x < y → cL (x + 1) = A2.dL (tau p x) (t m x).val (cL x) := fun x hx => eLt x (by omega) hx
    have nn : M (q m) (t m y) ≠ none := by
      obtain ⟨_, _, e1, _⟩ := hpas
      rw [hy] at e1; rw [e1]; exact fun h => by cases h
    by_cases h6 : q m = 6
    · rw [h6] at im
      rcases fw6 (t m y) ⟨_, bLy y (Int.le_refl _)⟩ _ im with k1 | ⟨k1, k2⟩
      · exact absurd (by rw [h6]; exact k1) nn
      · exact (dead5 T hm hm1 a1 by1 hy bLy eLy (blk0 k1) (eb (by omega)) (by rw [h6]; exact k2)).elim
    · have ev := ev.resolve_left h6
      have t0y : t n0 y = 1 := by rw [← E.a4]; exact ev
      have a9 := (E.a9 t0y).2
      rw [ev] at im nn
      rcases fw5 (q m) ⟨_, bLy y (Int.le_refl _)⟩ _ im with k1 | ⟨k1, k2 | k2 | ⟨k2, k3⟩⟩
      · exact absurd k1 nn
      · exact (dead5 T hm hm1 a1 by1 hy bLy eLy (blk0 k1) (eb (by omega)) (by rw [ev]; exact k2)).elim
      ·
        refine restart T hm hm1 (e := e) (cL := cL) (by omega) hhe i.bL (fun x hx => eLt x hx (by omega)) (fun x x1 x2 => blk0 k1 x (by omega) x2) eb E.a8 (fun c c1 c2 _ _ => ?_) next
        rw [hy, ev]
        have := c2 (by omega)
        rw [hy] at this
        exact k2 ⟨_, this.2⟩ this.1
      ·
        have bl : ∀ x, y ≤ x → x < e → t m x = 1 ∨ t m x = 6 := fun x x1 x2 => by
          by_cases k4 : x = y
          · rw [k4]; exact .inl ev
          · exact blk0 k1 x (by omega) x2
        obtain ⟨m1, r1, r2, r3, r4, r5⟩ := nrun T.g.p_ (e - y).toNat m k2 (by omega) (fun x x1 x2 => bl x (by omega) x2) (eb (by omega))
        obtain ⟨m2, s1, s2, s3, s4, s5⟩ := nback T.g.p_ (y := y) (e - y).toNat m1 r2 (by omega) (fun x x1 x2 => by rw [r4]; exact bl x x1 (by omega))
        have et : t m2 = t m := by rw [s4, r4]
        have hall : ∀ j, m ≤ j → j < m2 → q j ≠ 14 ∧ h j ≤ e := fun j j1 j2 => by
          by_cases k4 : j < m1
          · exact r5 j j1 k4
          · have := s5 j (by omega) j2; exact ⟨this.1, by omega⟩
        have hm2 : m2 < n1 := by
          rcases Nat.lt_trichotomy m2 n1 with k4 | k4 | k4
          · exact k4
          · have := T.h1.1; rw [← k4, s2] at this; exact absurd this (by decide)
          · exact absurd T.h1.1 (hall n1 hm1 k4).1
        have R : Res h t p n1 b m2 := by
          refine restart T (by omega) (by omega) (e := e) (cL := cL) (by omega) (by omega) (fun x hx => bLy x (by omega)) (fun x hx => by rw [et]; exact eLy x (by omega)) (fun x x1 x2 => by rw [et]; exact bl x (by omega) x2)
            (fun _ => by rw [et]; exact eb (by omega)) (fun x hx => by rw [et]; exact E.a8 x hx) (fun c c1 c2 c3 c4 => ?_) (fun y' e' _ E' => ihk (n1 - m2) (by omega) m2 rfl (by omega) (by omega) _ y' e' rfl E')
          have c2 := c2 (by omega)
          have c5 := c3 y (by omega) (by omega)
          have c6 := c4 y (by omega)
          rw [s3] at c2 ⊢
          rw [et, ev] at c5
          rw [s2, et]
          have c5 : c (y - 1) = A2.dR 2 1 (c y) := c5
          have w : c (y - 1) = 0 ∨ c (y - 1) = 2 ∨ c (y - 1) = 4 ∨ c (y - 1) = 6 := by
            rw [c5]; exact fw20 ⟨_, c6⟩ (by show A2.dR 2 1 (c y) < 7; rw [← c5]; exact c2.2)
          have e1 := eLy (y - 1) (by omega)
          rw [show y - 1 + 1 = y by omega, tau2 (by omega)] at e1
          refine k3 (t m (y - 1)) ⟨_, bLy (y - 1) (by omega)⟩ e1.symm ⟨_, c2.2⟩ ?_
          rcases w with w | w | w | w
          · omega
          · exact .inl (Fin.ext w)
          · exact .inr (.inl (Fin.ext w))
          · exact .inr (.inr (Fin.ext w))
        rcases R with R | ⟨R1, M22x18⟩
        · exact .inl R
        · refine .inr ⟨fun j j1 j2 => ?_, M22x18⟩
          by_cases k4 : j < m2
          · have := (hall j j1 k4).2; omega
          · exact R1 j (by omega) j2
  · by_cases ev2 : h m = e ∧ blk (q m).val = false
    ·
      obtain ⟨he, hb⟩ := ev2
      have im := i.m
      rw [he, tY5 (by omega) by1] at im
      have s0 := fw19 _ _ ⟨_, i.bL e (by omega)⟩ _ im
      rw [s0] at im
      rcases fw7 _ ⟨_, i.bL e (by omega)⟩ _ im hb with k1 | ⟨k1, k2, k3, k4⟩
      · obtain ⟨_, _, e1, _⟩ := hpas
        rw [he, s0, k1] at e1; cases e1
      · have cst : ∀ d : ℕ, y ≤ e - d → cL (e - d) = cL e ∧ (0 < d → t m (e - d) = 1 ∨ t m (e - d) = 6) := by
          intro d
          induction d with
          | zero => intro _; rw [show e - ((0 : ℕ) : ℤ) = e by omega]; exact ⟨rfl, fun h => by omega⟩
          | succ d ih =>
            intro hd
            have e1 := i.eL (e - (d + 1 : ℕ)) (by omega)
            have b1 := i.bL (e - d) (by omega)
            rw [show e - ((d + 1 : ℕ) : ℤ) + 1 = e - d by omega] at e1
            have w := fw8 (t m (e - (d + 1 : ℕ))) ⟨_, i.bL (e - (d + 1 : ℕ)) (by omega)⟩
            by_cases ky : e - ((d + 1 : ℕ) : ℤ) = y
            · have w := w.1
              have tg : tY p y e (e - ((d + 1 : ℕ) : ℤ)) = 3 := by rw [ky]; exact tY3 (by omega)
              rw [tg] at e1
              have w := w (by rw [← e1]; exact b1)
              exact ⟨by rw [← (ih (by omega)).1, e1]; exact w.2.symm, fun _ => w.1⟩
            · rw [tY4 (by omega) (by omega) (by omega)] at e1
              have w := w.2 (by rw [← e1]; exact b1)
              exact ⟨by rw [← (ih (by omega)).1, e1]; exact w.2.symm, fun _ => w.1⟩
        refine restart T hm hm1 (e := e) (cL := cL) (by omega) hhe i.bL (fun x hx => ?_) (fun x x1 x2 => by omega) (fun h => by omega) E.a8 (fun c c1 c2 _ _ => ?_) next
        · by_cases ky : x < y
          · exact eLt x hx ky
          · have c1 := cst (e - x).toNat (by omega)
            have c2 := cst (e - x - 1).toNat (by omega)
            rw [show e - ((e - x).toNat : ℤ) = x by omega] at c1
            rw [show e - ((e - x - 1).toNat : ℤ) = x + 1 by omega] at c2
            rw [c2.1, c1.1, tau2 (by omega)]
            rcases c1.2 (by omega) with k | k <;> rw [k]
            · exact k1.symm
            · exact k2.symm
        · rw [he, s0]
          rcases (show c e = 0 ∨ c e = 1 by have := c1 e (Int.le_refl _); omega) with k | k <;> rw [k]
          · exact k3
          · exact k4
    ·
      have hok : ok2 (q m).val (t m (h m)).val (tY p y e (h m)) = true := by
        have := ok_base T.g hov (tY_or (e := e) (x := h m) (show p < y by omega))
        unfold ok2
        rw [this.1, this.2]
        have c3 : (Nat.beq (tY p y e (h m)) 3 && (Nat.beq (q m).val 6 || Nat.beq (t m (h m)).val 1)) = false := by
          apply Bool.eq_false_iff.2
          intro hz
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hz
          have hy : h m = y := by
            have := Nat.eq_of_beq_eq_true hz.1
            unfold tY at this
            revert this
            repeat' split
            all_goals omega
          refine ev1 ⟨hy, ?_⟩
          rcases hz.2 with k1 | k1
          · exact .inl (Fin.ext (Nat.eq_of_beq_eq_true k1))
          · right; rw [← hy]; exact Fin.ext (Nat.eq_of_beq_eq_true k1)
        have c5 : (Nat.beq (tY p y e (h m)) 5 && !(blk (q m).val)) = false := by
          apply Bool.eq_false_iff.2
          intro hz
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hz
          have hy : h m = e := by
            have := Nat.eq_of_beq_eq_true hz.1
            unfold tY at this
            revert this
            repeat' split
            all_goals omega
          exact ev2 ⟨hy, hz.2⟩
        rw [c3, c5]; rfl
      have i1 := AutS.inv_step A2_comp A2_chk (tY_lt p y e) (tY_nx a1 by1) hpas i hok
      obtain ⟨z, mv, e1, ht, hh⟩ := hpas
      have hstep : h (m + 1) ≤ h m + 1 := by rw [hh]; split <;> omega
      have R : Res h t p n1 b (m + 1) := by
        refine ihk (n1 - (m + 1)) (by omega) (m + 1) rfl (by omega) (by omega) _ y e rfl ⟨a1, E.a2, a3, ?_, fun x hx => ?_, fun t1 => ?_, i1⟩
        · rw [ht]
          by_cases k1 : y = h m
          · rw [ite_eq_left k1, ← E.a4]
            have im := i.m
            rw [← k1, tY3 (by omega)] at im
            rw [← k1] at e1
            exact (fw6b _ _ ⟨_, i.bL y (by omega)⟩ _ im (fun k2 => ev1 ⟨k1.symm, .inl k2⟩) (fun k2 => ev1 ⟨k1.symm, .inr k2⟩) _ _ _ e1).symm
          · rw [ite_eq_right k1]; exact E.a4
        · rw [ht, ite_eq_right (by omega)]; exact E.a8 x hx
        · have a9 := E.a9 t1
          have : h m ≠ y := fun k1 => ev1 ⟨k1, .inr (by rw [E.a4]; exact t1)⟩
          exact ⟨by omega, fun x hx => by rw [ht, ite_eq_right (by omega)]; exact a9.2 x hx⟩
      rcases R with R | ⟨R1, M22x18⟩
      · exact .inl R
      · refine .inr ⟨fun j j1 j2 => ?_, M22x18⟩
        by_cases k4 : j = m
        · rw [k4]; omega
        · exact R1 j (by omega) j2

theorem runA (hp : ∀ n, StepAt q h t n) : ∀ (d m : ℕ), q m = 0 → (∀ x, h m ≤ x → x < h m + d → t m x = 1 ∨ t m x = 6) →
    q (m + d) = 0 ∧ h (m + d) = h m + d ∧ (∀ x, x < h m → t (m + d) x = t m x) ∧ (∀ x, h m + d ≤ x → t (m + d) x = t m x) ∧
    (∀ x, h m ≤ x → x < h m + d → t m x = 6 → t (m + d) x = 9) ∧ ∀ j, m ≤ j → j < m + d → q j = 0 := by
  intro d
  induction d with
  | zero => intro m h1 _; exact ⟨h1, by simp, fun _ _ => rfl, fun _ _ => rfl, fun x x1 x2 => by omega, fun j j1 j2 => by omega⟩
  | succ d ih =>
    intro m h1 h2
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih m h1 (fun x x1 x2 => h2 x x1 (by omega))
    obtain ⟨z, mv, e1, ht, hh⟩ := hp (m + d)
    have hl := h2 (h m + d) (by omega) (by omega)
    rw [i1, i2, i4 _ (Int.le_refl _)] at e1
    have : (t m (h m + d) = 6 → z = 9) ∧ true = mv ∧ 0 = q (m + d + 1) := by
      rcases hl with k | k <;> rw [k] at e1 ⊢
      · rw [fw18.1] at e1; have := Option.some.inj e1; simp only [Prod.mk.injEq] at this; exact ⟨fun k => absurd k (by decide), this.2⟩
      · rw [fw18.2.1] at e1; have := Option.some.inj e1; simp only [Prod.mk.injEq] at this; exact ⟨fun _ => this.1.symm, this.2⟩
    obtain ⟨e2, rfl, e3⟩ := this
    rw [ite_eq_left rfl] at hh
    refine ⟨e3.symm, by rw [show m + (d + 1) = m + d + 1 by omega, hh, i2]; omega, fun x hx => ?_, fun x hx => ?_, fun x x1 x2 x3 => ?_, fun j j1 j2 => ?_⟩
    · rw [show m + (d + 1) = m + d + 1 by omega, ht, ite_eq_right (by omega)]; exact i3 x hx
    · rw [show m + (d + 1) = m + d + 1 by omega, ht, ite_eq_right (by omega)]; exact i4 x (by omega)
    · rw [show m + (d + 1) = m + d + 1 by omega, ht]
      by_cases k : x = h m + d
      · rw [ite_eq_left (by omega)]; exact e2 (by rw [← k]; exact x3)
      · rw [ite_eq_right (by omega)]; exact i5 x x1 (by omega) x3
    · by_cases k : j = m + d
      · rw [k]; exact i1
      · exact i6 j j1 (by omega)

theorem runO (hp : ∀ n, StepAt q h t n) : ∀ (d m : ℕ), q m = 14 → h m = p + d → t m p = 8 → (∀ x, p < x → x ≤ h m → t m x = 9) → False := by
  intro d
  induction d with
  | zero =>
    intro m h1 h2 h3 _
    obtain ⟨_, _, e1, _⟩ := hp m
    rw [h1, show h m = p by omega, h3, fw18.2.2.2.2] at e1; cases e1
  | succ d ih =>
    intro m h1 h2 h3 h4
    obtain ⟨z, mv, e1, ht, hh⟩ := hp m
    rw [h1, h4 (h m) (by omega) (Int.le_refl _), fw18.2.2.2.1] at e1
    obtain ⟨_, rfl, e3⟩ : (9 : Fin 12) = z ∧ false = mv ∧ 14 = q (m + 1) := by
      have := Option.some.inj e1; simpa only [Prod.mk.injEq] using this
    rw [ite_eq_right (by decide)] at hh
    exact ih (m + 1) e3.symm (by omega) (by rw [ht, ite_eq_right (by omega)]; exact h3) (fun x x1 x2 => by rw [ht, ite_eq_right (by omega)]; exact h4 x x1 (by omega))

theorem deadA (hp : ∀ n, StepAt q h t n) {m : ℕ} {z e : ℤ} (h1 : q m = 0) (h2 : h m = z) (h3 : t m z = 1) (h4 : t m (z - 1) = 9) (hz : z < e)
    (h5 : ∀ x, z < x → x < e → t m x = 1 ∨ t m x = 6) (h6 : t m e = 0) : ∀ n, m ≤ n → z - 1 ≤ h n := by
  let τ : ℤ → ℕ := fun x => if x < z - 1 then 0 else if x = z - 1 then 1 else if x ≤ e then 2 else 3
  have t2 : ∀ x, z ≤ x → x ≤ e → τ x = 2 := fun x h1 h2 => by show (if x < z - 1 then 0 else if x = z - 1 then 1 else if x ≤ e then 2 else 3) = 2; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
  have t3 : ∀ x, e < x → τ x = 3 := fun x h1 => by show (if x < z - 1 then 0 else if x = z - 1 then 1 else if x ≤ e then 2 else 3) = 3; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have t0 : ∀ x, x < z - 1 → τ x = 0 := fun x h1 => ite_eq_left h1
  have t1 : τ (z - 1) = 1 := by show (if z - 1 < z - 1 then 0 else if z - 1 = z - 1 then 1 else if z - 1 ≤ e then 2 else 3) = 1; rw [ite_eq_right (by omega), ite_eq_left rfl]
  have lt : ∀ x, τ x < 4 := fun x => by
    show (if x < z - 1 then 0 else if x = z - 1 then 1 else if x ≤ e then 2 else 3) < 4
    repeat' split
    all_goals omega
  have nx : ∀ x, (τ x, τ (x + 1)) ∈ [(0, 0), (0, 1), (1, 2), (2, 2), (2, 3), (3, 3)] := fun x => by
    have H : ∀ a b : ℕ, ((a = 0 ∧ (b = 0 ∨ b = 1)) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ (b = 2 ∨ b = 3)) ∨ (a = 3 ∧ b = 3)) → (a, b) ∈ [(0, 0), (0, 1), (1, 2), (2, 2), (2, 3), (3, 3)] := by
      rintro a b (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩) <;> decide
    apply H
    show ((if x < z - 1 then 0 else if x = z - 1 then 1 else if x ≤ e then 2 else 3) = 0 ∧ _) ∨ _
    simp only [τ]
    repeat' split
    all_goals omega
  have i0 : ∃ cL cR, az.Inv τ (q m) (h m) (t m) cL cR := by
    obtain ⟨C, pC, eC⟩ := exL (fun X c => az.dR (τ (-X)) (t m (-X)).val c) (fun X c => (X < -e → c = 2) ∧ (X = -e → c = 2) ∧ (-e < X → X ≤ -z → c < 2)) (-e) 2
      (fun X hX => ⟨fun _ => rfl, fun _ => rfl, fun _ _ => by omega⟩) (fun X hX => by rw [t3 _ (by omega)]; exact (za1.1 _).2)
      (fun X c hX hc => by
        refine ⟨fun _ => by omega, fun _ => by omega, fun k1 k2 => ?_⟩
        rw [t2 (-X) (by omega) (by omega)]
        by_cases k : X = -e
        · rw [hc.2.1 k, k, Int.neg_neg, h6]
          have : az.dR 2 (0 : Fin 12).val 2 = 0 := za1.2.2.1
          rw [this]; decide
        · have c1 := hc.2.2 (by omega) (by omega)
          have w := za1.2.2.2 ⟨c, c1⟩
          rcases h5 (-X) (by omega) (by omega) with e | e <;> rw [e]
          · exact w.1
          · exact w.2.1)
    refine ⟨fun x => if x < z then 0 else 1, fun x => if x < z then 0 else C (-x), fun x _ => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
    · show (if x < z then 0 else 1) < 6
      split <;> omega
    · show (if x < z then 0 else C (-x)) < 9
      rw [ite_eq_right (by omega)]
      rcases Int.lt_trichotomy x e with k | k | k
      · have := (pC (-x)).2.2 (by omega) (by omega); omega
      · have := (pC (-x)).2.1 (by omega); omega
      · have := (pC (-x)).1 (by omega); omega
    · show (if x + 1 < z then 0 else 1) = az.dL _ _ (if x < z then 0 else 1)
      rw [ite_eq_left (c := x < z) (by omega)]
      by_cases k : x = z - 1
      · rw [ite_eq_right (by omega), k, t1, h4]; exact za1.2.1.symm
      · rw [ite_eq_left (by omega), t0 x (by omega)]; exact ((za1.1 _).1).symm
    · show (if x - 1 < z then 0 else C (-(x - 1))) = az.dR _ _ (if x < z then 0 else C (-x))
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have := eC (-x)
      rw [show -(x - 1) = -x + 1 by omega, this, Int.neg_neg]
    · rw [h1, h2, h3, t2 z (Int.le_refl _) (by omega)]
      show az.mem 0 1 2 (if z < z then 0 else 1) (if z < z then 0 else C (-z)) = true
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have c1 := (pC (-z)).2.2 (by omega) (by omega)
      exact (za1.2.2.2 ⟨_, c1⟩).2.2
  intro n hn
  obtain ⟨cL, cR, i⟩ := Aut.inv_until az_chk lt nx (fun n _ => hp n) i0 n hn (fun _ _ _ _ _ _ => rfl)
  by_cases k : z - 1 ≤ h n
  · exact k
  · exfalso
    have im := i.m
    rw [t0 _ (by omega)] at im
    exact Bool.noConfusion (im.symm.trans (za2 _ _ ⟨_, i.bL _ (Int.le_refl _)⟩ ⟨_, i.bR _ (Int.le_refl _)⟩))

theorem fullSweep {n0 n1 : ℕ} {b : ℤ} (T : SweepInfo q h t p n0 n1 b) : Res h t p n1 b (n0 + 1) := by
  have hr := T.g.ov n0 T.h0
  obtain ⟨y, m, e, ht, hh⟩ := T.g.p_ n0
  rw [T.h0.1, T.h0.2] at e
  obtain ⟨rfl, rfl, e3⟩ : (8 : Fin 12) = y ∧ true = m ∧ 0 = q (n0 + 1) := by
    have := Option.some.inj e; simpa only [Prod.mk.injEq] using this
  rw [ite_eq_left rfl, hr] at hh
  rw [hr] at ht
  have tp : t (n0 + 1) p = 8 := by rw [ht, ite_eq_left rfl]
  have tz0 : ∀ x, x ≠ p → t (n0 + 1) x = t n0 x := fun x hx => by rw [ht, ite_eq_right hx]
  have pb := T.pb

  obtain ⟨d, _, d1, d2⟩ := least (P := fun d => t n0 (p + 1 + d) ≠ 1) 0 ⟨(b - p).toNat, Nat.zero_le _, by rw [T.sup _ (by omega)]; decide⟩
  obtain ⟨d', _, d3, d4⟩ := least (P := fun d' => t n0 (p + 1 + d + d') ≠ 6) 0 ⟨(b - p).toNat, Nat.zero_le _, by rw [T.sup _ (by omega)]; decide⟩
  have z1 : ∀ x, p < x → x < p + 1 + d → t n0 x = 1 := fun x x1 x2 => by
    have := Classical.not_not.1 (d2 (x - p - 1).toNat (Nat.zero_le _) (by omega)); rwa [show p + 1 + ((x - p - 1).toNat : ℤ) = x by omega] at this
  have z6 : ∀ x, p + 1 + d ≤ x → x < p + 1 + d + d' → t n0 x = 6 := fun x x1 x2 => by
    have := Classical.not_not.1 (d4 (x - (p + 1 + d)).toNat (Nat.zero_le _) (by omega)); rwa [show p + 1 + (d : ℤ) + ((x - (p + 1 + d)).toNat : ℤ) = x by omega] at this
  have zz : ∀ x, p < x → x < p + 1 + d + d' → t n0 x = 1 ∨ t n0 x = 6 := fun x x1 x2 => by
    by_cases k : x < p + 1 + d
    · exact .inl (z1 x x1 k)
    · exact .inr (z6 x (by omega) x2)
  generalize hE : p + 1 + (d : ℤ) + d' = e at *
  have eb : e ≤ b + 1 := by
    by_cases k : e ≤ b + 1
    · exact k
    · have := T.sup (b + 1) (by omega)
      rcases zz (b + 1) (by omega) (by omega) with k | k <;> rw [this] at k <;> exact absurd k (by decide)
  have run := runA T.g.p_ (d + d') (n0 + 1) e3.symm (fun x x1 x2 => by rw [tz0 x (by omega)]; exact zz x (by omega) (by omega))
  rw [hh] at run
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := run
  have r2 : h (n0 + 1 + (d + d')) = e := by rw [r2]; omega
  have hlt : n0 + 1 + (d + d') < n1 := by
    rcases Nat.lt_trichotomy (n0 + 1 + (d + d')) n1 with k | k | k
    · exact k
    · have := T.h1.1; rw [← k, r1] at this; exact absurd this (by decide)
    · have := r6 n1 (by have := T.hn; omega) k; rw [T.h1.1] at this; exact absurd this (by decide)
  rcases T.pur e (by omega) with te | te | te
  ·
    cases d with
    | zero =>

      exfalso
      obtain ⟨z, mv, e1, ht', hh'⟩ := T.g.p_ (n0 + 1 + (0 + d'))
      rw [r1, r2, r4 e (by omega), tz0 e (by omega), te, fw18.2.2.1] at e1
      obtain ⟨rfl, rfl, e4⟩ : (9 : Fin 12) = z ∧ false = mv ∧ 14 = q (n0 + 1 + (0 + d') + 1) := by
        have := Option.some.inj e1; simpa only [Prod.mk.injEq] using this
      rw [ite_eq_right (by decide), r2] at hh'
      refine runO (p := p) T.g.p_ d' _ e4.symm (by omega) (by rw [ht', ite_eq_right (by omega), r3 p (by omega)]; exact tp) (fun x x1 x2 => ?_)
      rw [ht', ite_eq_right (by omega)]
      exact r5 x (by omega) (by omega) (by rw [tz0 x (by omega)]; exact z6 x (by omega) (by omega))
    | succ d =>
      have w1 : t (n0 + 1) (p + 1) = 1 := by rw [tz0 _ (by omega)]; exact z1 _ (by omega) (by omega)
      refine restart T (by omega) (by have := T.hn; omega) (e := e) (cL := fun x => if x ≤ p then 0 else 1) (by omega) (by omega) (fun x _ => ?_) (fun x hx => ?_) (fun x x1 x2 => ?_) (fun _ => by rw [tz0 e (by omega)]; exact te)
        (fun x hx => tz0 x (by omega)) (fun c c1 c2 c3 c4 => ?_) (fun y' e' _ E' => following T _ (n0 + 1) rfl (by omega) (by have := T.hn; omega) _ y' e' rfl E')
      · show (if x ≤ p then 0 else 1) < 52
        split <;> omega
      · rw [hh] at hx
        show (if x + 1 ≤ p then 0 else 1) = A2.dL _ _ (if x ≤ p then 0 else 1)
        rw [ite_eq_left (c := x ≤ p) (by omega)]
        by_cases hx2 : x = p
        · rw [ite_eq_right (by omega), hx2, tau1, tp]; exact fw2.2.symm
        · rw [ite_eq_left (by omega), tau0 (by omega), tz0 x hx2]; exact (fw2.1 _ (T.hl x (by omega))).symm
      · rw [tz0 x (by omega)]; exact zz x (by omega) x2
      · rw [hh] at c2 c3 c4 ⊢
        rw [← e3, w1]
        show A2.mem 0 1 2 (if p + 1 ≤ p then 0 else 1) _ = true
        rw [ite_eq_right (by omega)]
        have cE : A2.dR 2 0 (c e) = 1 := by
          rcases (show c e = 0 ∨ c e = 1 by have := c1 e (Int.le_refl _); omega) with k | k <;> rw [k]
          · exact fw3.2.2.2.2.2.2.1
          · exact fw3.2.2.2.2.2.2.2

        have F : ∀ k : ℕ, p + 1 ≤ e - 1 - k → (p + 1 + ((d + 1 : ℕ) : ℤ) ≤ e - 1 - k + 1 → c (e - 1 - k) = 1 ∨ c (e - 1 - k) = 3) ∧ (c (e - 1 - k) = 1 ∨ c (e - 1 - k) = 2 ∨ c (e - 1 - k) = 3 ∨ c (e - 1 - k) = 4) := by
          intro k
          induction k with
          | zero =>
            intro _
            have := c3 e (by omega) (Int.le_refl _)
            rw [tz0 e (by omega), te] at this
            have : c (e - 1) = 1 := this.trans cE
            rw [show e - 1 - ((0 : ℕ) : ℤ) = e - 1 by omega]
            exact ⟨fun _ => .inl this, .inl this⟩
          | succ k ih =>
            intro hk
            have ih := ih (by omega)
            have := c3 (e - 1 - k) (by omega) (by omega)
            rw [tz0 _ (by omega), show e - 1 - (k : ℤ) - 1 = e - 1 - ((k + 1 : ℕ) : ℤ) by omega] at this
            by_cases k1 : e - 1 - (k : ℤ) < p + 1 + ((d + 1 : ℕ) : ℤ)
            · rw [z1 _ (by omega) k1] at this
              refine ⟨fun _ => by omega, ?_⟩
              rw [this]
              rcases ih.2 with j | j | j | j <;> rw [j]
              · exact .inr (.inl fw3b.2.2.1)
              · exact .inr (.inl fw3b.2.2.2.1)
              · exact .inr (.inr (.inr fw3b.2.2.2.2.1))
              · exact .inr (.inr (.inr fw3b.2.2.2.2.2))
            · rw [z6 _ (by omega) (by omega)] at this
              have : c (e - 1 - ((k + 1 : ℕ) : ℤ)) = 3 := by
                rw [this]
                rcases ih.1 (by omega) with j | j <;> rw [j]
                · exact fw3b.1
                · exact fw3b.2.1
              exact ⟨fun _ => .inr this, .inr (.inr (.inl this))⟩
        have := (F (e - 1 - (p + 1)).toNat (by omega)).2
        rw [show e - 1 - ((e - 1 - (p + 1)).toNat : ℤ) = p + 1 by omega] at this
        refine fw1 ⟨_, c4 (p + 1) (Int.le_refl _)⟩ ?_
        rcases this with j | j | j | j
        · exact .inl (Fin.ext j)
        · exact .inr (.inl (Fin.ext j))
        · exact .inr (.inr (.inl (Fin.ext j)))
        · exact .inr (.inr (.inr (Fin.ext j)))
  ·
    exfalso
    have d0 : d' ≠ 0 := fun k => by subst k; exact d1 (by rw [show p + 1 + (d : ℤ) = e by omega]; exact te)
    obtain ⟨k, _, k1, k2⟩ := least (P := fun k => t n0 (e + 1 + k) = 0) 0 ⟨(b + 1 - e).toNat, Nat.zero_le _, T.sup _ (by omega)⟩
    have := deadA T.g.p_ (z := e) (e := e + 1 + k) r1 r2 (by rw [r4 e (by omega), tz0 e (by omega)]; exact te)
      (r5 (e - 1) (by omega) (by omega) (by rw [tz0 _ (by omega)]; exact z6 _ (by omega) (by omega))) (by omega)
      (fun x x1 x2 => by
        rw [r4 x (by omega), tz0 x (by omega)]
        have := k2 (x - (e + 1)).toNat (Nat.zero_le _) (by omega)
        rw [show e + 1 + ((x - (e + 1)).toNat : ℤ) = x by omega] at this
        exact (T.pur x (by omega)).resolve_left this) (by rw [r4 _ (by omega), tz0 _ (by omega)]; exact k1) n1 (by omega)
    rw [T.g.ov n1 T.h1] at this
    omega
  · exact absurd te d3
end M16x12.F
