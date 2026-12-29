import IntermediateMachine.M16x12.Phase1
/-! In the first phase of a sweep the number of `g` left of the border grows by a bounded amount. -/

namespace M16x12.F
open IntermediateMachine
variable {q : ℕ → Fin 16} {h : ℕ → ℤ} {t : ℕ → ℤ → Fin 12} {p : ℤ}

theorem tabP : M 1 8 = some (8, true, 1) ∧ M 10 8 = some (8, false, 11) ∧ M 4 8 = some (8, false, 11) ∧ M 14 8 = none := by decide +kernel
theorem tabQ : (∀ (q : Fin 16) (s : Fin 12) y, M q s ≠ some (y, false, 1)) ∧ ∀ (q : Fin 16) (s : Fin 12), (q = 0 ∨ q = 4 ∨ q = 14 ∨ q = 15) → (M q s).elim true (fun e => decide (e.2.2 ≠ 12)) = true := by decide +kernel

theorem readL {τ : ℤ → ℕ} (hτ : Tag p τ) {x0 s : ℤ} {t0 : ℤ → Fin 12} {cL : ℤ → ℕ} (bL : ∀ x, x ≤ x0 → cL x < 81) (eL : ∀ x, x < x0 → cL (x + 1) = A6.dL (τ x) (t0 x).val (cL x))
    (hT : ∀ x, p < x → x < s → tx (t0 x).val = true) (hs : tx (t0 s).val = false) (hps : p < s) (hx : p < x0) (h22 : ∀ x, p < x → x < x0 → τ x = 2) :
    cL x0 ≠ 0 ∧ inTxt (cL x0) = decide (x0 ≤ s) := by
  have key : ∀ d : ℕ, p + 1 + d ≤ x0 → cL (p + 1 + d) ≠ 0 ∧ inTxt (cL (p + 1 + d)) = decide (p + 1 + d ≤ s) := by
    intro d
    induction d with
    | zero =>
      intro hd
      have e := eL p (by omega)
      have b := bL (p + 1) (by omega)
      rw [hτ.pp] at e
      rw [e] at b
      have := kt2b _ ⟨_, bL p (by omega)⟩ b
      rw [show p + 1 + ((0 : ℕ) : ℤ) = p + 1 by omega, e, decide_eq_true (show p + 1 ≤ s by omega)]
      have k : A6.dL 1 (t0 p).val (cL p) = 1 := this
      rw [k]; exact ⟨by decide, kt1.2.1⟩
    | succ d ih =>
      intro hd
      obtain ⟨i1, i2⟩ := ih (by omega)
      have e := eL (p + 1 + d) (by omega)
      have b := bL (p + 1 + d + 1) (by omega)
      rw [h22 _ (by omega) (by omega)] at e
      rw [e] at b
      have k := kt2 (t0 (p + 1 + d)) ⟨_, bL (p + 1 + d) (by omega)⟩ (fun h => i1 (congrArg Fin.val h)) b
      rw [show p + 1 + ((d + 1 : ℕ) : ℤ) = p + 1 + d + 1 by omega, e]
      refine ⟨k.1, k.2.trans ?_⟩
      show (inTxt (cL (p + 1 + d)) && tx (t0 (p + 1 + d)).val) = _
      rw [i2]
      rcases Int.lt_trichotomy (p + 1 + (d : ℤ)) s with j | j | j
      · rw [hT _ (by omega) j, decide_eq_true (show p + 1 + (d : ℤ) ≤ s by omega), decide_eq_true (show p + 1 + (d : ℤ) + 1 ≤ s by omega)]; rfl
      · rw [j, hs, Bool.and_false, decide_eq_false (by omega)]
      · rw [decide_eq_false (show ¬ p + 1 + (d : ℤ) ≤ s by omega), decide_eq_false (by omega)]; rfl
  have := key (x0 - p - 1).toNat (by omega)
  rwa [show p + 1 + ((x0 - p - 1).toNat : ℤ) = x0 by omega] at this
theorem Tag.two {τ : ℤ → ℕ} (h : Tag p τ) {x0 : ℤ} (h0 : τ x0 = 2) : ∀ x, p < x → x < x0 → τ x = 2 := by
  intro x h1 h2
  rcases h with rfl | ⟨y, e, a1, a2, rfl⟩
  · exact tau2 h1
  · have : x0 < y := by
      unfold tY at h0; revert h0
      repeat' split
      all_goals omega
    exact tY2 h1 (by omega)
theorem Phi_same {t0 t1 : ℤ → Fin 12} {s b : ℤ} (h : ∀ x, s ≤ x → t1 x = t0 x) : Phi t1 s b = Phi t0 s b := total_congr _ (fun x h1 _ => h x h1)

structure Ph (q : ℕ → Fin 16) (h : ℕ → ℤ) (t : ℕ → ℤ → Fin 12) (p b a : ℤ) (D G0 : ℕ) (τ : ℤ → ℕ) (s : ℤ) (j : ℕ) : Prop where
  T : ∀ x, p < x → x < s → tx (t j x).val = true
  S : tx (t j s).val = false
  i : ∃ cL cR, A6.Inv τ (q j) (h j) (t j) cL cR
  c : total isg (t j) a D ≤ G0 + Phi (t j) s b ∨ (total isg (t j) a D ≤ G0 + Phi (t j) s b + 1 ∧ ((q j = 1 ∧ h j ≤ p) ∨ (p < h j ∧ ∃ cL cR, A8.Inv τ (q j) (h j) (t j) cL cR)))

theorem phStep (g : Bd q h t p) {n0 n1 j : ℕ} {b a : ℤ} {D G0 : ℕ} (hl : ∀ x, x < p → clp (t n0 x)) (hD : a + D = p) (hn : j < n1) (h1 : h n1 = p) (hB : h j ≤ b) {τ : ℤ → ℕ} (hτ : Tag p τ) {s : ℤ} (hps : p < s)
    (h8 : t j p = 8) (h12 : q j ≠ 12) (h12' : q (j + 1) ≠ 12) (G : Ga q h t p n0 j) (P : Ph q h t p b a D G0 τ s j) : Ga q h t p n0 (j + 1) ∧ Ph q h t p b a D G0 τ s (j + 1) := by
  obtain ⟨cL, cR, i⟩ := P.i
  have hpas := g.p_ j
  have step6 : ok6 (q j).val (t j (h j)).val (τ (h j)) = true → ∃ cL cR, A6.Inv τ (q (j + 1)) (h (j + 1)) (t (j + 1)) cL cR := fun hok => AutS.inv_step comp33.2.1 A6_chk hτ.lt hτ.nx hpas i hok
  have n12 : Nat.beq (q j).val 12 = false := beqF (fun k => h12 (Fin.ext k))
  rcases Int.lt_trichotomy (h j) p with k | k | k
  ·
    obtain ⟨G', w1, w2, w3⟩ := gaStep g.p_ hl G k h12' a D
    have hok : ok6 (q j).val (t j (h j)).val (τ (h j)) = true := by unfold ok6; rw [n12, hτ.z k]; rfl
    have ph : Phi (t (j + 1)) s b = Phi (t j) s b := Phi_same (fun x hx => w2 x (by omega))
    refine ⟨G', fun x x1 x2 => by rw [w2 x (by omega)]; exact P.T x x1 x2, by rw [w2 s (by omega)]; exact P.S, step6 hok, ?_⟩
    rw [ph]
    rcases w3 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
    · rw [a3]
      rcases P.c with c | ⟨c1, _⟩
      · exact .inl c
      · exact .inr ⟨c1, .inl ⟨a2, w1⟩⟩
    · rw [a3]
      rcases P.c with c | ⟨_, c2 | c2⟩
      · exact .inl c
      · rw [a1] at c2; exact absurd c2.1 (by decide)
      · omega
    · rcases P.c with c | ⟨_, c2 | c2⟩
      · exact .inr ⟨by omega, .inl ⟨a2, w1⟩⟩
      · rw [a1] at c2; exact absurd c2.1 (by decide)
      · omega
  ·
    have im := i.m
    rw [k, hτ.pp, h8] at im
    obtain ⟨y, mv, e1, ht, hh⟩ := hpas
    rw [k, h8] at e1
    have hq : q j = 1 ∨ q j = 10 := by
      rcases (ks1 (q j) 8 ⟨_, i.bL p (by omega)⟩).2 with z | z | ⟨_, _, z | z | z⟩
      · exact (rrow0 z im).elim
      · rw [z] at e1; cases e1
      · exact .inl z
      · exact .inr z
      · exact absurd z h12
    have hok : ok6 (q j).val (t j (h j)).val (τ (h j)) = true := by unfold ok6; rw [n12, k, hτ.pp]; rfl
    have hy : (8 : Fin 12) = y := by
      rcases hq with z | z <;> rw [z] at e1
      · rw [tabP.1] at e1; have := Option.some.inj e1; simp only [Prod.mk.injEq] at this; exact this.1
      · rw [tabP.2.1] at e1; have := Option.some.inj e1; simp only [Prod.mk.injEq] at this; exact this.1
    have et : t (j + 1) = t j := funext fun x => by
      rw [ht]; by_cases kx : x = h j
      · rw [ite_eq_left kx, kx, k, h8, hy]
      · rw [ite_eq_right kx]
    have G1 : h (j + 1) < p → q (j + 1) = 11 := fun hz => by
      rcases hq with z | z <;> rw [z] at e1
      · rw [tabP.1] at e1; have := Option.some.inj e1; simp only [Prod.mk.injEq] at this
        rw [← this.2.1, ite_eq_left rfl] at hh; omega
      · rw [tabP.2.1] at e1; have := Option.some.inj e1; simp only [Prod.mk.injEq] at this; exact this.2.2.symm
    refine ⟨⟨by rw [et]; exact G.e, fun hz => ⟨fun z z1 z2 => ?_, .inr (G1 hz)⟩⟩, by rw [et]; exact P.T, by rw [et]; exact P.S, step6 hok, ?_⟩
    · rw [hh] at z1; split at z1 <;> omega
    · rw [et]
      rcases P.c with c | ⟨c1, c2 | c2⟩
      · exact .inl c
      · refine .inr ⟨c1, .inr ?_⟩
        rw [c2.1] at e1
        rw [tabP.1] at e1; have := Option.some.inj e1; simp only [Prod.mk.injEq] at this
        refine ⟨by rw [hh, ← this.2.1, ite_eq_left rfl]; omega, ?_⟩
        rw [← et]
        have i8 : A8.Inv τ (q j) (h j) (t j) cL cR := by
          refine ⟨i.bL, i.bR, i.eL, i.eR, ?_⟩
          rw [k, hτ.pp, h8, c2.1]
          rw [c2.1] at im
          have l0 : cL p = 0 := by
            rcases (ks1 1 8 ⟨_, i.bL p (by omega)⟩).2 with z | z | ⟨z, _⟩
            · exact (rrow0 z im).elim
            · rw [tabP.1] at z; cases z
            · exact congrArg Fin.val z
          rw [l0] at im ⊢
          exact kb1 ⟨_, i.bR p (by omega)⟩ im
        have hp2 := g.p_ j
        refine AutS.inv_step A8_comp A8_chk hτ.lt hτ.nx hp2 i8 ?_
        unfold ok8
        have : upR (q j).val (t j (h j)).val (τ (h j)) (cL (h j)) = false := by unfold upR; rw [k, hτ.pp]; rfl
        rw [hok, this]; rfl
      · omega
  ·
    have im := i.m
    have t2 := hτ.w k
    have t7 := hτ.lt (h j)
    obtain ⟨y, mv, e1, ht, hh⟩ := g.p_ j
    have hge : p ≤ h (j + 1) := by rw [hh]; split <;> omega
    have left : ∀ x, x ≤ p → t (j + 1) x = t j x := fun x hx => by rw [ht, ite_eq_right (by omega)]
    have gc : total isg (t (j + 1)) a D = total isg (t j) a D := total_congr D (fun x x1 x2 => left x (by omega))
    have G' : Ga q h t p n0 (j + 1) := ⟨fun x hx => by rw [left x (by omega)]; exact G.e x hx, fun hz => by omega⟩

    have hok : ok6 (q j).val (t j (h j)).val (τ (h j)) = true := by
      by_cases k3 : τ (h j) = 3
      · rw [k3] at im
        rcases kc1 (q j) (t j (h j)) ⟨_, i.bL _ (Int.le_refl _)⟩ with z | z | z | z | ⟨z, z2⟩
        · exact (rrow0 z im).elim
        · rw [k3]; exact z
        · rw [z] at e1; cases e1
        · exact absurd z h12
        · exact (dead9 g.p_ (by omega) h1 hτ i k3 (rrow1 z im) z2).elim
      · unfold ok6; rw [n12, beqF k3]; rfl
    have i' := step6 hok

    have W : (∀ x, p < x → x < s → tx (t (j + 1) x).val = true) ∧ tx (t (j + 1) s).val = false ∧ Phi (t j) s b ≤ Phi (t (j + 1)) s b ∧
        ∀ l8 : ℕ, inTxt l8 = decide (h j ≤ s) → upR (q j).val (t j (h j)).val (τ (h j)) l8 = true → Phi (t j) s b + 1 ≤ Phi (t (j + 1)) s b := by
      by_cases k3 : τ (h j) = 2
      · have ll := readL hτ i.bL i.eL P.T P.S hps k (hτ.two k3)
        rw [k3] at im
        have w := ((kw1 (q j) (t j (h j)) ⟨_, i.bL _ (Int.le_refl _)⟩).resolve_left (fun z => rrow0 z im)).resolve_left (fun z => ll.1 (congrArg Fin.val z))
        rw [e1] at w
        have w : (if inTxt (cL (h j)) = true ∧ tx (t j (h j)).val = true then tx y.val else decide (rk (t j (h j)).val ≤ rk y.val) && (!(inTxt (cL (h j))) || !(tx y.val))) = true := w
        rw [ll.2] at w
        by_cases ks : h j < s
        · rw [ite_eq_left ⟨decide_eq_true (by omega), P.T _ k ks⟩] at w
          have ph : Phi (t (j + 1)) s b = Phi (t j) s b := Phi_same (fun x hx => by rw [ht, ite_eq_right (by omega)])
          refine ⟨fun x x1 x2 => ?_, by rw [ht, ite_eq_right (by omega)]; exact P.S, by omega, fun l8 h8l hu => ?_⟩
          · rw [ht]; by_cases kx : x = h j
            · rw [ite_eq_left kx]; exact w
            · rw [ite_eq_right kx]; exact P.T x x1 x2
          · exfalso
            unfold upR at hu
            rw [h8l, decide_eq_true (show h j ≤ s by omega), P.T _ k ks] at hu
            simp at hu
        · have c0 : ¬ (decide (h j ≤ s) = true ∧ tx (t j (h j)).val = true) := by
            rintro ⟨z1, z2⟩
            have : h j = s := by have := of_decide_eq_true z1; omega
            rw [this, P.S] at z2; cases z2
          rw [ite_eq_right c0, Bool.and_eq_true] at w
          have up := total_upd (φ := rkf) ht (a := s) (b + 1 - s).toNat (by omega) (by omega)
          have r1 := of_decide_eq_true w.1
          refine ⟨fun x x1 x2 => by rw [ht, ite_eq_right (by omega)]; exact P.T x x1 x2, ?_, ?_, fun l8 h8l hu => ?_⟩
          · rw [ht]; by_cases kx : s = h j
            · rw [ite_eq_left kx]
              have := w.2
              rw [decide_eq_true (show h j ≤ s by omega)] at this
              simpa using this
            · rw [ite_eq_right kx]; exact P.S
          · unfold Phi; unfold rkf at up ⊢; omega
          · unfold upR at hu
            rw [Bool.and_eq_true] at hu
            have hu := hu.2
            rw [ku1, e1] at hu
            have r2 : rk (t j (h j)).val < rk y.val := of_decide_eq_true hu
            unfold Phi; unfold rkf at up ⊢; omega
      · have w := ((kw2 (q j) (t j (h j)) ⟨_, i.bL _ (Int.le_refl _)⟩ ⟨_, t7⟩ (show 3 ≤ τ (h j) by omega)).resolve_left (fun z => rrow0 z im)).resolve_left (fun z => by
          have z : ok6 (q j).val (t j (h j)).val (τ (h j)) = false := z
          rw [hok] at z; cases z)
        rw [e1] at w
        have w : y = t j (h j) := of_decide_eq_true w
        have et : t (j + 1) = t j := funext fun x => by
          rw [ht]; by_cases kx : x = h j
          · rw [ite_eq_left kx, kx, w]
          · rw [ite_eq_right kx]
        rw [et]
        refine ⟨P.T, P.S, Nat.le_refl _, fun l8 _ hu => ?_⟩
        unfold upR at hu
        rw [beqF k3] at hu; cases hu
    obtain ⟨W1, W2, W3, W4⟩ := W
    refine ⟨G', W1, W2, i', ?_⟩
    rw [gc]
    rcases P.c with c | ⟨c1, c2 | ⟨_, cL8, cR8, i8⟩⟩
    · exact .inl (by omega)
    · omega
    ·
      by_cases hu : upR (q j).val (t j (h j)).val (τ (h j)) (cL8 (h j)) = true
      · left
        have t22 : τ (h j) = 2 := by
          unfold upR at hu
          rw [Bool.and_eq_true, Bool.and_eq_true] at hu
          exact Nat.eq_of_beq_eq_true hu.1.1
        have ll := readL hτ i8.bL i8.eL P.T P.S hps k (hτ.two t22)
        have := W4 _ ll.2 hu
        omega
      · right
        refine ⟨by omega, .inr ?_⟩
        have i9 := AutS.inv_step A8_comp A8_chk hτ.lt hτ.nx (g.p_ j) i8 (by
          unfold ok8; rw [hok, Bool.eq_false_iff.2 hu]; rfl)
        obtain ⟨c5, c6, i9⟩ := i9
        refine ⟨?_, c5, c6, i9⟩
        by_cases kp : h (j + 1) = p
        · exfalso
          have im9 := i9.m
          rw [kp, hτ.pp] at im9
          rcases kb2 (q (j + 1)) (t (j + 1) p) ⟨_, i9.bL p (by omega)⟩ with z | z | z
          · have : mv = false := by
              cases mv with
              | false => rfl
              | true => rw [ite_eq_left rfl] at hh; omega
            rw [z, this] at e1; exact tabQ.1 _ _ _ e1
          · exact rrow0 z im9
          · obtain ⟨_, _, e2, _⟩ := g.p_ (j + 1)
            rw [kp, z] at e2; cases e2
        · omega
end M16x12.F
