import IntermediateMachine.M16x12.Phase2
import IntermediateMachine.M16x12.RightSide
/-! From an overflow until the first action of state M. -/

namespace M16x12.F
open IntermediateMachine
variable {q : ℕ → Fin 16} {h : ℕ → ℤ} {t : ℕ → ℤ → Fin 12} {p : ℤ}

theorem keep8 {n0 n1 : ℕ} {b : ℤ} (T : SweepInfo q h t p n0 n1 b) {m : ℕ} (hm : ∀ j, n0 < j → j < m → q j ≠ 12) : ∀ j, n0 < j → j ≤ m → t j p = 8 := by
  have tab : ∀ (q : Fin 16) y m p, M q 8 = some (y, m, p) → y = 10 → q = 12 := by decide +kernel
  intro j
  induction j with
  | zero => intro h1; omega
  | succ j ih =>
    intro h1 h2
    obtain ⟨y, mv, e1, ht, _⟩ := T.g.p_ j
    by_cases k : j = n0
    · rw [k] at e1 ht ⊢
      rw [T.h0.1, T.h0.2] at e1
      have hy : (8 : Fin 12) = y := by have := Option.some.inj e1; simp only [Prod.mk.injEq] at this; exact this.1
      rw [ht, ite_eq_left (T.g.ov n0 T.h0).symm, hy]
    · have i := ih (by omega) (by omega)
      rcases T.g.k (j + 1) with r | r
      · exact r
      · exfalso
        rw [ht] at r
        by_cases kx : p = h j
        · rw [ite_eq_left kx] at r
          rw [← kx, i] at e1
          exact hm j (by omega) (by omega) (tab _ _ _ _ e1 r)
        · rw [ite_eq_right kx, i] at r; exact absurd r (by decide)

structure OverflowData (q : ℕ → Fin 16) (h : ℕ → ℤ) (t : ℕ → ℤ → Fin 12) (p a : ℤ) (D G0 : ℕ) (τ : ℤ → ℕ) (j : ℕ) : Prop where
  i : ∃ cL cR, A7.Inv τ (q j) (h j) (t j) cL cR
  c : total isg (t j) a D ≤ G0 ∨ (total isg (t j) a D ≤ G0 + 1 ∧ q j = 1 ∧ h j ≤ p)

theorem debStep (g : Bd q h t p) {n0 j : ℕ} {a : ℤ} {D G0 : ℕ} (hl : ∀ x, x < p → clp (t n0 x)) (hD : a + D = p) {τ : ℤ → ℕ} (hτ : Tag p τ)
    (h8 : t j p = 8) (h12 : q j ≠ 12) (h12' : q (j + 1) ≠ 12) (G : Ga q h t p n0 j) (P : OverflowData q h t p a D G0 τ j) (hB : ¬ (q j = 1 ∧ h j = p)) :
    Ga q h t p n0 (j + 1) ∧ OverflowData q h t p a D G0 τ (j + 1) := by
  obtain ⟨cL, cR, i⟩ := P.i
  have hpas := g.p_ j
  have n12 : Nat.beq (q j).val 12 = false := beqF (fun k => h12 (Fin.ext k))
  have step : ok7 (q j).val (t j (h j)).val (τ (h j)) = true → ∃ cL cR, A7.Inv τ (q (j + 1)) (h (j + 1)) (t (j + 1)) cL cR := fun hok => AutS.inv_step comp33.1 A7_chk hτ.lt hτ.nx hpas i hok
  rcases Int.lt_trichotomy (h j) p with k | k | k
  · obtain ⟨G', w1, w2, w3⟩ := gaStep g.p_ hl G k h12' a D
    have q11 : q j = 1 ∨ q j = 11 := by rcases (G.z k).2 with z | z; exact .inl z.1; exact .inr z
    have hok : ok7 (q j).val (t j (h j)).val (τ (h j)) = true := by
      unfold ok7; rw [n12, hτ.z k]; rcases q11 with z | z <;> rw [z] <;> rfl
    refine ⟨G', step hok, ?_⟩
    rcases w3 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
    · rw [a3]
      rcases P.c with c | ⟨c1, _⟩
      · exact .inl c
      · exact .inr ⟨c1, a2, w1⟩
    · rw [a3]
      rcases P.c with c | ⟨_, c2, _⟩
      · exact .inl c
      · rw [a1] at c2; exact absurd c2 (by decide)
    · rcases P.c with c | ⟨_, c2, _⟩
      · exact .inr ⟨by omega, a2, w1⟩
      · rw [a1] at c2; exact absurd c2 (by decide)
  · have im := i.m
    rw [k, hτ.pp, h8] at im
    obtain ⟨y, mv, e1, ht, hh⟩ := hpas
    rw [k, h8] at e1
    have hq : q j = 4 := by
      rcases (kg4 (q j) 8 ⟨_, i.bL p (by omega)⟩).2.1 with z | z | z | z | z
      · exact (rrow0 z im).elim
      · exact absurd ⟨z, k⟩ hB
      · exact z
      · exact absurd z h12
      · rw [z, tabP.2.2.2] at e1; cases e1
    rw [hq, tabP.2.2.1] at e1
    obtain ⟨rfl, rfl, e3⟩ : (8 : Fin 12) = y ∧ false = mv ∧ 11 = q (j + 1) := by have := Option.some.inj e1; simpa only [Prod.mk.injEq] using this
    rw [ite_eq_right (by decide)] at hh
    have et : t (j + 1) = t j := funext fun x => by
      rw [ht]; by_cases kx : x = h j
      · rw [ite_eq_left kx, kx, k, h8]
      · rw [ite_eq_right kx]
    refine ⟨⟨by rw [et]; exact G.e, fun hz => ⟨fun z z1 z2 => by omega, .inr e3.symm⟩⟩, step (by unfold ok7; rw [k, hτ.pp, h8, hq]; rfl), ?_⟩
    rw [et]
    rcases P.c with c | ⟨_, c2, _⟩
    · exact .inl c
    · rw [hq] at c2; exact absurd c2 (by decide)
  · have im := i.m
    have t2 := hτ.w k
    have t7 := hτ.lt (h j)
    obtain ⟨y, mv, e1, ht, hh⟩ := hpas
    have hge : p ≤ h (j + 1) := by rw [hh]; split <;> omega
    have left : ∀ x, x ≤ p → t (j + 1) x = t j x := fun x hx => by rw [ht, ite_eq_right (by omega)]
    have gc : total isg (t (j + 1)) a D = total isg (t j) a D := total_congr D (fun x x1 x2 => left x (by omega))
    have t22 : τ (h j) = 2 := by
      have r := (kg4 (q j) (t j (h j)) ⟨_, i.bL _ (Int.le_refl _)⟩).2.2.2
      rcases (show τ (h j) = 2 ∨ τ (h j) = 3 ∨ τ (h j) = 4 ∨ τ (h j) = 5 ∨ τ (h j) = 6 by omega) with z | z | z | z | z
      · exact z
      · rw [z] at im; exact (rrow0 r.1 im).elim
      · rw [z] at im; exact (rrow0 r.2.1 im).elim
      · rw [z] at im; exact (rrow0 r.2.2.1 im).elim
      · rw [z] at im; exact (rrow0 r.2.2.2 im).elim
    refine ⟨⟨fun x hx => by rw [left x (by omega)]; exact G.e x hx, fun hz => by omega⟩, step (by unfold ok7; rw [n12, t22, show Nat.beq 2 1 = false from rfl, show Nat.beq 2 3 = false from rfl, show Nat.beq 2 0 = false from rfl]; rfl), ?_⟩
    rw [gc]
    rcases P.c with c | ⟨_, _, c3⟩
    · exact .inl c
    · omega

theorem phase1 {n0 n1 : ℕ} {b : ℤ} (T : SweepInfo q h t p n0 n1 b) (hB : ∀ j, n0 ≤ j → j ≤ n1 → h j ≤ b) : ∃ m, n0 < m ∧ m < n1 ∧ q m = 12 ∧ h m ≤ p ∧ t m p = 8 ∧
    (t m (h m - 1) = 0 ∨ t m (h m - 1) = 8) ∧ (∀ x, h m ≤ x → x < p → gs (t m x)) ∧ (∀ x, x < p → eqv (t m x) (t n0 x)) ∧ (∀ x, p < x → t m x = t (m - 1) x) ∧
    ∀ (a : ℤ) (D : ℕ), a + D = p → total isg (t m) a D ≤ total isg (t n0) a D + 5 * (b + 1 - p).toNat := by
  have hp1 := T.g.ov n1 T.h1

  have ex : ∃ m, n0 + 1 ≤ m ∧ (m < n1 ∧ q m = 12) := by
    apply Classical.byContradiction
    intro hno
    have := keep8 T (m := n1) (fun j j1 j2 e => hno ⟨j, by omega, j2, e⟩) n1 T.hn (Nat.le_refl _)
    have h10 := T.h1.2
    rw [hp1, this] at h10; exact absurd h10 (by decide)
  obtain ⟨m, m0, ⟨m1, m2⟩, m3⟩ := least (n0 + 1) ex
  have no12 : ∀ j, n0 < j → j < m → q j ≠ 12 := fun j j1 j2 e => m3 j (by omega) j2 ⟨by omega, e⟩
  have g8 := keep8 T no12
  obtain ⟨τ, hτ, i0⟩ := start7 T
  have hhs : h (n0 + 1) = p + 1 ∧ (∀ x, x ≠ p → t (n0 + 1) x = t n0 x) ∧ q (n0 + 1) = 0 := by
    obtain ⟨y, mv, e, ht, hh⟩ := T.g.p_ n0
    rw [T.h0.1, T.h0.2] at e
    obtain ⟨_, rfl, e3⟩ : (8 : Fin 12) = y ∧ true = mv ∧ 0 = q (n0 + 1) := by have := Option.some.inj e; simpa only [Prod.mk.injEq] using this
    rw [ite_eq_left rfl, T.g.ov n0 T.h0] at hh
    exact ⟨hh, fun x hx => by rw [ht, T.g.ov n0 T.h0, ite_eq_right hx], e3.symm⟩
  have hbl : ∀ d, n0 + d ≤ n1 → t (n0 + d) (b + 1) = 0 := fun d hd => by
    rw [unchanged T.g.p_ d (fun j j1 j2 e => by have := hB j j1 (by omega); omega)]; exact T.sup _ (by omega)

  have key : ∀ (a : ℤ) (D : ℕ), a + D = p → ∀ d, n0 + 1 + d < m → Ga q h t p n0 (n0 + 1 + d) ∧
      ((OverflowData q h t p a D (total isg (t n0) a D) τ (n0 + 1 + d) ∧ ¬ (q (n0 + 1 + d) = 1 ∧ h (n0 + 1 + d) = p)) ∨ ∃ s, p < s ∧ Ph q h t p b a D (total isg (t n0) a D) τ s (n0 + 1 + d)) := by
    intro a D hD d
    induction d with
    | zero =>
      intro _
      refine ⟨⟨fun x hx => by rw [show n0 + 1 + 0 = n0 + 1 by omega, hhs.2.1 x (by omega)]; exact .inl rfl, fun hz => by rw [show n0 + 1 + 0 = n0 + 1 by omega, hhs.1] at hz; omega⟩, .inl ⟨⟨i0, .inl ?_⟩, fun hz => ?_⟩⟩
      · exact Nat.le_of_eq (total_congr D (fun x x1 x2 => hhs.2.1 x (by omega)))
      · have := hz.1; rw [show n0 + 1 + 0 = n0 + 1 by omega, hhs.2.2] at this; exact absurd this (by decide)
    | succ d ih =>
      intro hd
      obtain ⟨G, P⟩ := ih (by omega)
      have a8 := g8 (n0 + 1 + d) (by omega) (by omega)
      have b1 := no12 (n0 + 1 + d) (by omega) (by omega)
      have b2 := no12 (n0 + 1 + d + 1) (by omega) (by omega)
      rw [show n0 + 1 + (d + 1) = n0 + 1 + d + 1 by omega]
      rcases P with ⟨P, hnB⟩ | ⟨s, hs, P⟩
      · obtain ⟨G', P'⟩ := debStep T.g T.hl hD hτ a8 b1 b2 G P hnB
        refine ⟨G', ?_⟩
        by_cases kB : q (n0 + 1 + d + 1) = 1 ∧ h (n0 + 1 + d + 1) = p
        · right
          obtain ⟨cL, cR, i⟩ := P'.i
          have i6 := toward6 T.g hτ kB.1 kB.2 (g8 _ (by omega) (by omega)) (fun x hx => eqv_cl (G'.e x hx) (T.hl x hx)) i
          obtain ⟨u, _, u1, u2⟩ := least (P := fun u => tx (t (n0 + 1 + d + 1) (p + 1 + u)).val = false) 0 ⟨(b - p).toNat, Nat.zero_le _, by
            rw [show p + 1 + ((b - p).toNat : ℤ) = b + 1 by have := T.pb; omega, show n0 + 1 + d + 1 = n0 + (d + 2) by omega, hbl _ (by omega)]; rfl⟩
          refine ⟨p + 1 + u, by omega, ⟨fun x x1 x2 => ?_, u1, i6, .inr ⟨?_, .inl ⟨kB.1, by omega⟩⟩⟩⟩
          · have := u2 (x - p - 1).toNat (Nat.zero_le _) (by omega)
            rw [show p + 1 + ((x - p - 1).toNat : ℤ) = x by omega] at this
            exact Bool.eq_true_of_not_eq_false this
          · rcases P'.c with c | c
            · omega
            · have := c.1; omega
        · exact .inl ⟨P', kB⟩
      · obtain ⟨G', P'⟩ := phStep T.g (n1 := n1) T.hl hD (by omega) hp1 (hB _ (by omega) (by omega)) hτ hs a8 b1 b2 G P
        exact ⟨G', .inr ⟨s, hs, P'⟩⟩
  have hm1 : n0 + 1 < m := by
    rcases Nat.lt_trichotomy (n0 + 1) m with z | z | z
    · exact z
    · have := hhs.2.2; rw [z, m2] at this; exact absurd this (by decide)
    · omega

  obtain ⟨d, rfl⟩ : ∃ d, m = n0 + 1 + d + 1 := ⟨m - n0 - 2, by omega⟩
  have b1 := no12 (n0 + 1 + d) (by omega) (by omega)
  have a8 := g8 (n0 + 1 + d) (by omega) (by omega)
  obtain ⟨y, mv, e1, ht, hh⟩ := T.g.p_ (n0 + 1 + d)
  rw [m2] at e1
  have hz : h (n0 + 1 + d) < p := by
    obtain ⟨G, P⟩ := key p 0 (by simp) d (by omega)
    rcases Int.lt_trichotomy (h (n0 + 1 + d)) p with k | k | k
    · exact k
    · exfalso
      rw [k, a8] at e1
      rcases P with ⟨P, hnB⟩ | ⟨s, hs, P⟩
      · obtain ⟨cL, cR, i⟩ := P.i
        have im := i.m
        rw [k, hτ.pp, a8] at im
        rcases (kg4 (q (n0 + 1 + d)) 8 ⟨_, i.bL p (by omega)⟩).2.1 with z | z | z | z | z
        · exact rrow0 z im
        · exact hnB ⟨z, k⟩
        · rw [z, tabP.2.2.1] at e1; have := Option.some.inj e1; simp only [Prod.mk.injEq] at this; exact absurd this.2.2 (by decide)
        · exact b1 z
        · rw [z, tabP.2.2.2] at e1; cases e1
      · obtain ⟨cL, cR, i⟩ := P.i
        have im := i.m
        rw [k, hτ.pp, a8] at im
        rcases (ks1 (q (n0 + 1 + d)) 8 ⟨_, i.bL p (by omega)⟩).2 with z | z | ⟨_, _, z | z | z⟩
        · exact rrow0 z im
        · rw [z] at e1; cases e1
        · rw [z, tabP.1] at e1; have := Option.some.inj e1; simp only [Prod.mk.injEq] at this; exact absurd this.2.2 (by decide)
        · rw [z, tabP.2.1] at e1; have := Option.some.inj e1; simp only [Prod.mk.injEq] at this; exact absurd this.2.2 (by decide)
        · exact b1 z
    · exfalso
      have t2 := hτ.w k
      have t7 := hτ.lt (h (n0 + 1 + d))
      rcases P with ⟨P, hnB⟩ | ⟨s, hs, P⟩
      · obtain ⟨cL, cR, i⟩ := P.i
        have im := i.m
        have r := (kg4 (q (n0 + 1 + d)) (t (n0 + 1 + d) (h (n0 + 1 + d))) ⟨_, i.bL _ (Int.le_refl _)⟩).2.2
        have qq : q (n0 + 1 + d) = 0 ∨ q (n0 + 1 + d) = 4 ∨ q (n0 + 1 + d) = 14 ∨ q (n0 + 1 + d) = 15 := by
          rcases (show τ (h (n0 + 1 + d)) = 2 ∨ τ (h (n0 + 1 + d)) = 3 ∨ τ (h (n0 + 1 + d)) = 4 ∨ τ (h (n0 + 1 + d)) = 5 ∨ τ (h (n0 + 1 + d)) = 6 by omega) with z | z | z | z | z
          · rw [z] at im; exact r.1.resolve_left (fun z => rrow0 z im)
          · rw [z] at im; exact (rrow0 r.2.1 im).elim
          · rw [z] at im; exact (rrow0 r.2.2.1 im).elim
          · rw [z] at im; exact (rrow0 r.2.2.2.1 im).elim
          · rw [z] at im; exact (rrow0 r.2.2.2.2 im).elim
        have := tabQ.2 _ (t (n0 + 1 + d) (h (n0 + 1 + d))) qq
        rw [e1] at this
        exact of_decide_eq_true this rfl
      · obtain ⟨cL, cR, i⟩ := P.i
        have im := i.m
        rcases kz1 (q (n0 + 1 + d)) (t (n0 + 1 + d) (h (n0 + 1 + d))) ⟨_, i.bL _ (Int.le_refl _)⟩ ⟨_, t7⟩ t2 with z | z | z
        · exact rrow0 z im
        · have z : ok6 (q (n0 + 1 + d)).val (t (n0 + 1 + d) (h (n0 + 1 + d))).val (τ (h (n0 + 1 + d))) = false := z
          by_cases k3 : τ (h (n0 + 1 + d)) = 3
          · rw [k3] at im z
            rcases kc1 (q (n0 + 1 + d)) (t (n0 + 1 + d) (h (n0 + 1 + d))) ⟨_, i.bL _ (Int.le_refl _)⟩ with w | w | w | w | ⟨w, w2⟩
            · exact rrow0 w im
            · rw [z] at w; cases w
            · rw [w] at e1; cases e1
            · exact b1 w
            · exact dead9 T.g.p_ (by omega) hp1 hτ i k3 (rrow1 w im) w2
          · unfold ok6 at z; rw [show Nat.beq (q (n0 + 1 + d)).val 12 = false from beqF (fun k => b1 (Fin.ext k)), beqF k3] at z; cases z
        · rw [e1] at z; exact of_decide_eq_true z rfl
  obtain ⟨G, _⟩ := key p 0 (by simp) d (by omega)
  obtain ⟨g1, g2⟩ := G.z hz
  have q11 : q (n0 + 1 + d) = 11 := by
    rcases g2 with ⟨z, w⟩ | z
    · exfalso
      rcases w with w | w <;> rw [z, w] at e1
      · rw [tabL.2.2.2.2.2.1] at e1; have := Option.some.inj e1; simp only [Prod.mk.injEq] at this; exact absurd this.2.2 (by decide)
      · rw [tabL.2.2.2.2.2.2] at e1; have := Option.some.inj e1; simp only [Prod.mk.injEq] at this; exact absurd this.2.2 (by decide)
    · exact z
  rw [q11] at e1
  have hx : (t (n0 + 1 + d) (h (n0 + 1 + d)) = 0 ∨ t (n0 + 1 + d) (h (n0 + 1 + d)) = 8) ∧ y = t (n0 + 1 + d) (h (n0 + 1 + d)) ∧ mv = true := by
    rcases eqv_cl (G.e _ hz) (T.hl _ hz) with k | k | k | k | k <;> rw [k] at e1 ⊢
    · rw [tabL.1] at e1; have := Option.some.inj e1; simp only [Prod.mk.injEq] at this; exact ⟨.inl rfl, this.1.symm, this.2.1.symm⟩
    · rw [tabL.2.1] at e1; have := Option.some.inj e1; simp only [Prod.mk.injEq] at this; exact absurd this.2.2 (by decide)
    · rw [tabL.2.2.1] at e1; have := Option.some.inj e1; simp only [Prod.mk.injEq] at this; exact absurd this.2.2 (by decide)
    · rw [tabL.2.2.2.1] at e1; have := Option.some.inj e1; simp only [Prod.mk.injEq] at this; exact ⟨.inr rfl, this.1.symm, this.2.1.symm⟩
    · rw [tabL.2.2.2.2.1] at e1; have := Option.some.inj e1; simp only [Prod.mk.injEq] at this; exact absurd this.2.2 (by decide)
  obtain ⟨hx1, hx2, rfl⟩ := hx
  rw [ite_eq_left rfl] at hh
  have et : t (n0 + 1 + d + 1) = t (n0 + 1 + d) := funext fun x => by
    rw [ht]; by_cases kx : x = h (n0 + 1 + d)
    · rw [ite_eq_left kx, kx, hx2]
    · rw [ite_eq_right kx]
  refine ⟨n0 + 1 + d + 1, by omega, m1, m2, by omega, by rw [et]; exact a8, ?_, fun x x1 x2 => ?_, fun x hx => by rw [et]; exact G.e x hx, fun x _ => by rw [et]; rfl, fun a D hD => ?_⟩
  · rw [et, hh, show h (n0 + 1 + d) + 1 - 1 = h (n0 + 1 + d) by omega]; exact hx1
  · rw [et]; exact g1 x (by omega) x2
  · rw [et]
    obtain ⟨_, P⟩ := key a D hD d (by omega)
    rcases P with ⟨P, _⟩ | ⟨s, hs, P⟩
    · rcases P.c with c | ⟨_, c, _⟩
      · omega
      · rw [q11] at c; exact absurd c (by decide)
    · have rk5 : ∀ s : Fin 12, rkf s ≤ 5 := by decide
      have pl : Phi (t (n0 + 1 + d)) s b ≤ 5 * (b + 1 - s).toNat := total_le rk5 _ _ _
      rcases P.c with c | ⟨_, c | c⟩
      · omega
      · rw [q11] at c; exact absurd c.1 (by decide)
      · omega
end M16x12.F
