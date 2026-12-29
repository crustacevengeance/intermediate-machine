import IntermediateMachine.M16x12.RightSweep
import IntermediateMachine.M16x12.Checks35b
/-! The (state, letter) pairs that occur right of the border during a sweep. -/

namespace M16x12.F
open IntermediateMachine
variable {q : ℕ → Fin 16} {h : ℕ → ℤ} {t : ℕ → ℤ → Fin 12} {p : ℤ}

def ParOk (q : ℕ → Fin 16) (h : ℕ → ℤ) (t : ℕ → ℤ → Fin 12) (p : ℤ) (j : ℕ) : Prop :=
  (p < h j → isAL (q j).val (t j (h j)).val = true ∧ ¬ (q j = 8 ∧ t j (h j) = 6)) ∧ (h j = p → isAP (q j).val = true) ∧ (h j = p + 1 → q j ≠ 8)
def ResP (q : ℕ → Fin 16) (h : ℕ → ℤ) (t : ℕ → ℤ → Fin 12) (p : ℤ) (n1 m : ℕ) : Prop := ∀ j, m ≤ j → j < n1 → ParOk q h t p j

theorem parOf (g : Bd q h t p) {m : ℕ} {τ : ℤ → ℕ} (h1 : ∀ x, x ≤ p → τ x = tau p x) (h2 : ∀ x, p < x → 2 ≤ τ x ∧ τ x < 7) (h3 : p < h m → h m = p + 1 → τ (h m) = 2) (hG : p < h m → ¬ (q m = 6 ∧ t m (h m) = 6))
    {cL cR : ℤ → ℕ} (i : A2.Inv τ (q m) (h m) (t m) cL cR) : ParOk q h t p m := by
  have im := i.m
  have nn : M (q m) (t m (h m)) ≠ none := by
    obtain ⟨_, _, e1, _⟩ := g.p_ m
    rw [e1]; exact fun h => by cases h
  refine ⟨fun hx => ?_, fun hx => ?_, fun hx h8 => ?_⟩
  · have t2 := h2 _ hx
    have t6 : τ (h m) ≠ 6 := fun e => by rw [e] at im; exact fw10 _ _ ⟨_, i.bL _ (Int.le_refl _)⟩ _ im
    rcases par1 (q m) (t m (h m)) ⟨_, i.bL _ (Int.le_refl _)⟩ ⟨τ (h m), by omega⟩ (show 1 ≤ τ (h m) by omega) with z | z | z | z
    · exact (rrow0 z im).elim
    · exact absurd z nn
    · exact absurd z (hG hx)
    · rw [ite_eq_right (show ¬ τ (h m) = 1 by omega)] at z
      refine ⟨z, fun hI => ?_⟩
      rw [hI.1, hI.2] at im
      have t22 : τ (h m) = 2 := by
        by_cases k : τ (h m) = 2
        · exact k
        · exact (rrow0 (parI1' ⟨_, i.bL _ (Int.le_refl _)⟩ ⟨τ (h m), t2.2⟩ (show 3 ≤ τ (h m) by omega)) im).elim
      rw [t22] at im
      have r := parI1 ⟨_, i.bL _ (Int.le_refl _)⟩ ⟨_, i.bR _ (Int.le_refl _)⟩ im
      have e := i.eR (h m + 1) (by omega)
      rw [show h m + 1 - 1 = h m by omega] at e
      have ab := parI2 ⟨τ (h m + 1), (h2 _ (by omega)).2⟩ (t m (h m + 1)) (h2 _ (by omega)).1 ⟨_, i.bR (h m + 1) (by omega)⟩ (by
        rcases r with r | r
        · left; exact e.symm.trans (congrArg Fin.val r)
        · right; exact e.symm.trans (congrArg Fin.val r))

      obtain ⟨y, mv, e1, ht, hh⟩ := g.p_ m
      rw [hI.1, hI.2, parI4.1] at e1
      obtain ⟨rfl, rfl, e3⟩ : (8 : Fin 12) = y ∧ true = mv ∧ 8 = q (m + 1) := by have := Option.some.inj e1; simpa only [Prod.mk.injEq] using this
      rw [ite_eq_left rfl] at hh
      obtain ⟨y, mv, f1, gt, gh⟩ := g.p_ (m + 1)
      have : mv = false ∧ q (m + 1 + 1) = 8 := by
        rw [← e3, hh, ht, ite_eq_right (by omega)] at f1
        rcases ab with k | k <;> rw [k] at f1
        · rw [parI4.2.1] at f1; have := Option.some.inj f1; simp only [Prod.mk.injEq] at this; exact ⟨this.2.1.symm, this.2.2.symm⟩
        · rw [parI4.2.2.1] at f1; have := Option.some.inj f1; simp only [Prod.mk.injEq] at this; exact ⟨this.2.1.symm, this.2.2.symm⟩
      obtain ⟨rfl, e4⟩ := this
      rw [ite_eq_right (by decide), hh] at gh
      obtain ⟨_, _, k1, _⟩ := g.p_ (m + 1 + 1)
      rw [e4, gh, gt, ite_eq_right (by omega), show h m + 1 - 1 = h m by omega, ht, ite_eq_left rfl, parI4.2.2.2] at k1
      cases k1
  · have t1 : τ (h m) = 1 := by rw [h1 _ (by omega), hx, tau1]
    rw [t1] at im
    rcases par1 (q m) (t m (h m)) ⟨_, i.bL _ (Int.le_refl _)⟩ 1 (Nat.le_refl _) with z | z | z | z
    · exact (rrow0 z im).elim
    · exact absurd z nn
    · exfalso
      rcases g.k m with k | k <;> rw [hx, k] at z <;> exact absurd z.2 (by decide)
    · have z : (isAP (q m).val || !(Nat.beq (t m (h m)).val 8 || Nat.beq (t m (h m)).val 10)) = true := z
      rcases g.k m with k | k <;> rw [hx, k] at z
      · have w : (isAP (q m).val || false) = true := z
        rwa [Bool.or_false] at w
      · have w : (isAP (q m).val || false) = true := z
        rwa [Bool.or_false] at w
  · have e := i.eL p (by omega)
    have b := i.bL (p + 1) (by omega)
    rw [h1 p (Int.le_refl _), tau1] at e
    rw [e] at b
    rw [h3 (by omega) hx, h8, hx] at im
    exact rrow0 (par2 _ ⟨_, i.bL (p + 1) (by omega)⟩ ⟨_, i.bL p (by omega)⟩ b e _) im

theorem sweeping_infP {n0 n1 : ℕ} {b : ℤ} (T : SweepInfo q h t p n0 n1 b) {m : ℕ} (hm : n0 < m) (i0 : ∃ cL cR, A2.Inv (tau p) (q m) (h m) (t m) cL cR) : ResP q h t p n1 m := by
  intro j j1 j2
  obtain ⟨cL, cR, i⟩ := AutS.inv_until A2_comp A2_chk (tau_lt7 (p := p)) tau_nx7 (fun n _ => T.g.p_ n) i0 j j1 (fun k k1 k2 _ _ _ => by
    have := ok_base T.g (T.hno k (by omega) (by omega)) (.inl rfl)
    have l := tau_lt p (h k)
    unfold ok2
    rw [this.1, this.2, beqF (show tau p (h k) ≠ 3 by omega), beqF (show tau p (h k) ≠ 5 by omega)]; rfl)
  refine parOf T.g (fun _ _ => rfl) (fun x hx => by rw [tau2 hx]; omega) (fun hx _ => tau2 hx) (fun hx hG => ?_) i
  have im := i.m
  rw [tau2 hx, hG.1, hG.2] at im
  exact rrow0 (par0 ⟨_, i.bL _ (Int.le_refl _)⟩) im

theorem restartP {n0 n1 : ℕ} {b : ℤ} (T : SweepInfo q h t p n0 n1 b) {m : ℕ} (hm : n0 < m) (hm1 : m ≤ n1) {e : ℤ} {cL : ℤ → ℕ} (hz : p < h m) (hze : h m ≤ e)
    (bL : ∀ x, x ≤ h m → cL x < 52) (eL : ∀ x, x < h m → cL (x + 1) = A2.dL (tau p x) (t m x).val (cL x))
    (h4 : ∀ x, h m < x → x < e → t m x = 1 ∨ t m x = 6) (h5 : h m < e → t m e = 0) (h8 : ∀ x, e < x → t m x = t n0 x)
    (hmem : ∀ cR : ℤ → ℕ, (∀ x, e ≤ x → cR x ≤ 1) → (h m < e → 1 ≤ cR (h m) ∧ cR (h m) < 7) → (∀ x, h m < x → x ≤ e → cR (x - 1) = A2.dR 2 (t m x).val (cR x)) → (∀ x, h m ≤ x → cR x < 247) →
      A2.mem (q m).val (t m (h m)).val 2 (cL (h m)) (cR (h m)) = true)
    (hs : ∀ y e', e < y → SweepData q h t p n0 b m y e' → ResP q h t p n1 m) : ResP q h t p n1 m := by
  have key : ∀ τ : ℤ → ℕ, (∀ x, x ≤ e → τ x = tau p x) → (∃ cR : ℤ → ℕ, (∀ x, h m ≤ x → cR x < 247) ∧ (∀ x, h m < x → cR (x - 1) = A2.dR (τ x) (t m x).val (cR x)) ∧ (∀ x, e ≤ x → cR x ≤ 1) ∧
      (h m < e → 1 ≤ cR (h m) ∧ cR (h m) < 7)) → ∃ cL cR, A2.Inv τ (q m) (h m) (t m) cL cR := by
    rintro τ h1 ⟨cR, c1, c2, c3, c4⟩
    refine ⟨cL, cR, bL, c1, fun x hx => ?_, c2, ?_⟩
    · rw [h1 x (by omega)]; exact eL x hx
    · rw [h1 _ hze, tau2 hz]
      exact hmem cR c3 c4 (fun x x1 x2 => by have := c2 x x1; rwa [h1 x x2, tau2 (by omega)] at this) c1
  rcases bloc (t' := t m) (e := e) (b := b) (fun x hx => by rw [h8 x hx]; exact T.pur x (by omega)) (fun x hx1 hx => by rw [h8 x hx1]; exact T.sup x hx) with h0 | ⟨y, e', y1, y2, y3, y4⟩
  · exact sweeping_infP T hm (key (tau p) (fun _ _ => rfl) (cons (a := e) (c0 := 1) (Nat.le_refl _) hze (Int.le_refl _) (fun x hx => by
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

theorem nrunP (hp : ∀ n, StepAt q h t n) {e y : ℤ} (hy : p + 1 < y) : ∀ (d m : ℕ), (q m = 3 ∨ q m = 5 ∨ q m = 7) → h m = e - d → (∀ x, h m ≤ x → x < e → t m x = 1 ∨ t m x = 6) → t m e = 0 → y ≤ h m →
    ∃ m', m < m' ∧ q m' = 13 ∧ h m' = e - 1 ∧ t m' = t m ∧ ∀ j, m ≤ j → j < m' → q j ≠ 14 ∧ ParOk q h t p j := by
  have n14 : ∀ q : Fin 16, (q = 3 ∨ q = 5 ∨ q = 7) → q ≠ 14 := by decide
  have n8 : ∀ q : Fin 16, (q = 3 ∨ q = 5 ∨ q = 7) → q ≠ 8 := by decide
  intro d
  induction d with
  | zero =>
    intro m h1 h2 h3 h4 h5
    obtain ⟨y', mv, e1, ht, hh⟩ := hp m
    have h2 : h m = e := by omega
    rw [h2, h4, (fw16 _ h1).2.2] at e1
    obtain ⟨rfl, rfl, e3⟩ : (0 : Fin 12) = y' ∧ false = mv ∧ 13 = q (m + 1) := by
      have := Option.some.inj e1; simpa only [Prod.mk.injEq] using this
    rw [ite_eq_right (by decide)] at hh
    refine ⟨m + 1, by omega, e3.symm, by omega, funext fun x => ?_, fun j j1 j2 => ?_⟩
    · rw [ht]; by_cases k : x = h m
      · rw [ite_eq_left k, k, h2, h4]
      · rw [ite_eq_right k]
    · obtain rfl : j = m := by omega
      exact ⟨n14 _ h1, fun _ => ⟨by rw [h2, h4]; exact (par3 _ h1).1, fun z => by rw [h2, h4] at z; exact absurd z.2 (by decide)⟩, fun hx => by omega, fun hx => by omega⟩
  | succ d ih =>
    intro m h1 h2 h3 h4 h5
    obtain ⟨y', mv, e1, ht, hh⟩ := hp m
    have hl := h3 (h m) (Int.le_refl _) (by omega)
    have : t m (h m) = y' ∧ true = mv ∧ q m = q (m + 1) := by
      rcases hl with k | k <;> rw [k] at e1 ⊢
      · rw [(fw16 _ h1).1] at e1; have := Option.some.inj e1; simpa only [Prod.mk.injEq] using this
      · rw [(fw16 _ h1).2.1] at e1; have := Option.some.inj e1; simpa only [Prod.mk.injEq] using this
    obtain ⟨e2, rfl, e3⟩ := this
    have et : t (m + 1) = t m := funext fun x => by
      rw [ht]; by_cases k : x = h m
      · rw [ite_eq_left k, k, e2]
      · rw [ite_eq_right k]
    rw [ite_eq_left rfl] at hh
    obtain ⟨m', k1, k2, k3, k4, k5⟩ := ih (m + 1) (by rw [← e3]; exact h1) (by omega) (fun x x1 x2 => by rw [et]; exact h3 x (by omega) x2) (by rw [et]; exact h4) (by omega)
    refine ⟨m', by omega, k2, k3, by rw [k4, et], fun j j1 j2 => ?_⟩
    by_cases k : j = m
    · rw [k]
      refine ⟨n14 _ h1, fun _ => ⟨?_, fun z => n8 _ h1 z.1⟩, fun hx => by omega, fun hx => by omega⟩
      rcases hl with z | z <;> rw [z]
      · exact (par3 _ h1).2.1
      · exact (par3 _ h1).2.2
    · exact k5 j (by omega) j2
theorem nbackP (hp : ∀ n, StepAt q h t n) {y : ℤ} (hy : p + 1 < y) : ∀ (d m : ℕ), q m = 13 → h m = y - 1 + d → (∀ x, y ≤ x → x ≤ h m → t m x = 1 ∨ t m x = 6) →
    ∃ m', m ≤ m' ∧ q m' = 13 ∧ h m' = y - 1 ∧ t m' = t m ∧ ∀ j, m ≤ j → j < m' → q j ≠ 14 ∧ ParOk q h t p j := by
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
    · rw [k]
      refine ⟨by rw [h1]; decide, fun _ => ⟨?_, fun z => by rw [h1] at z; exact absurd z.1 (by decide)⟩, fun hx => by omega, fun hx => by omega⟩
      rcases hl with z | z <;> rw [z, h1]
      · exact par4.1
      · exact par4.2
    · exact k5 j (by omega) j2

theorem followingP {n0 n1 : ℕ} {b : ℤ} (T : SweepInfo q h t p n0 n1 b) : ∀ (k m : ℕ), n1 - m = k → n0 < m → m ≤ n1 → ∀ (j : ℕ) (y e : ℤ), (b + 1 - e).toNat = j → SweepData q h t p n0 b m y e → ResP q h t p n1 m := by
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
  have next : ∀ y' e', e < y' → SweepData q h t p n0 b m y' e' → ResP q h t p n1 m := fun y' e' k1 E' => by
    have := E'.a2.1
    have := E'.a3
    exact ihj (b + 1 - e').toNat (by omega) y' e' rfl E'
  by_cases hend : m = n1
  · intro j j1 j2; omega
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
        refine restartP T hm hm1 (e := e) (cL := cL) (by omega) hhe i.bL (fun x hx => eLt x hx (by omega)) (fun x x1 x2 => blk0 k1 x (by omega) x2) eb E.a8 (fun c c1 c2 _ _ => ?_) next
        rw [hy, ev]
        have := c2 (by omega)
        rw [hy] at this
        exact k2 ⟨_, this.2⟩ this.1
      ·
        have bl : ∀ x, y ≤ x → x < e → t m x = 1 ∨ t m x = 6 := fun x x1 x2 => by
          by_cases k4 : x = y
          · rw [k4]; exact .inl ev
          · exact blk0 k1 x (by omega) x2
        obtain ⟨m1, r1, r2, r3, r4, r5⟩ := nrunP T.g.p_ a1 (e - y).toNat m k2 (by omega) (fun x x1 x2 => bl x (by omega) x2) (eb (by omega)) (by omega)
        obtain ⟨m2, s1, s2, s3, s4, s5⟩ := nbackP T.g.p_ (y := y) a1 (e - y).toNat m1 r2 (by omega) (fun x x1 x2 => by rw [r4]; exact bl x x1 (by omega))
        have et : t m2 = t m := by rw [s4, r4]
        have hall : ∀ j, m ≤ j → j < m2 → q j ≠ 14 ∧ ParOk q h t p j := fun j j1 j2 => by
          by_cases k4 : j < m1
          · exact r5 j j1 k4
          · exact s5 j (by omega) j2
        have hm2 : m2 < n1 := by
          rcases Nat.lt_trichotomy m2 n1 with k4 | k4 | k4
          · exact k4
          · have := T.h1.1; rw [← k4, s2] at this; exact absurd this (by decide)
          · exact absurd T.h1.1 (hall n1 hm1 k4).1
        have R : ResP q h t p n1 m2 := by
          refine restartP T (by omega) (by omega) (e := e) (cL := cL) (by omega) (by omega) (fun x hx => bLy x (by omega)) (fun x hx => by rw [et]; exact eLy x (by omega)) (fun x x1 x2 => by rw [et]; exact bl x (by omega) x2)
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
        intro j j1 j2
        by_cases k4 : j < m2
        · exact (hall j j1 k4).2
        · exact R j (by omega) j2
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
        refine restartP T hm hm1 (e := e) (cL := cL) (by omega) hhe i.bL (fun x hx => ?_) (fun x x1 x2 => by omega) (fun h => by omega) E.a8 (fun c c1 c2 _ _ => ?_) next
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
      have R : ResP q h t p n1 (m + 1) := by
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
      intro j j1 j2
      by_cases k4 : j = m
      · rw [k4]
        have g2 : ∀ x, p < x → 2 ≤ tY p y e x := fun x hx => by
          rcases tY_or (e := e) (x := x) (show p < y by omega) with z | z
          · rw [z, tau2 hx]
          · exact z.2
        refine parOf T.g (fun x hx => tYtau (by omega) (by omega)) (fun x hx => ⟨g2 x hx, tY_lt p y e x⟩) (fun hx hx1 => tY2 hx (by omega)) (fun hx hG => ?_) i
        have im := i.m
        rcases tY_or (e := e) (x := h m) (show p < y by omega) with z | z
        · rw [z, tau2 hx, hG.1, hG.2] at im; exact rrow0 (par0 ⟨_, i.bL _ (Int.le_refl _)⟩) im
        · by_cases ky : h m = y
          · exact ev1 ⟨ky, .inl hG.1⟩
          · rw [hG.1, hG.2] at im
            have t7 := tY_lt p y e (h m)
            have t3 : tY p y e (h m) ≠ 3 := fun z => by
              unfold tY at z; revert z
              repeat' split
              all_goals omega
            exact rrow0 (par0' ⟨_, i.bL _ (Int.le_refl _)⟩ ⟨_, t7⟩ (by have := z.2; show 2 ≤ tY p y e (h m) ∧ tY p y e (h m) ≠ 3; exact ⟨this, t3⟩)) im
      · exact R j (by omega) j2

theorem pairsList {n0 n1 : ℕ} {b : ℤ} (T : SweepInfo q h t p n0 n1 b) : ResP q h t p n1 (n0 + 1) := by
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
      refine restartP T (by omega) (by have := T.hn; omega) (e := e) (cL := fun x => if x ≤ p then 0 else 1) (by omega) (by omega) (fun x _ => ?_) (fun x hx => ?_) (fun x x1 x2 => ?_) (fun _ => by rw [tz0 e (by omega)]; exact te)
        (fun x hx => tz0 x (by omega)) (fun c c1 c2 c3 c4 => ?_) (fun y' e' _ E' => followingP T _ (n0 + 1) rfl (by omega) (by have := T.hn; omega) _ y' e' rfl E')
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
