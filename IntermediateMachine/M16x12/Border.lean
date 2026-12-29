import IntermediateMachine.M16x12.Zones
import IntermediateMachine.M16x12.Local2
import IntermediateMachine.M16x12.Checks2
import IntermediateMachine.M16x12.Checks3
/-! Two facts on runs with overflows: the right of the initial zone, and the border left of which state O never acts. -/

namespace M16x12.F
open IntermediateMachine
variable {q : ℕ → Fin 16} {h : ℕ → ℤ} {t : ℕ → ℤ → Fin 12}

theorem z1 : ∀ s : Fin 12, ∀ c : Fin 2, dz.dL 0 s.val c.val < 2 ∧ dz.dL 0 0 0 = 0 := by decide +kernel
theorem z2 : ∀ s : Fin 12, dz.dR 2 0 0 = 0 ∧ 12 ≤ dz.dR 1 s.val 0 ∧ dz.dR 1 s.val 0 < 18 := by decide +kernel
theorem z3 : ∀ s : Fin 12, ∀ c : Fin 18, 12 ≤ c.val → 12 ≤ dz.dR 0 s.val c.val ∧ dz.dR 0 s.val c.val < 18 := by decide +kernel
theorem z4 : ∀ (q : Fin 16) (s : Fin 12) (l : Fin 2) (r : Fin 18), 12 ≤ r.val → dz.mem q.val s.val 0 l.val r.val = true := by decide +kernel
theorem z5 : ∀ (t : Fin 3) (s : Fin 12) (r : Fin 18), dz.dR t.val s.val r.val = 0 → s = 0 ∧ r.val = 0 := by decide +kernel
def lz (s : Fin 12) : Prop := s ≠ 1 ∧ s ≠ 2 ∧ s ≠ 10 ∧ s ≠ 11
instance (s) : Decidable (lz s) := by unfold lz; infer_instance
theorem z6 : ∀ (q : Fin 16) (s : Fin 12) (l : Fin 30) (r : Fin 18), dz.mem q.val s.val 2 l.val r.val = true → lz s ∧ ¬ (q = 14 ∧ s = 5) := by decide +kernel
theorem z7 : ∀ s : Fin 12, (∀ r : Fin 18, dz.dR 2 s.val r.val < 18 → lz s) ∧ ∀ l : Fin 30, dz.dL 2 s.val l.val < 30 → lz s := by decide +kernel

theorem right_zone (hp : ∀ n, StepAt q h t n) (hm : ∀ n, ¬ (q n = 8 ∧ ∀ x, h n ≤ x → t n x = 0)) {b : ℤ} (hb : h 0 < b) (fb : ∀ x, b < x → t 0 x = 0)
    (fin : ∃ a, a < h 0 ∧ ∀ x, x < a → t 0 x = 0) (n : ℕ) :
    (∀ x, b < x → lz (t n x)) ∧ (b < h n → ¬ (q n = 14 ∧ t n (h n) = 5)) := by
  obtain ⟨a, ha, fa⟩ := fin
  obtain ⟨cL, pL, eL⟩ := exL (fun x c => if x < b then dz.dL 0 (t 0 x).val c else 0) (fun _ c => c < 2) a 0 (fun _ _ => by omega)
    (fun x hx => by rw [ite_eq_left (by omega), fa x hx]; exact (z1 0 0).2)
    (fun x c _ hc => by
      split
      · exact (z1 _ ⟨c, hc⟩).1
      · omega)
  obtain ⟨cR, pR, eR⟩ := exL (fun x c => dz.dR (tau b (-x)) (t 0 (-x)).val c) (fun x c => c < 18 ∧ (-b < x → 12 ≤ c) ∧ (x ≤ -b → c = 0)) (-b) 0
    (fun x hx => ⟨by omega, fun h => by omega, fun _ => rfl⟩) (fun x hx => by rw [tau2 (by omega), fb _ (by omega)]; exact (z2 0).1)
    (fun x c hx hc => by
      by_cases h2 : x = -b
      · subst h2
        rw [Int.neg_neg, tau1, hc.2.2 (by omega)]
        exact ⟨(z2 _).2.2, fun _ => (z2 _).2.1, fun h => by omega⟩
      · rw [tau0 (by omega)]
        have := z3 (t 0 (-x)) ⟨c, hc.1⟩ (hc.2.1 (by omega))
        exact ⟨this.2, fun _ => this.1, fun h => by omega⟩)
  have i0 : ∃ cL cR, dz.Inv (tau b) (q 0) (h 0) (t 0) cL cR := by
    refine ⟨cL, fun x => cR (-x), fun x _ => Nat.lt_trans (pL x) (by decide), fun x _ => (pR (-x)).1, fun x hx => ?_, fun x hx => ?_, ?_⟩
    · rw [eL x, ite_eq_left (by omega), tau0 (by omega)]
    · have := eR (-x)
      simp only [Int.neg_neg] at this
      show cR (-(x - 1)) = _
      rw [show -(x - 1) = -x + 1 by omega]; exact this
    · rw [tau0 hb]
      exact z4 _ _ ⟨_, pL _⟩ ⟨_, (pR _).1⟩ ((pR (-h 0)).2.1 (by omega))
  obtain ⟨cL, cR, i⟩ := Aut.inv_until dz_chk (tau_lt b) (tau_nx b) (n0 := 0) (fun n _ => hp n) i0 n (Nat.zero_le _) (fun m _ _ cL cR i => by
    unfold okz
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.2
    intro hz
    simp only [Bool.and_eq_true] at hz
    have h1 : q m = 8 := Fin.ext (Nat.eq_of_beq_eq_true hz.1.1)
    have h2 : t m (h m) = 0 := Fin.ext (Nat.eq_of_beq_eq_true hz.1.2)
    have h3 := Nat.eq_of_beq_eq_true hz.2
    have key : ∀ k : ℕ, cR (h m + k) = 0 ∧ t m (h m + k) = 0 := by
      intro k
      induction k with
      | zero => rw [show h m + ((0 : ℕ) : ℤ) = h m by omega]; exact ⟨h3, h2⟩
      | succ k ih =>
        have e := i.eR (h m + (k + 1 : ℕ)) (by omega)
        rw [show h m + ((k + 1 : ℕ) : ℤ) - 1 = h m + k by omega, ih.1] at e
        have := z5 ⟨_, tau_lt b _⟩ _ ⟨_, i.bR (h m + (k + 1 : ℕ)) (by omega)⟩ e.symm
        exact ⟨this.2, this.1⟩
    refine hm m ⟨h1, fun x hx => ?_⟩
    have := (key (x - h m).toNat).2
    rwa [show h m + ((x - h m).toNat : ℤ) = x by omega] at this)
  have hh : b < h n → lz (t n (h n)) ∧ ¬ (q n = 14 ∧ t n (h n) = 5) := by
    intro hx
    have im := i.m
    rw [tau2 hx] at im
    exact z6 _ _ ⟨_, i.bL _ (Int.le_refl _)⟩ ⟨_, i.bR _ (Int.le_refl _)⟩ im
  refine ⟨fun x hx => ?_, fun hx => (hh hx).2⟩
  rcases Int.lt_trichotomy x (h n) with h1 | h1 | h1
  · have e := i.eL x h1
    have b1 := i.bL (x + 1) (by omega)
    rw [e, tau2 hx] at b1
    exact (z7 _).2 ⟨_, i.bL x (by omega)⟩ b1
  · rw [h1] at hx ⊢; exact (hh hx).1
  · have e := i.eR x h1
    have b1 := i.bR (x - 1) (by omega)
    rw [e, tau2 hx] at b1
    exact (z7 _).1 ⟨_, i.bR x (by omega)⟩ b1

def act (q : Fin 16) (s : Fin 12) : Prop := rel q.val s.val = true ∨ (q = 14 ∧ s = 10)
theorem act14 {q s} (h : act q s) : q = 14 := h.elim (fun h => ((rel_iff _ _).1 h).1) (·.1)

structure RegB (q : ℕ → Fin 16) (h : ℕ → ℤ) (t : ℕ → ℤ → Fin 12) (r : ℤ) : Prop where
  p : ∀ n, StepAt q h t n
  ov : ∀ n, q n = 14 → t n (h n) = 10 → r ≤ h n
  a : ∀ n, q n = 0 → r < h n
  i : ∀ n, ∃ m, n ≤ m ∧ act (q m) (t m (h m))
  f : ∃ a, a < h 0 ∧ ∀ x, x < a → t 0 x = 0
variable {r : ℤ}

theorem oPhaseB (g : RegB q h t r) (n : ℕ) (hq : q n = 14) :
    ∃ m, n ≤ m ∧ act (q m) (t m (h m)) ∧ h m ≤ h n := by
  have tab : ∀ s : Fin 12, ¬ (rel 14 s.val = true ∨ ((14 : Fin 16) = 14 ∧ s = 10)) → ∀ y m p, M 14 s = some (y, m, p) → m = false ∧ p = 14 := by decide +kernel
  obtain ⟨m, h1, h2⟩ := g.i n
  obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
  clear h1
  induction d generalizing n with
  | zero => exact ⟨n, Nat.le_refl _, h2, Int.le_refl _⟩
  | succ d ih =>
    by_cases hr : act (q n) (t n (h n))
    · exact ⟨n, Nat.le_refl _, hr, Int.le_refl _⟩
    · obtain ⟨y, m, e, ht, hh⟩ := g.p n
      rw [hq] at e hr
      obtain ⟨rfl, hp⟩ := tab _ hr _ _ _ e
      rw [ite_eq_right (by decide)] at hh
      obtain ⟨m, a1, a2, a3⟩ := ih (n + 1) hp (by rw [show n + 1 + d = n + (d + 1) by omega]; exact h2)
      exact ⟨m, by omega, a2, by omega⟩

theorem noLB (g : RegB q h t r) (n : ℕ) (hq : q n = 14) (hb : ∀ x, x ≤ h n → t n x = 0) : False := by
  obtain ⟨m, h1, h2⟩ := g.i n
  obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
  clear h1
  induction d generalizing n with
  | zero =>
    rw [Nat.add_zero, hq, hb _ (Int.le_refl _)] at h2; revert h2; unfold act; decide
  | succ d ih =>
    obtain ⟨y, m, e, ht, hh⟩ := g.p n
    rw [hq, hb _ (Int.le_refl _)] at e
    obtain ⟨rfl, rfl, e3⟩ : (0 : Fin 12) = y ∧ false = m ∧ 14 = q (n + 1) := by
      have := Option.some.inj e; simpa only [Prod.mk.injEq] using this
    rw [ite_eq_right (by decide)] at hh
    refine ih (n + 1) e3.symm (fun x hx => ?_) (by rw [show n + 1 + d = n + (d + 1) by omega]; exact h2)
    rw [ht, ite_eq_right (by omega)]; exact hb _ (by omega)
theorem h0 : hbL = haL := by decide +kernel
theorem h1 : ∀ s : Fin 12, ha.dL 0 0 0 = 0 ∧ (∀ c : Fin 5, ha.dL 1 s.val c.val = 4) ∧ ∀ r : Fin 12, ha.dR 1 s.val r.val = s.val := by decide +kernel
theorem h2 : ∀ (q : Fin 16) (s r : Fin 12), ha.mem q.val s.val 1 4 r.val = true := by decide +kernel
theorem h3 : ∀ (t : Fin 2) (s : Fin 12) (c : Fin 5), ha.dL t.val s.val c.val = 0 → s = 0 ∧ c.val = 0 := by decide +kernel
theorem h4 : ∀ (t : Fin 2) (s : Fin 12) (r : Fin 25), (ha.dR t.val s.val r.val < 25 → hb.dR t.val s.val r.val = ha.dR t.val s.val r.val) ∧
    hb.dR 0 2 r.val = 24 := by decide +kernel
theorem h5 : ∀ s : Fin 12, s = 1 ∨ s = 5 ∨ s = 11 → ∀ (l : Fin 5) (r : Fin 25), ha.mem 14 s.val 0 l.val r.val = true → l.val = 1 ∨ l.val = 2 := by decide +kernel
theorem h6 : ∀ (s : Fin 12) (l : Fin 5), (ha.dL 0 s.val l.val = 1 ∨ ha.dL 0 s.val l.val = 2) → hb.mem 4 s.val 0 l.val 24 = true := by decide +kernel
theorem h7 : ∀ (l : Fin 5) (r : Fin 25), (ha.mem 12 8 0 l.val r.val = true → l.val < 3) ∧ (hb.mem 12 8 0 l.val r.val = true → l.val < 3) := by decide +kernel
theorem h8 : ∀ (s : Fin 12) (t : Fin 2) (l : Fin 5) (r : Fin 25), hb.mem 14 s.val t.val l.val r.val = false := by decide +kernel

theorem w1 : ∀ (s p : Fin 12) (c : Fin 5), ha.dL 0 s.val c.val < 5 → phi (ha.dL 0 s.val c.val) s = mv.dL 0 s.val (phi c.val p) := by decide +kernel
theorem w2 : ∀ (s p : Fin 12) (c : Fin 5), ha.dL 0 s.val c.val < 3 → mv.mem 9 s.val 0 (phi c.val p) 1 = true := by decide +kernel
theorem w3 : ∀ s : Fin 12, mv.dR 1 10 0 = 1 ∧ mv.dR 2 s.val 0 = 0 := by decide +kernel
theorem w4 : ∀ (s : Fin 12) (l : Fin 4) (r : Fin 7), mv.mem 14 s.val 0 l.val r.val = false := by decide +kernel

theorem wallB (g : RegB q h t r) (n : ℕ) (hr : h n < r) (h1 : q n = 12) (h2 : t n (h n) = 8) (cL : ℤ → ℕ) (bL : ∀ x, x ≤ h n → cL x < 5)
    (eL : ∀ x, x < h n → cL (x + 1) = ha.dL 0 (t n x).val (cL x)) (h3 : cL (h n) < 3) :
    ∀ m, n + 1 ≤ m → rel (q m).val (t m (h m)).val = true → h n ≤ h m := by
  obtain ⟨y, m, e, ht, hh⟩ := g.p n
  rw [h1, h2] at e
  obtain ⟨rfl, rfl, e3⟩ : (10 : Fin 12) = y ∧ false = m ∧ 9 = q (n + 1) := by
    have := Option.some.inj e; simpa only [Prod.mk.injEq] using this
  rw [ite_eq_right (by decide)] at hh
  have tk : ∀ x, x ≠ h n → t (n + 1) x = t n x := fun x hx => by rw [ht, ite_eq_right hx]
  have i0 : ∃ cL cR, mv.Inv (tau (h n)) (q (n + 1)) (h (n + 1)) (t (n + 1)) cL cR := by
    refine ⟨fun x => phi (cL x) (t n (x - 1)), fun x => if h n ≤ x then 0 else 1, fun x _ => phi_lt _ _, fun x _ => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
    · show (if h n ≤ x then 0 else 1) < 7
      split <;> omega
    · rw [hh] at hx
      show phi (cL (x + 1)) (t n (x + 1 - 1)) = _
      have e := eL x (by omega)
      have b := bL (x + 1) (by omega)
      rw [e] at b
      rw [tau0 (by omega), tk x (by omega), show x + 1 - 1 = x by omega, e]
      exact w1 _ _ ⟨_, bL x (by omega)⟩ b
    · rw [hh] at hx
      by_cases hx2 : x = h n
      · subst hx2
        rw [ht, ite_eq_left rfl, tau1]
        show (if h n ≤ h n - 1 then 0 else 1) = mv.dR 1 10 (if h n ≤ h n then 0 else 1)
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]; exact ((M16x12.F.w3 0).1).symm
      · rw [tau2 (by omega)]
        show (if h n ≤ x - 1 then 0 else 1) = mv.dR 2 _ (if h n ≤ x then 0 else 1)
        rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact ((M16x12.F.w3 _).2).symm
    · rw [hh, ← e3, tau0 (by omega), tk _ (by omega)]
      show mv.mem 9 _ 0 _ (if h n ≤ h n - 1 then 0 else 1) = true
      rw [ite_eq_right (by omega)]
      have e := eL (h n - 1) (by omega)
      rw [show h n - 1 + 1 = h n by omega] at e
      exact w2 _ _ ⟨_, bL _ (by omega)⟩ (by rw [← e]; exact h3)
  intro m hm hr'
  obtain ⟨cL, cR, i⟩ := Aut.inv_until mv_chk (tau_lt (h n)) (tau_nx (h n)) (n0 := n + 1) (fun n _ => g.p n) i0 m hm
    (fun m _ _ cL cR i => by
      unfold okw
      rw [Bool.not_eq_true']
      apply Bool.eq_false_iff.2
      intro hz
      simp only [Bool.and_eq_true] at hz
      have k1 := Nat.eq_of_beq_eq_true hz.1
      have k2 := g.ov m (Fin.ext (Nat.eq_of_beq_eq_true hz.2.1)) (Fin.ext (Nat.eq_of_beq_eq_true hz.2.2))
      rw [tau2 (by omega)] at k1
      omega)
  by_cases hx : h n ≤ h m
  · exact hx
  · exfalso
    have im := i.m
    rw [tau0 (by omega), ((rel_iff _ _).1 hr').1] at im
    exact Bool.noConfusion (im.symm.trans (w4 _ ⟨_, i.bL _ (Int.le_refl _)⟩ ⟨_, i.bR _ (Int.le_refl _)⟩))

theorem okh_of {q : Fin 16} {s : Fin 12} {t l r : ℕ} (h1 : ¬ (t = 0 ∧ (rel q.val s.val = true ∨ (q = 12 ∧ s = 8)))) (h2 : ¬ (t = 0 ∧ ((q = 14 ∧ s = 10) ∨ q = 0)))
    (h3 : ¬ (q = 14 ∧ s = 0 ∧ l = 0)) : okh q.val s.val t l r = true := by
  have h4 : (!(Nat.beq t 0 && (Nat.beq q.val 14 && Nat.beq s.val 10 || Nat.beq q.val 0))) = true := by
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.2
    intro hb
    rw [Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true] at hb
    exact h2 ⟨Nat.eq_of_beq_eq_true hb.1, hb.2.imp (fun h => ⟨Fin.ext (Nat.eq_of_beq_eq_true h.1), Fin.ext (Nat.eq_of_beq_eq_true h.2)⟩)
      fun h => Fin.ext (Nat.eq_of_beq_eq_true h)⟩
  unfold okh
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true']
  refine ⟨⟨?_, ?_⟩, h4⟩
  · apply Bool.eq_false_iff.2
    intro hb
    rw [Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true (Nat.beq q.val 12)] at hb
    exact h1 ⟨Nat.eq_of_beq_eq_true hb.1, hb.2.imp id fun h => ⟨Fin.ext (Nat.eq_of_beq_eq_true h.1), Fin.ext (Nat.eq_of_beq_eq_true h.2)⟩⟩
  · apply Bool.eq_false_iff.2
    intro hb
    simp only [Bool.and_eq_true] at hb
    exact h3 ⟨Fin.ext (Nat.eq_of_beq_eq_true hb.1.1), Fin.ext (Nat.eq_of_beq_eq_true hb.1.2), Nat.eq_of_beq_eq_true hb.2⟩

theorem okh_run (g : RegB q h t r) {a : ℤ} (har : a ≤ r) {A : Aut} (hA : A.nL = 5) (hd : ∀ t s l, A.dL t s l = ha.dL t s l) {m : ℕ} (hm : ¬ evt a q h t m) {cL cR}
    (i : A.Inv (sig a) (q m) (h m) (t m) cL cR) : okh (q m).val (t m (h m)).val (sig a (h m)) (cL (h m)) (cR (h m)) = true := by
  have hsg : sig a (h m) = 0 → h m < a := by
    intro h1
    by_cases hx : h m < a
    · exact hx
    · unfold sig at h1; rw [ite_eq_right hx] at h1; omega
  refine okh_of ?_ ?_ ?_
  · rintro ⟨h1, h2⟩
    exact hm ⟨hsg h1, h2⟩
  · rintro ⟨h1, h2⟩
    have k := hsg h1
    rcases h2 with ⟨h2, h3⟩ | h2
    · have := g.ov m h2 h3; omega
    · have := g.a m h2; omega
  · rintro ⟨h1, h2, h3⟩
    have key : ∀ k : ℕ, cL (h m - k) = 0 ∧ t m (h m - k) = 0 := by
      intro k
      induction k with
      | zero => rw [show h m - ((0 : ℕ) : ℤ) = h m by omega]; exact ⟨h3, h2⟩
      | succ k ih =>
        have e := i.eL (h m - (k + 1 : ℕ)) (by omega)
        rw [show h m - ((k + 1 : ℕ) : ℤ) + 1 = h m - k by omega, ih.1, hd] at e
        have := M16x12.F.h3 ⟨_, sig_lt a _⟩ _ ⟨_, hA ▸ i.bL (h m - (k + 1 : ℕ)) (by omega)⟩ e.symm
        exact ⟨this.2, this.1⟩
    refine noLB g m h1 fun x hx => ?_
    have := (key (h m - x).toNat).2
    rwa [show h m - ((h m - x).toNat : ℤ) = x by omega] at this

theorem hb_dL (t s l) : hb.dL t s l = ha.dL t s l := by
  show (hbL >>> _) &&& 31 = (haL >>> _) &&& 31
  rw [M16x12.F.h0]; rfl

theorem leftB (g : RegB q h t r) : ∃ a T, ∀ n, T ≤ n → rel (q n).val (t n (h n)).val = true → a ≤ h n := by
  obtain ⟨a0, ha0, fa0⟩ := g.f
  obtain ⟨a, har, ha1, fa⟩ : ∃ a, a ≤ r ∧ a < h 0 ∧ ∀ x, x < a → t 0 x = 0 :=
    ⟨min a0 r, by omega, by omega, fun x hx => fa0 x (by omega)⟩
  have i0 : ∃ cL cR, ha.Inv (sig a) (q 0) (h 0) (t 0) cL cR := by
    refine ⟨fun x => if x ≤ a then 0 else 4, fun x => (t 0 (x + 1)).val, fun x _ => ?_, fun x _ => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
    · show (if x ≤ a then 0 else 4) < 5
      split <;> omega
    · exact Nat.lt_trans (Fin.isLt _) (by decide)
    · show (if x + 1 ≤ a then 0 else 4) = ha.dL _ _ (if x ≤ a then 0 else 4)
      by_cases hx : x < a
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), sig0 hx, fa x hx]; exact ((M16x12.F.h1 0).1).symm
      · unfold sig
        rw [ite_eq_right (by omega), ite_eq_right (c := x < a) hx]
        split
        · exact ((M16x12.F.h1 (t 0 x)).2.1 0).symm
        · exact ((M16x12.F.h1 (t 0 x)).2.1 4).symm
    · show (t 0 (x - 1 + 1)).val = _
      rw [show x - 1 + 1 = x by omega]
      unfold sig
      rw [ite_eq_right (by omega)]
      exact ((M16x12.F.h1 (t 0 x)).2.2 _).symm
    · show ha.mem _ _ _ (if h 0 ≤ a then 0 else 4) _ = true
      unfold sig
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact M16x12.F.h2 _ _ _

  have fin : ∀ (A : Aut), A.nL = 5 → (∀ t s l, A.dL t s l = ha.dL t s l) → ∀ n cL cR, A.Inv (sig a) (q n) (h n) (t n) cL cR → h n < a →
      q n = 12 → t n (h n) = 8 → cL (h n) < 3 → ∃ a T, ∀ n, T ≤ n → rel (q n).val (t n (h n)).val = true → a ≤ h n := by
    intro A hA hd n cL cR i h1 h2 h3 h4
    refine ⟨h n, n + 1, wallB g n (by omega) h2 h3 cL (fun x hx => hA ▸ i.bL x hx) (fun x hx => ?_) h4⟩
    have := i.eL x hx
    rwa [hd, sig0 (by omega)] at this
  by_cases hev : ∃ n, 0 ≤ n ∧ evt a q h t n
  · obtain ⟨n, _, hn, hmin⟩ := least 0 hev
    obtain ⟨cL, cR, i⟩ := Aut.inv_until ha_chk (sig_lt a) (sig_nx a) (n0 := 0) (fun n _ => g.p n) i0 n (Nat.zero_le _)
      (fun m h1 h2 cL cR i => okh_run g har rfl (fun _ _ _ => rfl) (hmin m h1 h2) i)
    have im := i.m
    rw [sig0 hn.1] at im
    rcases hn.2 with hr | ⟨h1, h2⟩
    · obtain ⟨h1, h2⟩ := (rel_iff _ _).1 hr
      rw [h1] at im
      have hl := M16x12.F.h5 _ h2 ⟨_, i.bL _ (Int.le_refl _)⟩ ⟨_, i.bR _ (Int.le_refl _)⟩ im
      have tab : ∀ s : Fin 12, s = 1 ∨ s = 5 ∨ s = 11 → M 14 s = some (2, false, 4) := by decide +kernel
      obtain ⟨y, m, e, ht, hh⟩ := g.p n
      rw [h1, tab _ h2] at e
      obtain ⟨rfl, rfl, e3⟩ : (2 : Fin 12) = y ∧ false = m ∧ 4 = q (n + 1) := by
        have := Option.some.inj e; simpa only [Prod.mk.injEq] using this
      rw [ite_eq_right (by decide)] at hh
      have tk : ∀ x, x ≠ h n → t (n + 1) x = t n x := fun x hx => by rw [ht, ite_eq_right hx]
      have hn1 := hn.1
      have i1 : ∃ cL cR, hb.Inv (sig a) (q (n + 1)) (h (n + 1)) (t (n + 1)) cL cR := by
        refine ⟨cL, fun x => if x < h n then 24 else cR x, fun x hx => i.bL x (by omega), fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
        · show (if x < h n then 24 else cR x) < 25
          split
          · omega
          · exact i.bR x (by omega)
        · rw [hb_dL, tk x (by omega)]; exact i.eL x (by omega)
        · rw [hh] at hx
          show (if x - 1 < h n then 24 else cR (x - 1)) = hb.dR _ _ (if x < h n then 24 else cR x)
          rw [ite_eq_right (c := x < h n) (by omega)]
          by_cases hx2 : x = h n
          · rw [ite_eq_left (by omega), hx2, ht, ite_eq_left rfl, sig0 hn1]
            exact ((M16x12.F.h4 0 0 ⟨_, i.bR _ (Int.le_refl _)⟩).2).symm
          · rw [ite_eq_right (by omega), tk x hx2]
            have e := i.eR x (by omega)
            have b := i.bR (x - 1) (by omega)
            rw [e] at b ⊢
            exact ((M16x12.F.h4 ⟨_, sig_lt a x⟩ (t n x) ⟨_, i.bR x (by omega)⟩).1 b).symm
        · rw [hh, ← e3, sig0 (by omega), tk _ (by omega)]
          show hb.mem 4 _ 0 _ (if h n - 1 < h n then 24 else cR (h n - 1)) = true
          rw [ite_eq_left (by omega)]
          have e := i.eL (h n - 1) (by omega)
          rw [show h n - 1 + 1 = h n by omega, sig0 (by omega)] at e
          refine M16x12.F.h6 _ ⟨_, i.bL _ (by omega)⟩ ?_
          show ha.dL 0 _ (cL (h n - 1)) = 1 ∨ ha.dL 0 _ (cL (h n - 1)) = 2
          rw [← e]; exact hl
      have noO : ∀ m cL cR, hb.Inv (sig a) (q m) (h m) (t m) cL cR → ¬ act (q m) (t m (h m)) := by
        intro m cL cR i hr
        have im := i.m
        rw [act14 hr] at im
        exact Bool.noConfusion (im.symm.trans (M16x12.F.h8 _ ⟨_, sig_lt a _⟩ ⟨_, i.bL _ (Int.le_refl _)⟩ ⟨_, i.bR _ (Int.le_refl _)⟩))
      have run := fun n' (hn' : n + 1 ≤ n') (hm : ∀ m, n + 1 ≤ m → m < n' → ¬ evt a q h t m) =>
        Aut.inv_until hb_chk (sig_lt a) (sig_nx a) (n0 := n + 1) (fun n _ => g.p n) i1 n' hn'
          (fun m h1 h2 cL cR i => okh_run g har rfl hb_dL (hm m h1 h2) i)
      by_cases hev2 : ∃ m, n + 1 ≤ m ∧ evt a q h t m
      · obtain ⟨m, hm1, hm2, hmin2⟩ := least _ hev2
        obtain ⟨cL, cR, i⟩ := run m hm1 hmin2
        rcases hm2.2 with hr | ⟨h1, h2⟩
        · exact absurd (.inl hr) (noO m cL cR i)
        · have im := i.m
          rw [sig0 hm2.1, h1, h2] at im
          exact fin hb rfl hb_dL m cL cR i hm2.1 h1 h2 ((M16x12.F.h7 ⟨_, i.bL _ (Int.le_refl _)⟩ ⟨_, i.bR _ (Int.le_refl _)⟩).2 im)
      · obtain ⟨m, hm1, hr⟩ := g.i (n + 1)
        obtain ⟨cL, cR, i⟩ := run m hm1 (fun k h1 _ h3 => hev2 ⟨k, h1, h3⟩)
        exact absurd hr (noO m cL cR i)
    · rw [h1, h2] at im
      exact fin ha rfl (fun _ _ _ => rfl) n cL cR i hn.1 h1 h2 ((M16x12.F.h7 ⟨_, i.bL _ (Int.le_refl _)⟩ ⟨_, i.bR _ (Int.le_refl _)⟩).1 im)
  · refine ⟨a, 0, fun n _ hr => ?_⟩
    by_cases hx : a ≤ h n
    · exact hx
    · exact absurd ⟨n, Nat.zero_le _, by omega, .inl hr⟩ hev

theorem noO_left (g : RegB q h t r) : ∃ T, ∀ n, T ≤ n → q n = 14 → r ≤ h n := by
  obtain ⟨a, T, ha⟩ := leftB g
  have key : ∀ d : ℕ, ∃ T, ∀ n, T ≤ n → q n = 14 → a + d ≤ h n ∨ r ≤ h n := by
    intro d
    induction d with
    | zero =>
      refine ⟨T, fun n hn hq => ?_⟩
      obtain ⟨m, h1, h2, h3⟩ := oPhaseB g n hq
      rcases h2 with h2 | h2
      · have := ha m (by omega) h2; omega
      · have := g.ov m h2.1 h2.2; omega
    | succ d ih =>
      obtain ⟨T1, h1⟩ := ih
      by_cases hd : r ≤ a + d
      · exact ⟨T1, fun n hn hq => .inr (by have := h1 n hn hq; omega)⟩
      · obtain ⟨T2, h2, h3⟩ := finite_local2 T1 (fun n _ => g.p n) (a + d) (fun n _ hq => by have := g.a n hq; omega)
          (fun n hn hq => by have := h1 n hn hq; omega)
        refine ⟨T2, fun n hn hq => ?_⟩
        obtain ⟨m, k1, k2, k3⟩ := oPhaseB g n hq
        have k4 := h1 m (by omega) (act14 k2)
        rcases k2 with k2 | k2
        · have k5 : h m ≠ a + d := fun e => h3 m (by omega) ⟨e, k2⟩
          omega
        · have := g.ov m k2.1 k2.2; omega
  obtain ⟨T1, h1⟩ := key (r - a).toNat
  exact ⟨T1, fun n hn hq => by have := h1 n hn hq; omega⟩
end M16x12.F
