import IntermediateMachine.M16x12.Checks1
import IntermediateMachine.M16x12.Local
/-! A run without overflow and with infinitely many writes would keep them in a bounded interval, which is impossible. -/

namespace M16x12.F
open IntermediateMachine

structure Reg (q : ℕ → Fin 16) (h : ℕ → ℤ) (t : ℕ → ℤ → Fin 12) : Prop where
  p : ∀ n, StepAt q h t n
  a : ∀ n, q n ≠ 0
  d : ∀ n, q n = 14 → t n (h n) ≠ 10
  i : ∀ n, ∃ m, n ≤ m ∧ rel (q m).val (t m (h m)).val = true

  f : ∀ n, ∃ a b, a < h n ∧ h n < b ∧ (∀ x, x < a → t n x = 0) ∧ ∀ x, b < x → t n x = 0

variable {q : ℕ → Fin 16} {h : ℕ → ℤ} {t : ℕ → ℤ → Fin 12}

theorem Reg.shift (g : Reg q h t) (k : ℕ) : Reg (fun n => q (n + k)) (fun n => h (n + k)) (fun n => t (n + k)) where
  p n := by have := g.p (n + k); unfold StepAt at *; beta_reduce; rw [show n + 1 + k = n + k + 1 by omega]; exact this
  a n := g.a _
  d n := g.d _
  i n := by
    obtain ⟨m, h1, h2⟩ := g.i (n + k)
    exact ⟨m - k, by omega, by simp only [show m - k + k = m by omega]; exact h2⟩
  f n := g.f _

theorem rel_iff (q : Fin 16) (s : Fin 12) : rel q.val s.val = true ↔ q = 14 ∧ (s = 1 ∨ s = 5 ∨ s = 11) := by revert q s; decide +kernel

theorem oPhase (g : Reg q h t) (n : ℕ) (hq : q n = 14) :
    ∃ m, n ≤ m ∧ rel (q m).val (t m (h m)).val = true ∧ h m ≤ h n := by
  have tab : ∀ s : Fin 12, s ≠ 10 → ¬ rel 14 s.val = true → ∀ y m p, M 14 s = some (y, m, p) → m = false ∧ p = 14 := by decide +kernel
  obtain ⟨m, h1, h2⟩ := g.i n
  obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
  clear h1
  induction d generalizing n with
  | zero => exact ⟨n, Nat.le_refl _, h2, Int.le_refl _⟩
  | succ d ih =>
    by_cases hr : rel (q n).val (t n (h n)).val = true
    · exact ⟨n, Nat.le_refl _, hr, Int.le_refl _⟩
    · obtain ⟨y, m, e, ht, hh⟩ := g.p n
      rw [hq] at e hr
      obtain ⟨rfl, hp⟩ := tab _ (g.d n hq) hr _ _ _ e
      rw [ite_eq_right (by decide)] at hh
      obtain ⟨m, a1, a2, a3⟩ := ih (n + 1) hp (by rw [show n + 1 + d = n + (d + 1) by omega]; exact h2)
      exact ⟨m, by omega, a2, by omega⟩

theorem noL (g : Reg q h t) (n : ℕ) (hq : q n = 14) (hb : ∀ x, x ≤ h n → t n x = 0) : False := by
  obtain ⟨m, h1, h2⟩ := g.i n
  obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
  clear h1
  induction d generalizing n with
  | zero =>
    rw [Nat.add_zero, hq, hb _ (Int.le_refl _)] at h2; revert h2; decide
  | succ d ih =>
    obtain ⟨y, m, e, ht, hh⟩ := g.p n
    rw [hq, hb _ (Int.le_refl _)] at e
    obtain ⟨rfl, rfl, e3⟩ : (0 : Fin 12) = y ∧ false = m ∧ 14 = q (n + 1) := by
      have := Option.some.inj e; simpa only [Prod.mk.injEq] using this
    rw [ite_eq_right (by decide)] at hh
    refine ih (n + 1) e3.symm (fun x hx => ?_) (by rw [show n + 1 + d = n + (d + 1) by omega]; exact h2)
    rw [ht, ite_eq_right (by omega)]; exact hb _ (by omega)

theorem noR (g : Reg q h t) (n : ℕ) (hq : q n = 8) (hb : ∀ x, h n ≤ x → t n x = 0) : False := by
  obtain ⟨m, h1, h2⟩ := g.i n
  obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by omega⟩
  clear h1
  induction d generalizing n with
  | zero =>
    rw [Nat.add_zero, hq, hb _ (Int.le_refl _)] at h2; revert h2; decide
  | succ d ih =>
    obtain ⟨y, m, e, ht, hh⟩ := g.p n
    rw [hq, hb _ (Int.le_refl _)] at e
    obtain ⟨rfl, rfl, e3⟩ : (8 : Fin 12) = y ∧ true = m ∧ 8 = q (n + 1) := by
      have := Option.some.inj e; simpa only [Prod.mk.injEq] using this
    rw [ite_eq_left rfl] at hh
    refine ih (n + 1) e3.symm (fun x hx => ?_) (by rw [show n + 1 + d = n + (d + 1) by omega]; exact h2)
    rw [ht, ite_eq_right (by omega)]; exact hb _ (by omega)

theorem c1 : ∀ s : Fin 12, ∀ c : Fin 2, dr.dL 0 s.val c.val < 2 ∧ dr.dL 0 0 0 = 0 := by decide +kernel
theorem c2 : ∀ s : Fin 12, dr.dR 2 0 0 = 0 ∧ 12 ≤ dr.dR 1 s.val 0 ∧ dr.dR 1 s.val 0 < 18 := by decide +kernel
theorem c3 : ∀ s : Fin 12, ∀ c : Fin 18, 12 ≤ c.val → 12 ≤ dr.dR 0 s.val c.val ∧ dr.dR 0 s.val c.val < 18 := by decide +kernel
theorem c4 : ∀ q : Fin 16, q ≠ 0 → ∀ s : Fin 12, ∀ l : Fin 2, ∀ r : Fin 18, 12 ≤ r.val → dr.mem q.val s.val 0 l.val r.val = true := by decide +kernel
theorem c5 : ∀ (t : Fin 3) (s : Fin 12) (r : Fin 18), dr.dR t.val s.val r.val = 0 → s = 0 ∧ r.val = 0 := by decide +kernel
theorem c6 : ∀ s : Fin 12, s = 1 ∨ s = 5 ∨ s = 11 → ∀ (l : Fin 24) (r : Fin 18), dr.mem 14 s.val 2 l.val r.val = false := by decide +kernel

theorem okd_of {q : Fin 16} {s : Fin 12} {t l r : ℕ} (h1 : ¬ (q = 8 ∧ s = 0 ∧ r = 0)) (h2 : q = 14 → s ≠ 10) : okd q.val s.val t l r = true := by
  unfold okd
  rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true']
  constructor
  · cases hb : (Nat.beq q.val 8 && Nat.beq s.val 0 && Nat.beq r 0) with
    | false => rfl
    | true =>
      simp only [Bool.and_eq_true] at hb
      exact absurd ⟨Fin.ext (Nat.eq_of_beq_eq_true hb.1.1), Fin.ext (Nat.eq_of_beq_eq_true hb.1.2), Nat.eq_of_beq_eq_true hb.2⟩ h1
  · cases hb : (Nat.beq q.val 14 && Nat.beq s.val 10) with
    | false => rfl
    | true =>
      simp only [Bool.and_eq_true] at hb
      exact absurd (Fin.ext (Nat.eq_of_beq_eq_true hb.2)) (h2 (Fin.ext (Nat.eq_of_beq_eq_true hb.1)))

theorem exL (f : ℤ → ℕ → ℕ) (P : ℤ → ℕ → Prop) (a : ℤ) (c0 : ℕ) (h0 : ∀ x, x ≤ a → P x c0) (hb : ∀ x, x < a → f x c0 = c0)
    (hs : ∀ x c, a ≤ x → P x c → P (x + 1) (f x c)) : ∃ c : ℤ → ℕ, (∀ x, P x (c x)) ∧ ∀ x, c (x + 1) = f x (c x) := by
  let g : ℕ → ℕ := fun n => Nat.rec c0 (fun k v => f (a + k) v) n
  have hg : ∀ n : ℕ, P (a + n) (g n) := by
    intro n
    induction n with
    | zero => exact h0 _ (by omega)
    | succ n ih => rw [show a + (n + 1 : ℕ) = a + n + 1 by omega]; exact hs _ _ (by omega) ih
  refine ⟨fun x => g (x - a).toNat, fun x => ?_, fun x => ?_⟩
  · by_cases hx : x ≤ a
    · simp only [show (x - a).toNat = 0 by omega]; exact h0 _ hx
    · have := hg (x - a).toNat; rwa [show a + ((x - a).toNat : ℤ) = x by omega] at this
  · by_cases hx : x < a
    · simp only [show (x - a).toNat = 0 by omega, show (x + 1 - a).toNat = 0 by omega]; exact (hb x hx).symm
    · simp only [show (x + 1 - a).toNat = (x - a).toNat + 1 by omega]
      show f (a + ((x - a).toNat : ℤ)) _ = _
      rw [show a + ((x - a).toNat : ℤ) = x by omega]

def tau (b x : ℤ) : ℕ := if x < b then 0 else if x = b then 1 else 2
theorem tau0 {b x : ℤ} (h : x < b) : tau b x = 0 := by unfold tau; rw [ite_eq_left h]
theorem tau1 (b : ℤ) : tau b b = 1 := by unfold tau; rw [ite_eq_right (by omega), ite_eq_left rfl]
theorem tau2 {b x : ℤ} (h : b < x) : tau b x = 2 := by unfold tau; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
theorem tau_lt (b x : ℤ) : tau b x < 3 := by unfold tau; split; omega; split <;> omega
theorem tau_nx (b x : ℤ) : (tau b x, tau b (x + 1)) ∈ [(0, 0), (0, 1), (1, 2), (2, 2)] := by
  rcases Int.lt_trichotomy x b with h | h | h
  · by_cases h2 : x + 1 = b
    · rw [tau0 h, h2, tau1]; decide
    · rw [tau0 h, tau0 (by omega)]; decide
  · subst h; rw [tau1, tau2 (by omega)]; decide
  · rw [tau2 h, tau2 (by omega)]; decide

theorem rightSide (g : Reg q h t) : ∃ b, ∀ n, rel (q n).val (t n (h n)).val = true → h n ≤ b := by
  obtain ⟨a, b, ha, hb, fa, fb⟩ := g.f 0
  refine ⟨b, fun n hr => ?_⟩
  obtain ⟨cL, pL, eL⟩ := exL (fun x c => if x < b then dr.dL 0 (t 0 x).val c else 0) (fun _ c => c < 2) a 0 (fun _ _ => by omega)
    (fun x hx => by rw [ite_eq_left (by omega), fa x hx]; exact (c1 0 0).2)
    (fun x c _ hc => by
      split
      · exact (c1 _ ⟨c, hc⟩).1
      · omega)
  obtain ⟨cR, pR, eR⟩ := exL (fun x c => dr.dR (tau b (-x)) (t 0 (-x)).val c) (fun x c => c < 18 ∧ (-b < x → 12 ≤ c) ∧ (x ≤ -b → c = 0)) (-b) 0
    (fun x hx => ⟨by omega, fun h => by omega, fun _ => rfl⟩) (fun x hx => by rw [tau2 (by omega), fb _ (by omega)]; exact (c2 0).1)
    (fun x c hx hc => by
      by_cases h2 : x = -b
      · subst h2
        rw [Int.neg_neg, tau1, hc.2.2 (by omega)]
        exact ⟨(c2 _).2.2, fun _ => (c2 _).2.1, fun h => by omega⟩
      · rw [tau0 (by omega)]
        have := c3 (t 0 (-x)) ⟨c, hc.1⟩ (hc.2.1 (by omega))
        exact ⟨this.2, fun _ => this.1, fun h => by omega⟩)
  have i0 : ∃ cL cR, dr.Inv (tau b) (q 0) (h 0) (t 0) cL cR := by
    refine ⟨cL, fun x => cR (-x), fun x _ => Nat.lt_trans (pL x) (by decide), fun x _ => (pR (-x)).1, fun x hx => ?_, fun x hx => ?_, ?_⟩
    · rw [eL x, ite_eq_left (by omega), tau0 (by omega)]
    · have := eR (-x)
      simp only [Int.neg_neg] at this
      show cR (-(x - 1)) = _
      rw [show -(x - 1) = -x + 1 by omega]; exact this
    · rw [tau0 hb]
      exact c4 _ (g.a 0) _ ⟨_, pL _⟩ ⟨_, (pR _).1⟩ ((pR (-h 0)).2.1 (by omega))
  obtain ⟨cL, cR, i⟩ := Aut.inv_until dr_chk (tau_lt b) (tau_nx b) (n0 := 0) (fun n _ => g.p n) i0 n (Nat.zero_le _) (fun m _ _ cL cR i => by
    refine okd_of ?_ (g.d m)
    rintro ⟨h1, h2, h3⟩
    have key : ∀ k : ℕ, cR (h m + k) = 0 ∧ t m (h m + k) = 0 := by
      intro k
      induction k with
      | zero => rw [show h m + ((0 : ℕ) : ℤ) = h m by omega]; exact ⟨h3, h2⟩
      | succ k ih =>
        have e := i.eR (h m + (k + 1 : ℕ)) (by omega)
        rw [show h m + ((k + 1 : ℕ) : ℤ) - 1 = h m + k by omega, ih.1] at e
        have := c5 ⟨_, tau_lt b _⟩ _ ⟨_, i.bR (h m + (k + 1 : ℕ)) (by omega)⟩ e.symm
        exact ⟨this.2, this.1⟩
    refine noR g m h1 fun x hx => ?_
    have := (key (x - h m).toNat).2
    rwa [show h m + ((x - h m).toNat : ℤ) = x by omega] at this)
  by_cases hx : h n ≤ b
  · exact hx
  · exfalso
    have hm := i.m
    obtain ⟨h1, h2⟩ := (rel_iff _ _).1 hr
    rw [tau2 (by omega), h1] at hm
    have := c6 _ h2 ⟨_, i.bL _ (Int.le_refl _)⟩ ⟨_, i.bR _ (Int.le_refl _)⟩
    exact Bool.noConfusion (hm.symm.trans this)

theorem d0 : gbL = gaL := by decide +kernel
theorem d1 : ∀ s : Fin 12, ga.dL 0 0 0 = 0 ∧ (∀ c : Fin 5, ga.dL 1 s.val c.val = 4) ∧ ∀ r : Fin 12, ga.dR 1 s.val r.val = s.val := by decide +kernel
theorem d2 : ∀ q : Fin 16, q ≠ 0 → ∀ (s r : Fin 12), ga.mem q.val s.val 1 4 r.val = true := by decide +kernel
theorem d3 : ∀ (t : Fin 2) (s : Fin 12) (c : Fin 5), ga.dL t.val s.val c.val = 0 → s = 0 ∧ c.val = 0 := by decide +kernel
theorem d4 : ∀ (t : Fin 2) (s : Fin 12) (r : Fin 25), (ga.dR t.val s.val r.val < 25 → gb.dR t.val s.val r.val = ga.dR t.val s.val r.val) ∧
    gb.dR 0 2 r.val = 24 := by decide +kernel
theorem d5 : ∀ s : Fin 12, s = 1 ∨ s = 5 ∨ s = 11 → ∀ (l : Fin 5) (r : Fin 25), ga.mem 14 s.val 0 l.val r.val = true → l.val = 1 ∨ l.val = 2 := by decide +kernel
theorem d6 : ∀ (s : Fin 12) (l : Fin 5), (ga.dL 0 s.val l.val = 1 ∨ ga.dL 0 s.val l.val = 2) → gb.mem 4 s.val 0 l.val 24 = true := by decide +kernel
theorem d7 : ∀ (l : Fin 5) (r : Fin 25), (ga.mem 12 8 0 l.val r.val = true → l.val < 3) ∧ (gb.mem 12 8 0 l.val r.val = true → l.val < 3) := by decide +kernel
theorem d8 : ∀ (s : Fin 12) (t : Fin 2) (l : Fin 5) (r : Fin 25), gb.mem 14 s.val t.val l.val r.val = false := by decide +kernel

def phi (c : ℕ) (p : Fin 12) : ℕ := if c = 0 then 0 else if p = 8 then 2 else 1
theorem phi_lt (c p) : phi c p < 4 := by unfold phi; split; omega; split <;> omega
theorem e1 : ∀ (s p : Fin 12) (c : Fin 5), ga.dL 0 s.val c.val < 5 → phi (ga.dL 0 s.val c.val) s = mu.dL 0 s.val (phi c.val p) := by decide +kernel
theorem e2 : ∀ (s p : Fin 12) (c : Fin 5), ga.dL 0 s.val c.val < 3 → mu.mem 9 s.val 0 (phi c.val p) 1 = true := by decide +kernel
theorem e3 : ∀ s : Fin 12, mu.dR 1 10 0 = 1 ∧ mu.dR 2 s.val 0 = 0 := by decide +kernel
theorem e4 : ∀ (s : Fin 12) (l : Fin 4) (r : Fin 7), mu.mem 14 s.val 0 l.val r.val = false := by decide +kernel

theorem okm_of {q : Fin 16} {s : Fin 12} {t l r : ℕ} (h2 : q = 14 → s ≠ 10) : okm q.val s.val t l r = true := by
  have := okd_of (q := q) (s := s) (t := t) (l := l) (r := 1) (fun h => by omega) h2
  unfold okd at this; rw [Bool.and_eq_true] at this; exact this.2

theorem wallAt (g : Reg q h t) (n : ℕ) (h1 : q n = 12) (h2 : t n (h n) = 8) (cL : ℤ → ℕ) (bL : ∀ x, x ≤ h n → cL x < 5)
    (eL : ∀ x, x < h n → cL (x + 1) = ga.dL 0 (t n x).val (cL x)) (h3 : cL (h n) < 3) :
    ∀ m, n + 1 ≤ m → rel (q m).val (t m (h m)).val = true → h n ≤ h m := by
  obtain ⟨y, m, e, ht, hh⟩ := g.p n
  rw [h1, h2] at e
  obtain ⟨rfl, rfl, e3⟩ : (10 : Fin 12) = y ∧ false = m ∧ 9 = q (n + 1) := by
    have := Option.some.inj e; simpa only [Prod.mk.injEq] using this
  rw [ite_eq_right (by decide)] at hh
  have tk : ∀ x, x ≠ h n → t (n + 1) x = t n x := fun x hx => by rw [ht, ite_eq_right hx]
  have i0 : ∃ cL cR, mu.Inv (tau (h n)) (q (n + 1)) (h (n + 1)) (t (n + 1)) cL cR := by
    refine ⟨fun x => phi (cL x) (t n (x - 1)), fun x => if h n ≤ x then 0 else 1, fun x _ => phi_lt _ _, fun x _ => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
    · show (if h n ≤ x then 0 else 1) < 7
      split <;> omega
    · rw [hh] at hx
      show phi (cL (x + 1)) (t n (x + 1 - 1)) = _
      have e := eL x (by omega)
      have b := bL (x + 1) (by omega)
      rw [e] at b
      rw [tau0 (by omega), tk x (by omega), show x + 1 - 1 = x by omega, e]
      exact e1 _ _ ⟨_, bL x (by omega)⟩ b
    · rw [hh] at hx
      by_cases hx2 : x = h n
      · subst hx2
        rw [ht, ite_eq_left rfl, tau1]
        show (if h n ≤ h n - 1 then 0 else 1) = mu.dR 1 10 (if h n ≤ h n then 0 else 1)
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]; exact ((M16x12.F.e3 0).1).symm
      · rw [tau2 (by omega)]
        show (if h n ≤ x - 1 then 0 else 1) = mu.dR 2 _ (if h n ≤ x then 0 else 1)
        rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact ((M16x12.F.e3 _).2).symm
    · rw [hh, ← e3, tau0 (by omega), tk _ (by omega)]
      show mu.mem 9 _ 0 _ (if h n ≤ h n - 1 then 0 else 1) = true
      rw [ite_eq_right (by omega)]
      have e := eL (h n - 1) (by omega)
      rw [show h n - 1 + 1 = h n by omega] at e
      exact e2 _ _ ⟨_, bL _ (by omega)⟩ (by rw [← e]; exact h3)
  intro m hm hr
  obtain ⟨cL, cR, i⟩ := Aut.inv_until mu_chk (tau_lt (h n)) (tau_nx (h n)) (n0 := n + 1) (fun n _ => g.p n) i0 m hm
    (fun m _ _ cL cR i => okm_of (g.d m))
  by_cases hx : h n ≤ h m
  · exact hx
  · exfalso
    have im := i.m
    rw [tau0 (by omega), ((rel_iff _ _).1 hr).1] at im
    exact Bool.noConfusion (im.symm.trans (e4 _ ⟨_, i.bL _ (Int.le_refl _)⟩ ⟨_, i.bR _ (Int.le_refl _)⟩))

def sig (a x : ℤ) : ℕ := if x < a then 0 else 1
theorem sig_lt (a x) : sig a x < 2 := by unfold sig; split <;> omega
theorem sig_nx (a x : ℤ) : (sig a x, sig a (x + 1)) ∈ [(0, 0), (0, 1), (1, 1)] := by
  unfold sig
  by_cases h : x < a
  · by_cases h2 : x + 1 < a
    · rw [ite_eq_left h, ite_eq_left h2]; decide
    · rw [ite_eq_left h, ite_eq_right h2]; decide
  · rw [ite_eq_right h, ite_eq_right (by omega)]; decide
theorem sig0 {a x : ℤ} (h : x < a) : sig a x = 0 := by unfold sig; rw [ite_eq_left h]

def evt (a : ℤ) (q : ℕ → Fin 16) (h : ℕ → ℤ) (t : ℕ → ℤ → Fin 12) (n : ℕ) : Prop :=
  h n < a ∧ (rel (q n).val (t n (h n)).val = true ∨ (q n = 12 ∧ t n (h n) = 8))

theorem okg_of {q : Fin 16} {s : Fin 12} {t l r : ℕ} (h1 : ¬ (t = 0 ∧ (rel q.val s.val = true ∨ (q = 12 ∧ s = 8)))) (h2 : q = 14 → s ≠ 10)
    (h3 : ¬ (q = 14 ∧ s = 0 ∧ l = 0)) : okg q.val s.val t l r = true := by
  have h4 : (!(Nat.beq q.val 14 && Nat.beq s.val 10)) = true := okm_of (t := t) (l := l) (r := r) h2
  unfold okg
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

theorem okg_run (g : Reg q h t) {a : ℤ} {A : Aut} (hA : A.nL = 5) (hd : ∀ t s l, A.dL t s l = ga.dL t s l) {m : ℕ} (hm : ¬ evt a q h t m) {cL cR}
    (i : A.Inv (sig a) (q m) (h m) (t m) cL cR) : okg (q m).val (t m (h m)).val (sig a (h m)) (cL (h m)) (cR (h m)) = true := by
  refine okg_of ?_ (g.d m) ?_
  · rintro ⟨h1, h2⟩
    refine hm ⟨?_, h2⟩
    by_cases hx : h m < a
    · exact hx
    · unfold sig at h1; rw [ite_eq_right hx] at h1; omega
  · rintro ⟨h1, h2, h3⟩
    have key : ∀ k : ℕ, cL (h m - k) = 0 ∧ t m (h m - k) = 0 := by
      intro k
      induction k with
      | zero => rw [show h m - ((0 : ℕ) : ℤ) = h m by omega]; exact ⟨h3, h2⟩
      | succ k ih =>
        have e := i.eL (h m - (k + 1 : ℕ)) (by omega)
        rw [show h m - ((k + 1 : ℕ) : ℤ) + 1 = h m - k by omega, ih.1, hd] at e
        have := d3 ⟨_, sig_lt a _⟩ _ ⟨_, hA ▸ i.bL (h m - (k + 1 : ℕ)) (by omega)⟩ e.symm
        exact ⟨this.2, this.1⟩
    refine noL g m h1 fun x hx => ?_
    have := (key (h m - x).toNat).2
    rwa [show h m - ((h m - x).toNat : ℤ) = x by omega] at this

theorem least {P : ℕ → Prop} (n0 : ℕ) (h : ∃ n, n0 ≤ n ∧ P n) : ∃ n, n0 ≤ n ∧ P n ∧ ∀ m, n0 ≤ m → m < n → ¬ P m := by
  obtain ⟨n, h1, h2⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hx : ∃ m, n0 ≤ m ∧ m < n ∧ P m
    · obtain ⟨m, a, b, c⟩ := hx; exact ih m b a c
    · exact ⟨n, h1, h2, fun m a b c => hx ⟨m, a, b, c⟩⟩

theorem gb_dL (t s l) : gb.dL t s l = ga.dL t s l := by
  show (gbL >>> _) &&& 31 = (gaL >>> _) &&& 31
  rw [d0]; rfl

theorem leftSide (g : Reg q h t) : ∃ a T, ∀ n, T ≤ n → rel (q n).val (t n (h n)).val = true → a ≤ h n := by
  obtain ⟨a, b, ha, hb, fa, fb⟩ := g.f 0
  have i0 : ∃ cL cR, ga.Inv (sig a) (q 0) (h 0) (t 0) cL cR := by
    refine ⟨fun x => if x ≤ a then 0 else 4, fun x => (t 0 (x + 1)).val, fun x _ => ?_, fun x _ => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
    · show (if x ≤ a then 0 else 4) < 5
      split <;> omega
    · exact Nat.lt_trans (Fin.isLt _) (by decide)
    · show (if x + 1 ≤ a then 0 else 4) = ga.dL _ _ (if x ≤ a then 0 else 4)
      by_cases hx : x < a
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), sig0 hx, fa x hx]; exact ((d1 0).1).symm
      · unfold sig
        rw [ite_eq_right (by omega), ite_eq_right (c := x < a) hx]
        split
        · exact ((d1 (t 0 x)).2.1 0).symm
        · exact ((d1 (t 0 x)).2.1 4).symm
    · show (t 0 (x - 1 + 1)).val = _
      rw [show x - 1 + 1 = x by omega]
      unfold sig
      rw [ite_eq_right (by omega)]
      exact ((d1 (t 0 x)).2.2 _).symm
    · show ga.mem _ _ _ (if h 0 ≤ a then 0 else 4) _ = true
      unfold sig
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact d2 _ (g.a 0) _ _

  have fin : ∀ (A : Aut), A.nL = 5 → (∀ t s l, A.dL t s l = ga.dL t s l) → ∀ n cL cR, A.Inv (sig a) (q n) (h n) (t n) cL cR → h n < a →
      q n = 12 → t n (h n) = 8 → cL (h n) < 3 → ∃ a T, ∀ n, T ≤ n → rel (q n).val (t n (h n)).val = true → a ≤ h n := by
    intro A hA hd n cL cR i h1 h2 h3 h4
    refine ⟨h n, n + 1, wallAt g n h2 h3 cL (fun x hx => hA ▸ i.bL x hx) (fun x hx => ?_) h4⟩
    have := i.eL x hx
    rwa [hd, sig0 (by omega)] at this
  by_cases hev : ∃ n, 0 ≤ n ∧ evt a q h t n
  · obtain ⟨n, _, hn, hmin⟩ := least 0 hev
    obtain ⟨cL, cR, i⟩ := Aut.inv_until ga_chk (sig_lt a) (sig_nx a) (n0 := 0) (fun n _ => g.p n) i0 n (Nat.zero_le _)
      (fun m h1 h2 cL cR i => okg_run g rfl (fun _ _ _ => rfl) (hmin m h1 h2) i)
    have im := i.m
    rw [sig0 hn.1] at im
    rcases hn.2 with hr | ⟨h1, h2⟩
    · obtain ⟨h1, h2⟩ := (rel_iff _ _).1 hr
      rw [h1] at im
      have hl := d5 _ h2 ⟨_, i.bL _ (Int.le_refl _)⟩ ⟨_, i.bR _ (Int.le_refl _)⟩ im
      have tab : ∀ s : Fin 12, s = 1 ∨ s = 5 ∨ s = 11 → M 14 s = some (2, false, 4) := by decide +kernel
      obtain ⟨y, m, e, ht, hh⟩ := g.p n
      rw [h1, tab _ h2] at e
      obtain ⟨rfl, rfl, e3⟩ : (2 : Fin 12) = y ∧ false = m ∧ 4 = q (n + 1) := by
        have := Option.some.inj e; simpa only [Prod.mk.injEq] using this
      rw [ite_eq_right (by decide)] at hh
      have tk : ∀ x, x ≠ h n → t (n + 1) x = t n x := fun x hx => by rw [ht, ite_eq_right hx]
      have hn1 := hn.1
      have i1 : ∃ cL cR, gb.Inv (sig a) (q (n + 1)) (h (n + 1)) (t (n + 1)) cL cR := by
        refine ⟨cL, fun x => if x < h n then 24 else cR x, fun x hx => i.bL x (by omega), fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
        · show (if x < h n then 24 else cR x) < 25
          split
          · omega
          · exact i.bR x (by omega)
        · rw [gb_dL, tk x (by omega)]; exact i.eL x (by omega)
        · rw [hh] at hx
          show (if x - 1 < h n then 24 else cR (x - 1)) = gb.dR _ _ (if x < h n then 24 else cR x)
          rw [ite_eq_right (c := x < h n) (by omega)]
          by_cases hx2 : x = h n
          · rw [ite_eq_left (by omega), hx2, ht, ite_eq_left rfl, sig0 hn1]
            exact ((d4 0 0 ⟨_, i.bR _ (Int.le_refl _)⟩).2).symm
          · rw [ite_eq_right (by omega), tk x hx2]
            have e := i.eR x (by omega)
            have b := i.bR (x - 1) (by omega)
            rw [e] at b ⊢
            exact ((d4 ⟨_, sig_lt a x⟩ (t n x) ⟨_, i.bR x (by omega)⟩).1 b).symm
        · rw [hh, ← e3, sig0 (by omega), tk _ (by omega)]
          show gb.mem 4 _ 0 _ (if h n - 1 < h n then 24 else cR (h n - 1)) = true
          rw [ite_eq_left (by omega)]
          have e := i.eL (h n - 1) (by omega)
          rw [show h n - 1 + 1 = h n by omega, sig0 (by omega)] at e
          refine d6 _ ⟨_, i.bL _ (by omega)⟩ ?_
          show ga.dL 0 _ (cL (h n - 1)) = 1 ∨ ga.dL 0 _ (cL (h n - 1)) = 2
          rw [← e]; exact hl
      have noO : ∀ m cL cR, gb.Inv (sig a) (q m) (h m) (t m) cL cR → ¬ rel (q m).val (t m (h m)).val = true := by
        intro m cL cR i hr
        have im := i.m
        rw [((rel_iff _ _).1 hr).1] at im
        exact Bool.noConfusion (im.symm.trans (d8 _ ⟨_, sig_lt a _⟩ ⟨_, i.bL _ (Int.le_refl _)⟩ ⟨_, i.bR _ (Int.le_refl _)⟩))
      have run := fun n' (hn' : n + 1 ≤ n') (hm : ∀ m, n + 1 ≤ m → m < n' → ¬ evt a q h t m) =>
        Aut.inv_until gb_chk (sig_lt a) (sig_nx a) (n0 := n + 1) (fun n _ => g.p n) i1 n' hn'
          (fun m h1 h2 cL cR i => okg_run g rfl gb_dL (hm m h1 h2) i)
      by_cases hev2 : ∃ m, n + 1 ≤ m ∧ evt a q h t m
      · obtain ⟨m, hm1, hm2, hmin2⟩ := least _ hev2
        obtain ⟨cL, cR, i⟩ := run m hm1 hmin2
        rcases hm2.2 with hr | ⟨h1, h2⟩
        · exact absurd hr (noO m cL cR i)
        · have im := i.m
          rw [sig0 hm2.1, h1, h2] at im
          exact fin gb rfl gb_dL m cL cR i hm2.1 h1 h2 ((d7 ⟨_, i.bL _ (Int.le_refl _)⟩ ⟨_, i.bR _ (Int.le_refl _)⟩).2 im)
      · obtain ⟨m, hm1, hr⟩ := g.i (n + 1)
        obtain ⟨cL, cR, i⟩ := run m hm1 (fun k h1 _ h3 => hev2 ⟨k, h1, h3⟩)
        exact absurd hr (noO m cL cR i)
    · rw [h1, h2] at im
      exact fin ga rfl (fun _ _ _ => rfl) n cL cR i hn.1 h1 h2 ((d7 ⟨_, i.bL _ (Int.le_refl _)⟩ ⟨_, i.bR _ (Int.le_refl _)⟩).1 im)
  · refine ⟨a, 0, fun n _ hr => ?_⟩
    by_cases hx : a ≤ h n
    · exact hx
    · exact absurd ⟨n, Nat.zero_le _, by omega, .inl hr⟩ hev

theorem contra (g : Reg q h t) : False := by
  obtain ⟨b, hb⟩ := rightSide g
  obtain ⟨a, T, ha⟩ := leftSide g
  have key : ∀ d : ℕ, ∃ T, ∀ n, T ≤ n → q n = 14 → a + d ≤ h n := by
    intro d
    induction d with
    | zero =>
      refine ⟨T, fun n hn hq => ?_⟩
      obtain ⟨m, h1, h2, h3⟩ := oPhase g n hq
      have := ha m (by omega) h2
      omega
    | succ d ih =>
      obtain ⟨T1, h1⟩ := ih
      obtain ⟨T2, h2, h3⟩ := finite_local T1 (fun n _ => g.p n) (a + d) (fun n _ => g.a n) (fun n hn hq => ⟨g.d n hq, h1 n hn hq⟩)
      refine ⟨T2, fun n hn hq => ?_⟩
      obtain ⟨m, k1, k2, k3⟩ := oPhase g n hq
      have k4 := h1 m (by omega) ((rel_iff _ _).1 k2).1
      have k5 : h m ≠ a + d := fun e => h3 m (by omega) ⟨e, k2⟩
      omega
  obtain ⟨T1, h1⟩ := key (b + 1 - a).toNat
  obtain ⟨m, h2, h3⟩ := g.i T1
  have := h1 m h2 ((rel_iff _ _).1 h3).1
  have := hb m h3
  omega
end M16x12.F
