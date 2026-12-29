import IntermediateMachine.M16x12.LeftFrozen
/-! The invariant when the digits `0`, `1` are also allowed left of the border. -/

namespace M16x12Digit
open M16x12Left

def isGH (s : Fin 12) : Bool := s == 7 || s == 10

def isCJH (s : Fin 12) : Bool := s == 5 || s == 9 || s == 10

def isKD (s : Fin 12) : Bool := s == 10 || s == 1 || s == 2 || s == 0 || s == 5 || s == 6 || s == 7 || s == 8 || s == 9 || s == 11

def isSD (s : Fin 12) : Bool := s == 10 || s == 1 || s == 2 || s == 4 || s == 5 || s == 6 || s == 7 || s == 9 || s == 11

def ZD (τ : Int → Fin 12) : Prop := ∀ x, x < 0 → isKD (τ x) = true

def ZbD (τ : Int → Fin 12) (h : Int) : Prop :=
  ∀ x, x < 0 → isKD (τ x) = true ∨ (τ x = 4 ∧ h < x ∧ isCJH (τ (x - 1)) = true)
def ZbD' (τ : Int → Fin 12) (h : Int) : Prop :=
  ∀ x, x < 0 → isKD (τ x) = true ∨ (τ x = 4 ∧ (h = x ∨ (h < x ∧ isCJH (τ (x - 1)) = true)))

def seg (a : Int) (E : Fin 12 → Bool) (τ : Int → Fin 12) : Prop := ∀ x, a ≤ x → x < 0 → E (τ x) = true

def StD (q : Fin 16) (τ : Int → Fin 12) (h : Int) : Prop :=
  (q = 11 ∧ ZD τ ∧ seg (h + 1) isGS τ) ∨ (q = 1 ∧ ZD τ ∧ seg h isGS τ) ∨ (q = 6 ∧ ZD τ ∧ seg (h + 1) isGH τ) ∨
  ((q = 9 ∨ q = 8) ∧ ZbD τ h ∧ seg (h + 1) isSD τ) ∨ (q = 12 ∧ ZbD' τ h ∧ seg h isSD τ)

def InvD (lam : Int) (q : Fin 16) (τ : Int → Fin 12) (h : Int) : Prop :=
  Low lam τ h ∧ (0 ≤ h → ZD τ) ∧ (h < 0 → StD q τ h)

theorem ZD_upd {τ h y} (hz : ZD τ) (hy : h < 0 → isKD y = true) : ZD (upd τ h y) := by
  intro x hx
  by_cases e : x = h
  · subst e; rw [upd_eq]; exact hy hx
  · rw [upd_ne _ _ e]; exact hz x hx
theorem ZD_upd0 {τ h y} (hz : ZD τ) (hh : 0 ≤ h) : ZD (upd τ h y) := ZD_upd hz (fun h' => absurd h' (by omega))
theorem ZbD_of_Z {τ} (hz : ZD τ) (h) : ZbD τ h := fun x hx => .inl (hz x hx)
theorem ZbD'_of_Z {τ} (hz : ZD τ) (h) : ZbD' τ h := fun x hx => .inl (hz x hx)
theorem ZD_of_Zb {τ h} (hz : ZbD τ h) (hh : 0 ≤ h) : ZD τ := by
  intro x hx; rcases hz x hx with e | ⟨_, e, _⟩
  · exact e
  · omega
theorem ZD_of_Zb' {τ h} (hz : ZbD' τ h) (hh : 0 ≤ h) : ZD τ := by
  intro x hx; rcases hz x hx with e | ⟨_, e | ⟨e, _⟩⟩
  · exact e
  · omega
  · omega
theorem ZbD_head {τ h} (hz : ZbD τ h) (hh : h < 0) : isKD (τ h) = true := by
  rcases hz h hh with e | ⟨_, e, _⟩
  · exact e
  · omega

theorem ZbD_left {τ h y} (hz : ZbD τ h) (hy : isKD y = true) (hc : isCJH (τ h) = true → isCJH y = true) :
    ZbD (upd τ h y) (h - 1) := by
  intro x hx
  by_cases e : x = h
  · subst e; rw [upd_eq]; exact .inl hy
  · rw [upd_ne _ _ e]
    rcases hz x hx with k | ⟨b, hl, cj⟩
    · exact .inl k
    · refine .inr ⟨b, by omega, ?_⟩
      by_cases e' : x - 1 = h
      · rw [e', upd_eq]; rw [e'] at cj; exact hc cj
      · rw [upd_ne _ _ e']; exact cj

theorem ZbD_right {τ h y} (hz : ZbD τ h) (hy : isKD y = true) (hc : isCJH (τ h) = false) :
    ZbD (upd τ h y) (h + 1) := by
  intro x hx
  by_cases e : x = h
  · subst e; rw [upd_eq]; exact .inl hy
  · rw [upd_ne _ _ e]
    rcases hz x hx with k | ⟨b, hl, cj⟩
    · exact .inl k
    · have e' : x - 1 ≠ h := by
        intro e'; rw [e'] at cj; rw [hc] at cj; exact Bool.false_ne_true cj
      refine .inr ⟨b, by omega, ?_⟩
      rw [upd_ne _ _ e']; exact cj

theorem ZbD'_of_Zb {τ h y} (hz : ZbD τ h) (hy : isKD y = true) : ZbD' (upd τ h y) (h + 1) := by
  intro x hx
  by_cases e : x = h
  · subst e; rw [upd_eq]; exact .inl hy
  · rw [upd_ne _ _ e]
    rcases hz x hx with k | ⟨b, hl, cj⟩
    · exact .inl k
    · by_cases e2 : x = h + 1
      · exact .inr ⟨b, .inl e2.symm⟩
      · have e' : x - 1 ≠ h := by omega
        refine .inr ⟨b, .inr ⟨by omega, ?_⟩⟩
        rw [upd_ne _ _ e']; exact cj

theorem ZbD'_right {τ h y} (hz : ZbD' τ h) (hy : isKD y = true) : ZbD' (upd τ h y) (h + 1) := by
  intro x hx
  by_cases e : x = h
  · subst e; rw [upd_eq]; exact .inl hy
  · rw [upd_ne _ _ e]
    rcases hz x hx with k | ⟨b, e3 | ⟨hl, cj⟩⟩
    · exact .inl k
    · exact absurd e3.symm e
    · by_cases e2 : x = h + 1
      · exact .inr ⟨b, .inl e2.symm⟩
      · have e' : x - 1 ≠ h := by omega
        refine .inr ⟨b, .inr ⟨by omega, ?_⟩⟩
        rw [upd_ne _ _ e']; exact cj

theorem ZbD_of_Z_G {τ h} (hz : ZD τ) (hc : isCJH (τ (h - 1)) = true) : ZbD (upd τ h 4) (h - 1) := by
  intro x hx
  by_cases e : x = h
  · subst e; rw [upd_eq]; refine .inr ⟨rfl, by omega, ?_⟩
    rw [upd_ne _ _ (by omega)]; exact hc
  · rw [upd_ne _ _ e]; exact .inl (hz x hx)

theorem Low_LH {lam : Int} {τ : Int → Fin 12} {h : Int} {y : Fin 12} (hl : Low lam τ h)
    (h1 : h < lam → isRu (τ h) = true → isRu y = true)
    (h2 : τ h = 0 → h < lam → τ (h - 1) ≠ 0 ∨ isRu y = true) : Low lam (upd τ h y) (h - 1) := by
  obtain ⟨m, hm, hmh, hb, hr⟩ := hl
  by_cases hmh' : m ≤ h
  · refine ⟨m, hm, by omega, fun x hx => ?_, fun x h3 h4 => ?_⟩
    · rw [upd_ne _ _ (by omega)]; exact hb x hx
    · by_cases e : x = h
      · subst e; rw [upd_eq]; exact h1 h4 (hr _ h3 h4)
      · rw [upd_ne _ _ e]; exact hr x h3 h4
  · have b0 : τ h = 0 := hb h (by omega)
    rcases h2 b0 (by omega) with cj | ru
    · exact absurd (hb (h - 1) (by omega)) cj
    · refine ⟨m - 1, by omega, by omega, fun x hx => ?_, fun x h3 h4 => ?_⟩
      · rw [upd_ne _ _ (by omega)]; exact hb x (by omega)
      · by_cases e2 : x = h
        · subst e2; rw [upd_eq]; exact ru
        · rw [upd_ne _ _ e2]; exact hr x (by omega) h4
theorem cjh_ne : ∀ s : Fin 12, isCJH s = true → s ≠ 0 := by decide

theorem KD_cases : ∀ s : Fin 12, isKD s = true → s = 10 ∨ s = 1 ∨ s = 2 ∨ s = 0 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 11 := by decide
theorem SD_cases : ∀ s : Fin 12, isSD s = true → s = 10 ∨ s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 9 ∨ s = 11 := by decide
section run
variable {q : Nat → Fin 16} {h : Nat → Int} {τ : Nat → Int → Fin 12}

theorem G_blancD (R : Run q h τ) (NL : NoLoop2 q h τ) {n} (hq : q n = 6) (hs : τ n (h n) = 0) (hn : h n < 0)
    (hz : ZD (τ n)) : isCJH (τ n (h n - 1)) = true := by
  obtain ⟨y, d, hM, hτ, hh⟩ := R n
  rw [hq, hs, M_6_0] at hM
  simp only [Option.some.injEq, Prod.mk.injEq] at hM
  obtain ⟨rfl, rfl, hq1⟩ := hM
  simp only [Bool.false_eq_true, ite_false] at hh
  have e1 : τ (n + 1) (h n - 1) = τ n (h n - 1) := by rw [hτ, upd_ne _ _ (by omega)]
  rcases KD_cases (τ n (h n - 1)) (hz (h n - 1) (by omega)) with e | e | e | e | e | e | e | e | e | e
  · rw [e]; rfl
  · exfalso
    obtain ⟨y1, d1, hM1, _, _⟩ := R (n + 1)
    rw [← hq1, hh, e1, e, M_8_1] at hM1
    cases hM1
  · exfalso
    obtain ⟨y1, d1, hM1, _, _⟩ := R (n + 1)
    rw [← hq1, hh, e1, e, M_8_2] at hM1
    cases hM1
  ·
    exfalso
    obtain ⟨y1, d1, hM1, hτ1, hh1⟩ := R (n + 1)
    rw [← hq1, hh, e1, e, M_8_0] at hM1
    simp only [Option.some.injEq, Prod.mk.injEq] at hM1
    obtain ⟨rfl, rfl, hq2⟩ := hM1
    simp only [ite_true] at hh1
    obtain ⟨y2, d2, hM2, hτ2, hh2⟩ := R (n + 2)
    have e2 : τ (n + 2) (h (n + 2)) = 4 := by
      rw [hτ1, hh1, hh, upd_ne _ _ (by omega), hτ, show h n - 1 + 1 = h n by omega, upd_eq]
    rw [← hq2, e2, M_8_4] at hM2
    simp only [Option.some.injEq, Prod.mk.injEq] at hM2
    obtain ⟨rfl, rfl, hq3⟩ := hM2
    simp only [Bool.false_eq_true, ite_false] at hh2
    obtain ⟨y3, d3, hM3, _, _⟩ := R (n + 3)
    have e3 : τ (n + 3) (h (n + 3)) = 8 := by
      rw [hτ2, hh2, hh1, hh, show h n - 1 + 1 - 1 = h n - 1 by omega, upd_ne _ _ (by omega), hτ1, hh, upd_eq]
    rw [← hq3, e3, M_8_8] at hM3
    cases hM3
  · rw [e]; rfl
  ·
    exfalso
    obtain ⟨y1, d1, hM1, hτ1, hh1⟩ := R (n + 1)
    rw [← hq1, hh, e1, e, M_8_6] at hM1
    simp only [Option.some.injEq, Prod.mk.injEq] at hM1
    obtain ⟨rfl, rfl, hq2⟩ := hM1
    simp only [ite_true] at hh1
    obtain ⟨y2, d2, hM2, hτ2, hh2⟩ := R (n + 2)
    have e2 : τ (n + 2) (h (n + 2)) = 4 := by
      rw [hτ1, hh1, hh, upd_ne _ _ (by omega), hτ, show h n - 1 + 1 = h n by omega, upd_eq]
    rw [← hq2, e2, M_8_4] at hM2
    simp only [Option.some.injEq, Prod.mk.injEq] at hM2
    obtain ⟨rfl, rfl, hq3⟩ := hM2
    simp only [Bool.false_eq_true, ite_false] at hh2
    obtain ⟨y3, d3, hM3, _, _⟩ := R (n + 3)
    have e3 : τ (n + 3) (h (n + 3)) = 8 := by
      rw [hτ2, hh2, hh1, hh, show h n - 1 + 1 - 1 = h n - 1 by omega, upd_ne _ _ (by omega), hτ1, hh, upd_eq]
    rw [← hq3, e3, M_8_8] at hM3
    cases hM3
  · exfalso
    obtain ⟨y1, d1, hM1, _, _⟩ := R (n + 1)
    rw [← hq1, hh, e1, e, M_8_7] at hM1
    cases hM1
  · exfalso
    obtain ⟨y1, d1, hM1, _, _⟩ := R (n + 1)
    rw [← hq1, hh, e1, e, M_8_8] at hM1
    cases hM1
  · rw [e]; rfl
  ·
    exfalso
    obtain ⟨y1, d1, hM1, hτ1, hh1⟩ := R (n + 1)
    rw [← hq1, hh, e1, e, M_8_11] at hM1
    simp only [Option.some.injEq, Prod.mk.injEq] at hM1
    obtain ⟨rfl, rfl, hq2⟩ := hM1
    simp only [ite_true] at hh1
    obtain ⟨y2, d2, hM2, hτ2, hh2⟩ := R (n + 2)
    have e2 : τ (n + 2) (h (n + 2)) = 4 := by
      rw [hτ1, hh1, hh, upd_ne _ _ (by omega), hτ, show h n - 1 + 1 = h n by omega, upd_eq]
    rw [← hq2, e2, M_8_4] at hM2
    simp only [Option.some.injEq, Prod.mk.injEq] at hM2
    obtain ⟨rfl, rfl, hq3⟩ := hM2
    simp only [Bool.false_eq_true, ite_false] at hh2
    refine NL (n + 1) hh1 (by rw [hτ, hh, show h n - 1 + 1 = h n by omega, upd_eq]; decide)
      (by rw [← hq3, hq1]) (by rw [hh2, hh1, hh]; omega) ?_
    funext x
    rw [hτ2, hτ1, hh1, hh]
    by_cases ex : x = h n - 1 + 1
    · rw [ex, upd_eq, hτ, show h n - 1 + 1 = h n by omega, upd_eq]
    · rw [upd_ne _ _ ex]
      by_cases ex2 : x = h n - 1
      · rw [ex2, upd_eq, e1, e]
      · rw [upd_ne _ _ ex2]
end run
theorem c1D {t : Int → Fin 12} {p lam : Int} {s y : Fin 12} (hs : t p = s) (h : isRu s = true → isRu y = true) :
    p < lam → isRu (t p) = true → isRu y = true := fun _ e => h (hs ▸ e)
theorem c2D {t : Int → Fin 12} {p lam : Int} {s : Fin 12} {P : Prop} (hs : t p = s) (h : s ≠ 0) :
    t p = 0 → p < lam → P := fun e _ => absurd (hs.symm.trans e) h
theorem kKD {s : Fin 12} (h : isKD s = true) {p : Int} : p < 0 → isKD s = true := fun _ => h
theorem GSSD : ∀ s, isGS s = true → isSD s = true := by decide
theorem GgSD : ∀ s, isGH s = true → isSD s = true := by decide

section
variable {q : Nat → Fin 16} {h : Nat → Int} {τ : Nat → Int → Fin 12}

theorem inv_stepD (R : Run q h τ) (NL : NoLoop2 q h τ) (hp : ∀ n, τ n 0 = 8 ∨ τ n 0 = 10) {lam : Int} (hlam : lam ≤ 0)
    (n : Nat) (I : InvD lam (q n) (τ n) (h n)) : InvD lam (q (n + 1)) (τ (n + 1)) (h (n + 1)) := by
  have hcj : q n = 6 → τ n (h n) = 0 → h n < 0 → ZD (τ n) → isCJH (τ n (h n - 1)) = true :=
    fun a b c d => G_blancD R NL a b c d
  obtain ⟨y, d, hM, hτ, hh⟩ := R n
  obtain ⟨hL, hZ, hS⟩ := I
  have hp1 := hp (n + 1)
  rw [hτ] at hp1 ⊢
  rw [hh]
  by_cases h0 : 0 ≤ h n
  · have z := hZ h0
    refine ⟨Low_step d hL (fun e => absurd e (by omega)) (fun _ e => absurd e (by omega)), fun _ => ZD_upd0 z h0,
      fun hneg => ?_⟩
    cases d with
    | true => simp at hneg; omega
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hneg ⊢
      have h00 : h n = 0 := by omega
      have hs := hp n
      rw [← h00] at hs
      rw [h00, upd_eq] at hp1
      have hb : ZD (upd (τ n) (h n) y) := ZD_upd0 z h0
      have sn : ∀ E, seg (h n - 1 + 1) E (upd (τ n) (h n) y) := fun _ => seg_nil1 (by omega)
      rcases left_border hs hM hp1 with e | e | e <;> rw [e]
      · exact .inl ⟨rfl, hb, sn _⟩
      · exact .inr (.inr (.inr (.inl ⟨.inl rfl, ZbD_of_Z hb _, sn _⟩)))
      · exact .inr (.inr (.inl ⟨rfl, hb, sn _⟩))
  · have hn : h n < 0 := by omega
    have e1 : h n - 1 + 1 = h n := by omega
    rcases hS hn with ⟨hq, z, sg⟩ | ⟨hq, z, sg⟩ | ⟨hq, z, sg⟩ | ⟨hq, z, sg⟩ | ⟨hq, z, sg⟩
    ·
      rcases KD_cases (τ n (h n)) (z (h n) hn) with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs <;> rw [hq, hs] at hM <;>
        simp at hM <;> obtain ⟨rfl, rfl, hq1⟩ := hM <;> rw [← hq1] <;> simp only [ite_true, ite_false, Bool.false_eq_true]
      ·
        exact ⟨Low_R hL (c1D hs (by decide)) (fun _ _ => .inr (.inl rfl)), fun _ => ZD_upd z (kKD rfl),
          fun _ => .inr (.inr (.inr (.inr ⟨rfl, ZbD'_of_Z (ZD_upd z (kKD rfl)) _, seg_upd_above (seg_sub sg GSSD) (by omega) _⟩)))⟩
      ·
        exact ⟨Low_R hL (c1D hs (by decide)) (c2D hs (by decide)), fun _ => ZD_upd z (kKD rfl),
          fun _ => .inr (.inl ⟨rfl, ZD_upd z (kKD rfl), seg_upd_above sg (by omega) _⟩)⟩
      ·
        exact ⟨Low_L hL (c1D hs (by decide)) (c2D hs (by decide)), fun e => absurd e (by omega),
          fun _ => .inl ⟨rfl, ZD_upd z (kKD rfl), by rw [e1]; exact seg_cons sg rfl⟩⟩
      ·
        exact ⟨Low_R hL (c1D hs (by decide)) (c2D hs (by decide)), fun _ => ZD_upd z (kKD rfl),
          fun _ => .inr (.inr (.inr (.inr ⟨rfl, ZbD'_of_Z (ZD_upd z (kKD rfl)) _, seg_upd_above (seg_sub sg GSSD) (by omega) _⟩)))⟩
      ·
        exact ⟨Low_L hL (c1D hs (by decide)) (c2D hs (by decide)), fun e => absurd e (by omega),
          fun _ => .inl ⟨rfl, ZD_upd z (kKD rfl), by rw [e1]; exact seg_cons sg rfl⟩⟩
    ·
      rcases GS_cases (τ n (h n)) (sg (h n) (Int.le_refl _) hn) with hs | hs <;> rw [hq, hs] at hM <;>
        simp at hM <;> obtain ⟨rfl, rfl, hq1⟩ := hM <;> rw [← hq1] <;> simp only [ite_true, ite_false, Bool.false_eq_true]
      · exact ⟨Low_R hL (c1D hs (by decide)) (c2D hs (by decide)), fun _ => ZD_upd z (kKD rfl),
          fun _ => .inr (.inl ⟨rfl, ZD_upd z (kKD rfl), seg_upd_above (seg_mono sg (by omega)) (by omega) _⟩)⟩
      · exact ⟨Low_R hL (c1D hs (by decide)) (c2D hs (by decide)), fun _ => ZD_upd z (kKD rfl),
          fun _ => .inr (.inl ⟨rfl, ZD_upd z (kKD rfl), seg_upd_above (seg_mono sg (by omega)) (by omega) _⟩)⟩
    ·
      have hc := hcj hq
      rcases KD_cases (τ n (h n)) (z (h n) hn) with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs <;> rw [hq, hs] at hM <;>
        simp at hM <;> obtain ⟨rfl, rfl, hq1⟩ := hM <;> rw [← hq1] <;> simp only [ite_true, ite_false, Bool.false_eq_true]
      ·
        exact ⟨Low_L hL (c1D hs (by decide)) (c2D hs (by decide)), fun e => absurd e (by omega),
          fun _ => .inr (.inr (.inl ⟨rfl, ZD_upd z (kKD rfl), by rw [e1]; exact seg_cons sg rfl⟩))⟩
      ·
        have c := hc hs hn z
        exact ⟨Low_LH hL (c1D hs (by decide)) (fun _ _ => .inl (cjh_ne _ c)), fun e => absurd e (by omega),
          fun _ => .inr (.inr (.inr (.inl ⟨.inr rfl, ZbD_of_Z_G z c, by rw [e1]; exact seg_cons (seg_sub sg GgSD) rfl⟩)))⟩
      ·
        exact ⟨Low_R hL (c1D hs (by decide)) (c2D hs (by decide)), fun _ => ZD_upd z (kKD rfl),
          fun _ => .inr (.inr (.inr (.inr ⟨rfl, ZbD'_of_Z (ZD_upd z (kKD rfl)) _, seg_upd_above (seg_sub sg GgSD) (by omega) _⟩)))⟩
      ·
        exact ⟨Low_L hL (c1D hs (by decide)) (c2D hs (by decide)), fun e => absurd e (by omega),
          fun _ => .inr (.inr (.inl ⟨rfl, ZD_upd z (kKD rfl), by rw [e1]; exact seg_cons sg rfl⟩))⟩
      ·
        exact ⟨Low_R hL (c1D hs (by decide)) (c2D hs (by decide)), fun _ => ZD_upd z (kKD rfl),
          fun _ => .inr (.inr (.inr (.inr ⟨rfl, ZbD'_of_Z (ZD_upd z (kKD rfl)) _, seg_upd_above (seg_sub sg GgSD) (by omega) _⟩)))⟩
      ·
        exact ⟨Low_R hL (c1D hs (by decide)) (c2D hs (by decide)), fun _ => ZD_upd z (kKD rfl),
          fun _ => .inr (.inr (.inl ⟨rfl, ZD_upd z (kKD rfl), seg_upd_above (seg_mono sg (by omega)) (by omega) _⟩))⟩
      ·
        exact ⟨Low_R hL (c1D hs (by decide)) (c2D hs (by decide)), fun _ => ZD_upd z (kKD rfl),
          fun _ => .inr (.inr (.inl ⟨rfl, ZD_upd z (kKD rfl), seg_upd_above (seg_mono sg (by omega)) (by omega) _⟩))⟩
    ·
      rcases hq with hq | hq
      ·
        rcases KD_cases (τ n (h n)) (ZbD_head z hn) with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs <;> rw [hq, hs] at hM <;>
          simp at hM <;> obtain ⟨rfl, rfl, hq1⟩ := hM <;> rw [← hq1] <;> simp only [ite_true, ite_false, Bool.false_eq_true]
        all_goals first
          |
            exact ⟨Low_L hL (c1D hs (by decide)) (fun _ _ => .inr rfl), fun e => absurd e (by omega),
              fun _ => .inr (.inr (.inr (.inl ⟨.inr rfl, ZbD_left z rfl (by rw [hs]; decide), by rw [e1]; exact seg_cons sg rfl⟩)))⟩
          | exact ⟨Low_L hL (c1D hs (by decide)) (c2D hs (by decide)), fun e => absurd e (by omega),
              fun _ => .inr (.inr (.inr (.inl ⟨.inl rfl, ZbD_left z rfl (by rw [hs]; decide), by rw [e1]; exact seg_cons sg rfl⟩)))⟩
          |
            exact ⟨Low_R hL (c1D hs (by decide)) (c2D hs (by decide)), fun e => ZD_of_Zb' (ZbD'_of_Zb z rfl) e,
              fun _ => .inr (.inr (.inr (.inr ⟨rfl, ZbD'_of_Zb z rfl, seg_upd_above sg (by omega) _⟩)))⟩
      ·
        rcases KD_cases (τ n (h n)) (ZbD_head z hn) with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs <;> rw [hq, hs] at hM <;>
          simp at hM <;> obtain ⟨rfl, rfl, hq1⟩ := hM <;> rw [← hq1] <;> simp only [ite_true, ite_false, Bool.false_eq_true]
        all_goals first
          |
            exact ⟨Low_R hL (c1D hs (by decide)) (c2D hs (by decide)), fun e => ZD_of_Zb' (ZbD'_of_Zb z rfl) e,
              fun _ => .inr (.inr (.inr (.inr ⟨rfl, ZbD'_of_Zb z rfl, seg_upd_above sg (by omega) _⟩)))⟩
          |
            exact ⟨Low_L hL (c1D hs (by decide)) (c2D hs (by decide)), fun e => absurd e (by omega),
              fun _ => .inr (.inr (.inr (.inl ⟨.inl rfl, ZbD_left z rfl (by rw [hs]; decide), by rw [e1]; exact seg_cons sg rfl⟩)))⟩
          |
            exact ⟨Low_R hL (c1D hs (by decide)) (fun _ _ => .inr (.inr rfl)),
              fun e => ZD_of_Zb (ZbD_right z rfl (by rw [hs]; rfl)) e,
              fun _ => .inr (.inr (.inr (.inl ⟨.inr rfl, ZbD_right z rfl (by rw [hs]; rfl),
                seg_upd_above (seg_mono sg (by omega)) (by omega) _⟩)))⟩
          | exact ⟨Low_R hL (c1D hs (by decide)) (c2D hs (by decide)),
              fun e => ZD_of_Zb (ZbD_right z rfl (by rw [hs]; rfl)) e,
              fun _ => .inr (.inr (.inr (.inl ⟨.inr rfl, ZbD_right z rfl (by rw [hs]; rfl),
                seg_upd_above (seg_mono sg (by omega)) (by omega) _⟩)))⟩
    ·
      rcases SD_cases (τ n (h n)) (sg (h n) (Int.le_refl _) hn) with hs | hs | hs | hs | hs | hs | hs | hs | hs <;> rw [hq, hs] at hM <;>
        simp at hM <;> obtain ⟨rfl, rfl, hq1⟩ := hM <;> rw [← hq1] <;> simp only [ite_true, ite_false, Bool.false_eq_true]
      all_goals
        exact ⟨Low_R hL (c1D hs (by decide)) (c2D hs (by decide)), fun e => ZD_of_Zb' (ZbD'_right z rfl) e,
          fun _ => .inr (.inr (.inr (.inr ⟨rfl, ZbD'_right z rfl, seg_upd_above (seg_mono sg (by omega)) (by omega) _⟩)))⟩
end
end M16x12Digit
