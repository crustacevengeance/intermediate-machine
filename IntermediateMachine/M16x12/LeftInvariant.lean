import IntermediateMachine.M16x12.LeftTable
/-! Invariant of the letter class `{_, c, f, g, i, j, *}` left of a stable border. -/

namespace M16x12Left

def upd (f : Int → Fin 12) (p : Int) (y : Fin 12) : Int → Fin 12 := fun x => if x = p then y else f x

def Run (q : Nat → Fin 16) (h : Nat → Int) (τ : Nat → Int → Fin 12) : Prop :=
  ∀ n, ∃ y d, M (q n) (τ n (h n)) = some (y, d, q (n + 1)) ∧ τ (n + 1) = upd (τ n) (h n) y ∧
    h (n + 1) = (if d then h n + 1 else h n - 1)

def NoLoop2 (q : Nat → Fin 16) (h : Nat → Int) (τ : Nat → Int → Fin 12) : Prop :=
  ∀ n, h (n + 1) = h n + 1 → τ n (h n + 1) ≠ 0 → q (n + 2) = q n → h (n + 2) = h n → τ (n + 2) = τ n → False

def isK (s : Fin 12) : Bool := s == 0 || s == 5 || s == 6 || s == 7 || s == 8 || s == 9 || s == 11
def isGS (s : Fin 12) : Bool := s == 7 || s == 11
def isG (s : Fin 12) : Bool := s == 7
def isS (s : Fin 12) : Bool := s == 4 || s == 5 || s == 6 || s == 7 || s == 9 || s == 11
def isCJ (s : Fin 12) : Bool := s == 5 || s == 9
def isRu (s : Fin 12) : Bool := s == 6 || s == 7 || s == 8 || s == 11

def Z (τ : Int → Fin 12) : Prop := ∀ x, x < 0 → isK (τ x) = true

def Zb (τ : Int → Fin 12) (h : Int) : Prop :=
  ∀ x, x < 0 → isK (τ x) = true ∨ (τ x = 4 ∧ h < x ∧ isCJ (τ (x - 1)) = true)
def Zb' (τ : Int → Fin 12) (h : Int) : Prop :=
  ∀ x, x < 0 → isK (τ x) = true ∨ (τ x = 4 ∧ (h = x ∨ (h < x ∧ isCJ (τ (x - 1)) = true)))

def seg (a : Int) (E : Fin 12 → Bool) (τ : Int → Fin 12) : Prop := ∀ x, a ≤ x → x < 0 → E (τ x) = true

def Low (lam : Int) (τ : Int → Fin 12) (h : Int) : Prop :=
  ∃ m, m ≤ lam ∧ m - 1 ≤ h ∧ (∀ x, x < m → τ x = 0) ∧ (∀ x, m ≤ x → x < lam → isRu (τ x) = true)

def St (q : Fin 16) (τ : Int → Fin 12) (h : Int) : Prop :=
  (q = 11 ∧ Z τ ∧ seg (h + 1) isGS τ) ∨ (q = 1 ∧ Z τ ∧ seg h isGS τ) ∨ (q = 6 ∧ Z τ ∧ seg (h + 1) isG τ) ∨
  ((q = 9 ∨ q = 8) ∧ Zb τ h ∧ seg (h + 1) isS τ) ∨ (q = 12 ∧ Zb' τ h ∧ seg h isS τ)

def Inv (lam : Int) (q : Fin 16) (τ : Int → Fin 12) (h : Int) : Prop :=
  Low lam τ h ∧ (0 ≤ h → Z τ) ∧ (h < 0 → St q τ h)

theorem upd_eq (f : Int → Fin 12) (p y) : upd f p y p = y := by simp [upd]
theorem upd_ne (f : Int → Fin 12) {p x : Int} (y) (hx : x ≠ p) : upd f p y x = f x := by simp [upd, hx]

theorem seg_upd_above {a h : Int} {E τ} (hs : seg a E τ) (ha : h < a) (y) : seg a E (upd τ h y) := by
  intro x h1 h2; rw [upd_ne _ _ (by omega)]; exact hs x h1 h2
theorem seg_sub {a : Int} {E E' : Fin 12 → Bool} {τ} (hs : seg a E τ) (hE : ∀ s, E s = true → E' s = true) : seg a E' τ :=
  fun x h1 h2 => hE _ (hs x h1 h2)
theorem seg_mono {a a' : Int} {E τ} (hs : seg a E τ) (ha : a ≤ a') : seg a' E τ := fun x h1 h2 => hs x (by omega) h2
theorem seg_cons {h : Int} {E τ y} (hs : seg (h + 1) E τ) (hy : E y = true) : seg h E (upd τ h y) := by
  intro x h1 h2
  by_cases e : x = h
  · subst e; rw [upd_eq]; exact hy
  · rw [upd_ne _ _ e]; exact hs x (by omega) h2
theorem seg_nil {E τ} : seg 0 E τ := fun _ h1 h2 => absurd h2 (by omega)
theorem seg_nil1 {h : Int} {E τ} (hh : 0 ≤ h) : seg h E τ := fun _ h1 h2 => absurd h2 (by omega)

theorem Z_upd {τ h y} (hz : Z τ) (hy : h < 0 → isK y = true) : Z (upd τ h y) := by
  intro x hx
  by_cases e : x = h
  · subst e; rw [upd_eq]; exact hy hx
  · rw [upd_ne _ _ e]; exact hz x hx
theorem Z_upd0 {τ h y} (hz : Z τ) (hh : 0 ≤ h) : Z (upd τ h y) := Z_upd hz (fun h' => absurd h' (by omega))
theorem Zb_of_Z {τ} (hz : Z τ) (h) : Zb τ h := fun x hx => .inl (hz x hx)
theorem Zb'_of_Z {τ} (hz : Z τ) (h) : Zb' τ h := fun x hx => .inl (hz x hx)
theorem Z_of_Zb {τ h} (hz : Zb τ h) (hh : 0 ≤ h) : Z τ := by
  intro x hx; rcases hz x hx with e | ⟨_, e, _⟩
  · exact e
  · omega
theorem Z_of_Zb' {τ h} (hz : Zb' τ h) (hh : 0 ≤ h) : Z τ := by
  intro x hx; rcases hz x hx with e | ⟨_, e | ⟨e, _⟩⟩
  · exact e
  · omega
  · omega
theorem Zb_head {τ h} (hz : Zb τ h) (hh : h < 0) : isK (τ h) = true := by
  rcases hz h hh with e | ⟨_, e, _⟩
  · exact e
  · omega

theorem Zb_left {τ h y} (hz : Zb τ h) (hy : isK y = true) (hc : isCJ (τ h) = true → isCJ y = true) :
    Zb (upd τ h y) (h - 1) := by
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

theorem Zb_right {τ h y} (hz : Zb τ h) (hy : isK y = true) (hc : isCJ (τ h) = false) :
    Zb (upd τ h y) (h + 1) := by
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

theorem Zb'_of_Zb {τ h y} (hz : Zb τ h) (hy : isK y = true) : Zb' (upd τ h y) (h + 1) := by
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

theorem Zb'_right {τ h y} (hz : Zb' τ h) (hy : isK y = true) : Zb' (upd τ h y) (h + 1) := by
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

theorem Zb_of_Z_G {τ h} (hz : Z τ) (hc : isCJ (τ (h - 1)) = true) : Zb (upd τ h 4) (h - 1) := by
  intro x hx
  by_cases e : x = h
  · subst e; rw [upd_eq]; refine .inr ⟨rfl, by omega, ?_⟩
    rw [upd_ne _ _ (by omega)]; exact hc
  · rw [upd_ne _ _ e]; exact .inl (hz x hx)

theorem Low_step {lam τ h y} (d : Bool) (hl : Low lam τ h)
    (h1 : h < lam → isRu (τ h) = true → isRu y = true)
    (h2 : τ h = 0 → h < lam → isCJ (τ (h - 1)) = true ∨ (y = 0 ∧ d = true) ∨ isRu y = true) :
    Low lam (upd τ h y) (if d then h + 1 else h - 1) := by
  obtain ⟨m, hm, hmh, hb, hr⟩ := hl
  have hd : h - 1 ≤ (if d then h + 1 else h - 1) := by cases d <;> simp <;> omega
  by_cases hmh' : m ≤ h
  · refine ⟨m, hm, by omega, fun x hx => ?_, fun x h3 h4 => ?_⟩
    · rw [upd_ne _ _ (by omega)]; exact hb x hx
    · by_cases e : x = h
      · subst e; rw [upd_eq]; exact h1 h4 (hr _ h3 h4)
      · rw [upd_ne _ _ e]; exact hr x h3 h4
  · have e : h = m - 1 := by omega
    have b0 : τ h = 0 := hb h (by omega)
    rcases h2 b0 (by omega) with cj | ⟨y0, d1⟩ | ru
    · rw [hb (h - 1) (by omega)] at cj; exact absurd cj (by decide)
    · subst y0 d1
      refine ⟨m, hm, by simp; omega, fun x hx => ?_, fun x h3 h4 => ?_⟩
      · by_cases e2 : x = h
        · subst e2; rw [upd_eq]
        · rw [upd_ne _ _ e2]; exact hb x hx
      · rw [upd_ne _ _ (by omega)]; exact hr x h3 h4
    · refine ⟨m - 1, by omega, by omega, fun x hx => ?_, fun x h3 h4 => ?_⟩
      · rw [upd_ne _ _ (by omega)]; exact hb x (by omega)
      · by_cases e2 : x = h
        · subst e2; rw [upd_eq]; exact ru
        · rw [upd_ne _ _ e2]; exact hr x (by omega) h4

theorem Low_R {lam τ h y} (hl : Low lam τ h) (h1 : h < lam → isRu (τ h) = true → isRu y = true)
    (h2 : τ h = 0 → h < lam → isCJ (τ (h - 1)) = true ∨ y = 0 ∨ isRu y = true) : Low lam (upd τ h y) (h + 1) := by
  have := Low_step true hl h1 (fun a b => by rcases h2 a b with c | c | c <;> simp [c])
  simpa using this
theorem Low_L {lam τ h y} (hl : Low lam τ h) (h1 : h < lam → isRu (τ h) = true → isRu y = true)
    (h2 : τ h = 0 → h < lam → isCJ (τ (h - 1)) = true ∨ isRu y = true) : Low lam (upd τ h y) (h - 1) := by
  have := Low_step false hl h1 (fun a b => by rcases h2 a b with c | c <;> simp [c])
  simpa using this

def bgOK (q : Fin 16) (s : Fin 12) : Bool :=
  match M q s with
  | some (y, false, q') => !(y == 8 || y == 10) || (q' == 11 || q' == 9 || q' == 6)
  | _ => true
theorem left_border_chk : ∀ (q : Fin 16) (s : Fin 12), (s = 8 ∨ s = 10) → bgOK q s = true := by decide
theorem left_border {q : Fin 16} {s y q'} (hs : s = 8 ∨ s = 10) (hM : M q s = some (y, false, q')) (hy : y = 8 ∨ y = 10) :
    q' = 11 ∨ q' = 9 ∨ q' = 6 := by
  have := left_border_chk q s hs
  simp only [bgOK, hM] at this
  rcases hy with rfl | rfl <;> simpa [or_assoc] using this

theorem K_cases : ∀ s : Fin 12, isK s = true → s = 0 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 11 := by decide
theorem S_cases : ∀ s : Fin 12, isS s = true → s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 9 ∨ s = 11 := by decide
theorem GS_cases : ∀ s : Fin 12, isGS s = true → s = 7 ∨ s = 11 := by decide

section run
variable {q : Nat → Fin 16} {h : Nat → Int} {τ : Nat → Int → Fin 12}

theorem G_blanc (R : Run q h τ) (NL : NoLoop2 q h τ) {n} (hq : q n = 6) (hs : τ n (h n) = 0) (hn : h n < 0)
    (hz : Z (τ n)) : isCJ (τ n (h n - 1)) = true := by
  obtain ⟨y, d, hM, hτ, hh⟩ := R n
  rw [hq, hs, M_6_0] at hM
  simp only [Option.some.injEq, Prod.mk.injEq] at hM
  obtain ⟨rfl, rfl, hq1⟩ := hM
  simp only [Bool.false_eq_true, ite_false] at hh
  have e1 : τ (n + 1) (h n - 1) = τ n (h n - 1) := by rw [hτ, upd_ne _ _ (by omega)]
  rcases K_cases (τ n (h n - 1)) (hz (h n - 1) (by omega)) with e | e | e | e | e | e | e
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
end M16x12Left
