import IntermediateMachine.M16x12.DigitFacts
/-! The invariant for all letters left of the border, under the hypothesis that J never reads `a` or `b` there. -/

namespace M16x12All
open M16x12Left
open M16x12Digit hiding seg

def isSG (s : Fin 12) : Bool := s == 1 || s == 2 || s == 3 || s == 4 || s == 5 || s == 6 || s == 7 || s == 9 || s == 10 || s == 11

def StG (q : Fin 16) (τ : Int → Fin 12) (h : Int) : Prop :=
  (q = 11 ∧ seg (h + 1) isGS τ) ∨ (q = 1 ∧ seg h isGS τ) ∨ (q = 6 ∧ seg (h + 1) isGH τ) ∨
  ((q = 9 ∨ q = 8) ∧ seg (h + 1) isSG τ) ∨ (q = 12 ∧ seg h isSG τ)

def InvG (lam : Int) (q : Fin 16) (τ : Int → Fin 12) (h : Int) : Prop := Low lam τ h ∧ (h < 0 → StG q τ h)

def HC (q : Nat → Fin 16) (h : Nat → Int) (τ : Nat → Int → Fin 12) : Prop :=
  ∀ n, q n = 9 → h n < 0 → τ n (h n) = 3 ∨ τ n (h n) = 4 → False

theorem all_cases : ∀ s : Fin 12, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 := by decide
theorem SG_cases : ∀ s : Fin 12, isSG s = true → s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 9 ∨ s = 10 ∨ s = 11 := by decide
theorem GSG : ∀ s, isGS s = true → isSG s = true := by decide
theorem GHG : ∀ s, isGH s = true → isSG s = true := by decide

section
variable {q : Nat → Fin 16} {h : Nat → Int} {τ : Nat → Int → Fin 12}

theorem G_blancG (R : Run q h τ) {n} (hq : q n = 6) (hs : τ n (h n) = 0) : τ n (h n - 1) ≠ 0 := by
  intro e
  obtain ⟨y, d, hM, hτ, hh⟩ := R n
  rw [hq, hs, M_6_0] at hM
  simp only [Option.some.injEq, Prod.mk.injEq] at hM
  obtain ⟨rfl, rfl, hq1⟩ := hM
  simp only [Bool.false_eq_true, ite_false] at hh
  have e1 : τ (n + 1) (h n - 1) = τ n (h n - 1) := by rw [hτ, upd_ne _ _ (by omega)]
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

theorem inv_stepG (R : Run q h τ) (hC : HC q h τ) (hp : ∀ n, τ n 0 = 8 ∨ τ n 0 = 10) {lam : Int} (hlam : lam ≤ 0)
    (n : Nat) (I : InvG lam (q n) (τ n) (h n)) : InvG lam (q (n + 1)) (τ (n + 1)) (h (n + 1)) := by
  have hcj : q n = 6 → τ n (h n) = 0 → τ n (h n - 1) ≠ 0 := fun a b => G_blancG R a b
  have hc := hC n
  obtain ⟨y, d, hM, hτ, hh⟩ := R n
  obtain ⟨hL, hS⟩ := I
  have hp1 := hp (n + 1)
  rw [hτ] at hp1 ⊢
  rw [hh]
  by_cases h0 : 0 ≤ h n
  · refine ⟨Low_step d hL (fun e => absurd e (by omega)) (fun _ e => absurd e (by omega)), fun hneg => ?_⟩
    cases d with
    | true => simp at hneg; omega
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hneg ⊢
      have h00 : h n = 0 := by omega
      have hs := hp n
      rw [← h00] at hs
      rw [h00, upd_eq] at hp1
      have sn : ∀ E, seg (h n - 1 + 1) E (upd (τ n) (h n) y) := fun _ => seg_nil1 (by omega)
      rcases left_border hs hM hp1 with e | e | e <;> rw [e]
      · exact .inl ⟨rfl, sn _⟩
      · exact .inr (.inr (.inr (.inl ⟨.inl rfl, sn _⟩)))
      · exact .inr (.inr (.inl ⟨rfl, sn _⟩))
  · have hn : h n < 0 := by omega
    have e1 : h n - 1 + 1 = h n := by omega
    rcases hS hn with ⟨hq, sg⟩ | ⟨hq, sg⟩ | ⟨hq, sg⟩ | ⟨hq, sg⟩ | ⟨hq, sg⟩
    ·
      rcases all_cases (τ n (h n)) with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs <;> rw [hq, hs] at hM <;>
        simp at hM <;> obtain ⟨rfl, rfl, hq1⟩ := hM <;> rw [← hq1] <;> simp only [ite_true, ite_false, Bool.false_eq_true]
      · exact ⟨Low_R hL (c1D hs (by decide)) (fun _ _ => .inr (.inl rfl)),
          fun _ => .inr (.inr (.inr (.inr ⟨rfl, seg_upd_above (seg_sub sg GSG) (by omega) _⟩)))⟩
      · exact ⟨Low_R hL (c1D hs (by decide)) (c2D hs (by decide)), fun _ => .inr (.inl ⟨rfl, seg_upd_above sg (by omega) _⟩)⟩
      · exact ⟨Low_L hL (c1D hs (by decide)) (c2D hs (by decide)), fun _ => .inl ⟨rfl, by rw [e1]; exact seg_cons sg rfl⟩⟩
      · exact ⟨Low_R hL (c1D hs (by decide)) (c2D hs (by decide)),
          fun _ => .inr (.inr (.inr (.inr ⟨rfl, seg_upd_above (seg_sub sg GSG) (by omega) _⟩)))⟩
      · exact ⟨Low_L hL (c1D hs (by decide)) (c2D hs (by decide)), fun _ => .inl ⟨rfl, by rw [e1]; exact seg_cons sg rfl⟩⟩
    ·
      rcases GS_cases (τ n (h n)) (sg (h n) (Int.le_refl _) hn) with hs | hs <;> rw [hq, hs] at hM <;>
        simp at hM <;> obtain ⟨rfl, rfl, hq1⟩ := hM <;> rw [← hq1] <;> simp only [ite_true, ite_false, Bool.false_eq_true]
      all_goals exact ⟨Low_R hL (c1D hs (by decide)) (c2D hs (by decide)),
          fun _ => .inr (.inl ⟨rfl, seg_upd_above (seg_mono sg (by omega)) (by omega) _⟩)⟩
    ·
      rcases all_cases (τ n (h n)) with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs <;> rw [hq, hs] at hM <;>
        simp at hM <;> obtain ⟨rfl, rfl, hq1⟩ := hM <;> rw [← hq1] <;> simp only [ite_true, ite_false, Bool.false_eq_true]
      ·
        have c := hcj hq hs
        exact ⟨Low_LH hL (c1D hs (by decide)) (fun _ _ => .inl c),
          fun _ => .inr (.inr (.inr (.inl ⟨.inr rfl, by rw [e1]; exact seg_cons (seg_sub sg GHG) rfl⟩)))⟩
      all_goals first
        | exact ⟨Low_L hL (c1D hs (by decide)) (c2D hs (by decide)), fun _ => .inr (.inr (.inl ⟨rfl, by rw [e1]; exact seg_cons sg rfl⟩))⟩
        | exact ⟨Low_R hL (c1D hs (by decide)) (c2D hs (by decide)),
            fun _ => .inr (.inr (.inr (.inr ⟨rfl, seg_upd_above (seg_sub sg GHG) (by omega) _⟩)))⟩
        | exact ⟨Low_R hL (c1D hs (by decide)) (c2D hs (by decide)),
            fun _ => .inr (.inr (.inl ⟨rfl, seg_upd_above (seg_mono sg (by omega)) (by omega) _⟩))⟩
    ·
      rcases hq with hq | hq
      · have hab : τ n (h n) ≠ 3 ∧ τ n (h n) ≠ 4 := ⟨fun e => hc hq hn (.inl e), fun e => hc hq hn (.inr e)⟩
        rcases all_cases (τ n (h n)) with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs
        all_goals first | exact absurd hs hab.1 | exact absurd hs hab.2 | skip
        all_goals (rw [hq, hs] at hM <;> simp at hM <;> obtain ⟨rfl, rfl, hq1⟩ := hM <;> rw [← hq1] <;>
          simp only [ite_true, ite_false, Bool.false_eq_true])
        all_goals first
          | exact ⟨Low_L hL (c1D hs (by decide)) (fun _ _ => .inr rfl),
              fun _ => .inr (.inr (.inr (.inl ⟨.inr rfl, by rw [e1]; exact seg_cons sg rfl⟩)))⟩
          | exact ⟨Low_L hL (c1D hs (by decide)) (c2D hs (by decide)),
              fun _ => .inr (.inr (.inr (.inl ⟨.inl rfl, by rw [e1]; exact seg_cons sg rfl⟩)))⟩
          | exact ⟨Low_R hL (c1D hs (by decide)) (c2D hs (by decide)),
              fun _ => .inr (.inr (.inr (.inr ⟨rfl, seg_upd_above sg (by omega) _⟩)))⟩
      · rcases all_cases (τ n (h n)) with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs <;> rw [hq, hs] at hM <;>
          simp at hM <;> obtain ⟨rfl, rfl, hq1⟩ := hM <;> rw [← hq1] <;> simp only [ite_true, ite_false, Bool.false_eq_true]
        all_goals first
          | exact ⟨Low_L hL (c1D hs (by decide)) (c2D hs (by decide)),
              fun _ => .inr (.inr (.inr (.inl ⟨.inl rfl, by rw [e1]; exact seg_cons sg rfl⟩)))⟩
          | exact ⟨Low_L hL (c1D hs (by decide)) (c2D hs (by decide)),
              fun _ => .inr (.inr (.inr (.inl ⟨.inr rfl, by rw [e1]; exact seg_cons sg rfl⟩)))⟩
          | exact ⟨Low_R hL (c1D hs (by decide)) (fun _ _ => .inr (.inr rfl)),
              fun _ => .inr (.inr (.inr (.inl ⟨.inr rfl, seg_upd_above (seg_mono sg (by omega)) (by omega) _⟩)))⟩
          | exact ⟨Low_R hL (c1D hs (by decide)) (c2D hs (by decide)),
              fun _ => .inr (.inr (.inr (.inl ⟨.inr rfl, seg_upd_above (seg_mono sg (by omega)) (by omega) _⟩)))⟩
          | exact ⟨Low_R hL (c1D hs (by decide)) (c2D hs (by decide)),
              fun _ => .inr (.inr (.inr (.inr ⟨rfl, seg_upd_above sg (by omega) _⟩)))⟩
    ·
      rcases SG_cases (τ n (h n)) (sg (h n) (Int.le_refl _) hn) with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs <;> rw [hq, hs] at hM <;>
        simp at hM <;> obtain ⟨rfl, rfl, hq1⟩ := hM <;> rw [← hq1] <;> simp only [ite_true, ite_false, Bool.false_eq_true]
      all_goals
        exact ⟨Low_R hL (c1D hs (by decide)) (c2D hs (by decide)),
          fun _ => .inr (.inr (.inr (.inr ⟨rfl, seg_upd_above (seg_mono sg (by omega)) (by omega) _⟩)))⟩
end
end M16x12All
