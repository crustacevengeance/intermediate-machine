import IntermediateMachine.M16x12.LeftInvariant
/-! The invariant of `LeftInvariant` is preserved by one step. -/

namespace M16x12Left

theorem c1 {t : Int → Fin 12} {p lam : Int} {s y : Fin 12} (hs : t p = s) (h : isRu s = true → isRu y = true) :
    p < lam → isRu (t p) = true → isRu y = true := fun _ e => h (hs ▸ e)
theorem c2 {t : Int → Fin 12} {p lam : Int} {s : Fin 12} {P : Prop} (hs : t p = s) (h : s ≠ 0) :
    t p = 0 → p < lam → P := fun e _ => absurd (hs.symm.trans e) h
theorem kK {s : Fin 12} (h : isK s = true) {p : Int} : p < 0 → isK s = true := fun _ => h
theorem GSS : ∀ s, isGS s = true → isS s = true := by decide
theorem GgS : ∀ s, isG s = true → isS s = true := by decide

section
variable {q : Nat → Fin 16} {h : Nat → Int} {τ : Nat → Int → Fin 12}

theorem inv_step (R : Run q h τ) (NL : NoLoop2 q h τ) (hp : ∀ n, τ n 0 = 8 ∨ τ n 0 = 10) {lam : Int} (hlam : lam ≤ 0)
    (n : Nat) (I : Inv lam (q n) (τ n) (h n)) : Inv lam (q (n + 1)) (τ (n + 1)) (h (n + 1)) := by
  have hcj : q n = 6 → τ n (h n) = 0 → h n < 0 → Z (τ n) → isCJ (τ n (h n - 1)) = true :=
    fun a b c d => G_blanc R NL a b c d
  obtain ⟨y, d, hM, hτ, hh⟩ := R n
  obtain ⟨hL, hZ, hS⟩ := I
  have hp1 := hp (n + 1)
  rw [hτ] at hp1 ⊢
  rw [hh]
  by_cases h0 : 0 ≤ h n
  · have z := hZ h0
    refine ⟨Low_step d hL (fun e => absurd e (by omega)) (fun _ e => absurd e (by omega)), fun _ => Z_upd0 z h0,
      fun hneg => ?_⟩
    cases d with
    | true => simp at hneg; omega
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hneg ⊢
      have h00 : h n = 0 := by omega
      have hs := hp n
      rw [← h00] at hs
      rw [h00, upd_eq] at hp1
      have hb : Z (upd (τ n) (h n) y) := Z_upd0 z h0
      have sn : ∀ E, seg (h n - 1 + 1) E (upd (τ n) (h n) y) := fun _ => seg_nil1 (by omega)
      rcases left_border hs hM hp1 with e | e | e <;> rw [e]
      · exact .inl ⟨rfl, hb, sn _⟩
      · exact .inr (.inr (.inr (.inl ⟨.inl rfl, Zb_of_Z hb _, sn _⟩)))
      · exact .inr (.inr (.inl ⟨rfl, hb, sn _⟩))
  · have hn : h n < 0 := by omega
    have e1 : h n - 1 + 1 = h n := by omega
    rcases hS hn with ⟨hq, z, sg⟩ | ⟨hq, z, sg⟩ | ⟨hq, z, sg⟩ | ⟨hq, z, sg⟩ | ⟨hq, z, sg⟩
    ·
      rcases K_cases (τ n (h n)) (z (h n) hn) with hs | hs | hs | hs | hs | hs | hs <;> rw [hq, hs] at hM <;>
        simp at hM <;> obtain ⟨rfl, rfl, hq1⟩ := hM <;> rw [← hq1] <;> simp only [ite_true, ite_false, Bool.false_eq_true]
      ·
        exact ⟨Low_R hL (c1 hs (by decide)) (fun _ _ => .inr (.inl rfl)), fun _ => Z_upd z (kK rfl),
          fun _ => .inr (.inr (.inr (.inr ⟨rfl, Zb'_of_Z (Z_upd z (kK rfl)) _, seg_upd_above (seg_sub sg GSS) (by omega) _⟩)))⟩
      ·
        exact ⟨Low_R hL (c1 hs (by decide)) (c2 hs (by decide)), fun _ => Z_upd z (kK rfl),
          fun _ => .inr (.inl ⟨rfl, Z_upd z (kK rfl), seg_upd_above sg (by omega) _⟩)⟩
      ·
        exact ⟨Low_L hL (c1 hs (by decide)) (c2 hs (by decide)), fun e => absurd e (by omega),
          fun _ => .inl ⟨rfl, Z_upd z (kK rfl), by rw [e1]; exact seg_cons sg rfl⟩⟩
      ·
        exact ⟨Low_R hL (c1 hs (by decide)) (c2 hs (by decide)), fun _ => Z_upd z (kK rfl),
          fun _ => .inr (.inr (.inr (.inr ⟨rfl, Zb'_of_Z (Z_upd z (kK rfl)) _, seg_upd_above (seg_sub sg GSS) (by omega) _⟩)))⟩
      ·
        exact ⟨Low_L hL (c1 hs (by decide)) (c2 hs (by decide)), fun e => absurd e (by omega),
          fun _ => .inl ⟨rfl, Z_upd z (kK rfl), by rw [e1]; exact seg_cons sg rfl⟩⟩
    ·
      rcases GS_cases (τ n (h n)) (sg (h n) (Int.le_refl _) hn) with hs | hs <;> rw [hq, hs] at hM <;>
        simp at hM <;> obtain ⟨rfl, rfl, hq1⟩ := hM <;> rw [← hq1] <;> simp only [ite_true, ite_false, Bool.false_eq_true]
      · exact ⟨Low_R hL (c1 hs (by decide)) (c2 hs (by decide)), fun _ => Z_upd z (kK rfl),
          fun _ => .inr (.inl ⟨rfl, Z_upd z (kK rfl), seg_upd_above (seg_mono sg (by omega)) (by omega) _⟩)⟩
      · exact ⟨Low_R hL (c1 hs (by decide)) (c2 hs (by decide)), fun _ => Z_upd z (kK rfl),
          fun _ => .inr (.inl ⟨rfl, Z_upd z (kK rfl), seg_upd_above (seg_mono sg (by omega)) (by omega) _⟩)⟩
    ·
      have hc := hcj hq
      rcases K_cases (τ n (h n)) (z (h n) hn) with hs | hs | hs | hs | hs | hs | hs <;> rw [hq, hs] at hM <;>
        simp at hM <;> obtain ⟨rfl, rfl, hq1⟩ := hM <;> rw [← hq1] <;> simp only [ite_true, ite_false, Bool.false_eq_true]
      ·
        have c := hc hs hn z
        exact ⟨Low_L hL (c1 hs (by decide)) (fun _ _ => .inl c), fun e => absurd e (by omega),
          fun _ => .inr (.inr (.inr (.inl ⟨.inr rfl, Zb_of_Z_G z c, by rw [e1]; exact seg_cons (seg_sub sg GgS) rfl⟩)))⟩
      ·
        exact ⟨Low_R hL (c1 hs (by decide)) (c2 hs (by decide)), fun _ => Z_upd z (kK rfl),
          fun _ => .inr (.inr (.inr (.inr ⟨rfl, Zb'_of_Z (Z_upd z (kK rfl)) _, seg_upd_above (seg_sub sg GgS) (by omega) _⟩)))⟩
      ·
        exact ⟨Low_L hL (c1 hs (by decide)) (c2 hs (by decide)), fun e => absurd e (by omega),
          fun _ => .inr (.inr (.inl ⟨rfl, Z_upd z (kK rfl), by rw [e1]; exact seg_cons sg rfl⟩))⟩
      ·
        exact ⟨Low_R hL (c1 hs (by decide)) (c2 hs (by decide)), fun _ => Z_upd z (kK rfl),
          fun _ => .inr (.inr (.inr (.inr ⟨rfl, Zb'_of_Z (Z_upd z (kK rfl)) _, seg_upd_above (seg_sub sg GgS) (by omega) _⟩)))⟩
      ·
        exact ⟨Low_R hL (c1 hs (by decide)) (c2 hs (by decide)), fun _ => Z_upd z (kK rfl),
          fun _ => .inr (.inr (.inl ⟨rfl, Z_upd z (kK rfl), seg_upd_above (seg_mono sg (by omega)) (by omega) _⟩))⟩
      ·
        exact ⟨Low_R hL (c1 hs (by decide)) (c2 hs (by decide)), fun _ => Z_upd z (kK rfl),
          fun _ => .inr (.inr (.inl ⟨rfl, Z_upd z (kK rfl), seg_upd_above (seg_mono sg (by omega)) (by omega) _⟩))⟩
    ·
      rcases hq with hq | hq
      ·
        rcases K_cases (τ n (h n)) (Zb_head z hn) with hs | hs | hs | hs | hs | hs | hs <;> rw [hq, hs] at hM <;>
          simp at hM <;> obtain ⟨rfl, rfl, hq1⟩ := hM <;> rw [← hq1] <;> simp only [ite_true, ite_false, Bool.false_eq_true]
        ·
          exact ⟨Low_L hL (c1 hs (by decide)) (fun _ _ => .inr rfl), fun e => absurd e (by omega),
            fun _ => .inr (.inr (.inr (.inl ⟨.inr rfl, Zb_left z rfl (by rw [hs]; decide), by rw [e1]; exact seg_cons sg rfl⟩)))⟩
        all_goals first
          | exact ⟨Low_L hL (c1 hs (by decide)) (c2 hs (by decide)), fun e => absurd e (by omega),
              fun _ => .inr (.inr (.inr (.inl ⟨.inl rfl, Zb_left z rfl (by rw [hs]; decide), by rw [e1]; exact seg_cons sg rfl⟩)))⟩
          |
            exact ⟨Low_R hL (c1 hs (by decide)) (c2 hs (by decide)), fun e => Z_of_Zb' (Zb'_of_Zb z rfl) e,
              fun _ => .inr (.inr (.inr (.inr ⟨rfl, Zb'_of_Zb z rfl, seg_upd_above sg (by omega) _⟩)))⟩
      ·
        rcases K_cases (τ n (h n)) (Zb_head z hn) with hs | hs | hs | hs | hs | hs | hs <;> rw [hq, hs] at hM <;>
          simp at hM <;> obtain ⟨rfl, rfl, hq1⟩ := hM <;> rw [← hq1] <;> simp only [ite_true, ite_false, Bool.false_eq_true]
        all_goals first
          |
            exact ⟨Low_L hL (c1 hs (by decide)) (c2 hs (by decide)), fun e => absurd e (by omega),
              fun _ => .inr (.inr (.inr (.inl ⟨.inl rfl, Zb_left z rfl (by rw [hs]; decide), by rw [e1]; exact seg_cons sg rfl⟩)))⟩
          |
            exact ⟨Low_R hL (c1 hs (by decide)) (fun _ _ => .inr (.inr rfl)),
              fun e => Z_of_Zb (Zb_right z rfl (by rw [hs]; rfl)) e,
              fun _ => .inr (.inr (.inr (.inl ⟨.inr rfl, Zb_right z rfl (by rw [hs]; rfl),
                seg_upd_above (seg_mono sg (by omega)) (by omega) _⟩)))⟩
          | exact ⟨Low_R hL (c1 hs (by decide)) (c2 hs (by decide)),
              fun e => Z_of_Zb (Zb_right z rfl (by rw [hs]; rfl)) e,
              fun _ => .inr (.inr (.inr (.inl ⟨.inr rfl, Zb_right z rfl (by rw [hs]; rfl),
                seg_upd_above (seg_mono sg (by omega)) (by omega) _⟩)))⟩
    ·
      rcases S_cases (τ n (h n)) (sg (h n) (Int.le_refl _) hn) with hs | hs | hs | hs | hs | hs <;> rw [hq, hs] at hM <;>
        simp at hM <;> obtain ⟨rfl, rfl, hq1⟩ := hM <;> rw [← hq1] <;> simp only [ite_true, ite_false, Bool.false_eq_true]
      all_goals
        exact ⟨Low_R hL (c1 hs (by decide)) (c2 hs (by decide)), fun e => Z_of_Zb' (Zb'_right z rfl) e,
          fun _ => .inr (.inr (.inr (.inr ⟨rfl, Zb'_right z rfl, seg_upd_above (seg_mono sg (by omega)) (by omega) _⟩)))⟩
end
end M16x12Left
