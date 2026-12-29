import IntermediateMachine.M16x12.LeftStep
/-! Tools: a bounded increasing sequence of cell values freezes; facts on the table. -/

namespace M16x12Left

theorem freeze1 (g : Nat → Nat) (B : Nat) (hb : ∀ n, g n ≤ B) (T0 : Nat) (hm : ∀ n, T0 ≤ n → g n ≤ g (n + 1)) :
    ∃ T, T0 ≤ T ∧ ∀ n, T ≤ n → g n = g T := by
  have mono : ∀ a k, T0 ≤ a → g a ≤ g (a + k) := by
    intro a k ha
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => exact Nat.le_trans ih (hm _ (by omega))
  suffices H : ∀ d a, T0 ≤ a → B - g a ≤ d → ∃ T, T0 ≤ T ∧ ∀ n, T ≤ n → g n = g T from H _ T0 (Nat.le_refl _) (Nat.le_refl _)
  intro d
  induction d with
  | zero =>
    intro a ha hd
    refine ⟨a, ha, fun n hn => ?_⟩
    have := mono a (n - a) ha
    rw [Nat.add_sub_cancel' hn] at this
    have := hb n; have := hb a; omega
  | succ d ih =>
    intro a ha hd
    by_cases hc : ∀ n, a ≤ n → g n = g a
    · exact ⟨a, ha, hc⟩
    · have : ∃ n, a ≤ n ∧ g n ≠ g a := Classical.byContradiction fun h' => hc fun n hn =>
        Classical.byContradiction fun e => h' ⟨n, hn, e⟩
      obtain ⟨n, hn, e⟩ := this
      have := mono a (n - a) ha
      rw [Nat.add_sub_cancel' hn] at this
      have := hb n
      exact ih n (by omega) (by omega)

theorem freeze (f : Nat → Int → Nat) (B : Nat) (hb : ∀ n x, f n x ≤ B) (T0 : Nat) (a : Int)
    (hm : ∀ n x, T0 ≤ n → a ≤ x → x < 0 → f n x ≤ f (n + 1) x) :
    ∃ T, T0 ≤ T ∧ ∀ n, T ≤ n → ∀ x, a ≤ x → x < 0 → f n x = f T x := by
  suffices H : ∀ k : Nat, ∃ T, T0 ≤ T ∧ ∀ n, T ≤ n → ∀ x, a ≤ x → x < a + k → x < 0 → f n x = f T x by
    obtain ⟨T, h1, h2⟩ := H (-a).toNat
    exact ⟨T, h1, fun n hn x hx1 hx2 => h2 n hn x hx1 (by omega) hx2⟩
  intro k
  induction k with
  | zero => exact ⟨T0, Nat.le_refl _, fun n _ x h1 h2 => absurd h2 (by omega)⟩
  | succ k ih =>
    obtain ⟨T1, h1, h2⟩ := ih
    by_cases hx : a + k < 0
    · obtain ⟨T2, h3, h4⟩ := freeze1 (fun n => f n (a + k)) B (fun n => hb n _) T0
        (fun n hn => hm n _ hn (by omega) hx)
      refine ⟨max T1 T2, by omega, fun n hn x hx1 hx2 hx3 => ?_⟩
      by_cases e : x = a + k
      · subst e
        have u := h4 n (by omega); have v := h4 (max T1 T2) (by omega)
        rw [u, v]
      · rw [h2 n (by omega) x hx1 (by omega) hx3, h2 (max T1 T2) (by omega) x hx1 (by omega) hx3]
    · exact ⟨T1, h1, fun n hn x hx1 hx2 hx3 => h2 n hn x hx1 (by omega) hx3⟩

theorem max_case (P : Int → Prop) (a : Int) (h : ∃ x, a ≤ x ∧ x < 0 ∧ P x) :
    ∃ g, a ≤ g ∧ g < 0 ∧ P g ∧ ∀ x, g < x → x < 0 → ¬ P x := by
  suffices H : ∀ k : Nat, (∃ x, a ≤ x ∧ x ≤ a + k ∧ P x) →
      ∃ g, a ≤ g ∧ g ≤ a + k ∧ P g ∧ ∀ x, g < x → x ≤ a + k → ¬ P x by
    obtain ⟨x, h1, h2, h3⟩ := h
    obtain ⟨g, g1, g2, g3, g4⟩ := H (-1 - a).toNat ⟨x, h1, by omega, h3⟩
    exact ⟨g, g1, by omega, g3, fun x h1 h2 => g4 x h1 (by omega)⟩
  intro k
  induction k with
  | zero =>
    intro ⟨x, h1, h2, h3⟩
    have e : x = a := by omega
    subst e
    exact ⟨x, h1, h2, h3, fun y h4 h5 => absurd h5 (by omega)⟩
  | succ k ih =>
    intro ⟨x, h1, h2, h3⟩
    by_cases hp : P (a + (k + 1 : Nat))
    · exact ⟨_, by omega, Int.le_refl _, hp, fun y h4 h5 => absurd h5 (by omega)⟩
    · have hx : x ≠ a + (k + 1 : Nat) := fun e => hp (e ▸ h3)
      obtain ⟨g, g1, g2, g3, g4⟩ := ih ⟨x, h1, by omega, h3⟩
      refine ⟨g, g1, by omega, g3, fun y h4 h5 py => ?_⟩
      by_cases e : y = a + (k + 1 : Nat)
      · subst e; exact hp py
      · exact g4 y h4 (by omega) py

def rk (s : Fin 12) : Nat := if isRu s = true then 2 else if isCJ s = true then 0 else 1
theorem rk_le (s : Fin 12) : rk s ≤ 2 := by unfold rk; split <;> (try split) <;> omega

def inZone (q : Fin 16) (s : Fin 12) : Bool :=
  ((q == 11 || q == 1 || q == 6 || q == 9 || q == 8) && isK s) || (q == 12 && isS s)

theorem zone_of_St {q t p} (hs : St q t p) (hp : p < 0) : inZone q (t p) = true := by
  rcases hs with ⟨rfl, z, _⟩ | ⟨rfl, z, _⟩ | ⟨rfl, z, _⟩ | ⟨e, z, _⟩ | ⟨rfl, _, sg⟩
  · have := z p hp; simp [inZone, this]
  · have := z p hp; simp [inZone, this]
  · have := z p hp; simp [inZone, this]
  · have := Zb_head z hp; rcases e with rfl | rfl <;> simp [inZone, this]
  · have := sg p (Int.le_refl _) hp; simp [inZone, this]

def okRk (q : Fin 16) (s : Fin 12) : Bool := match M q s with | some (y, _, _) => decide (rk s ≤ rk y) | none => true
theorem rk_chk : ∀ q s, inZone q s = true → okRk q s = true := by decide

theorem rk_mono {q s y d q'} (hz : inZone q s = true) (hM : M q s = some (y, d, q')) : rk s ≤ rk y := by
  have := rk_chk q s hz; simp only [okRk, hM] at this; exact of_decide_eq_true this

def okI (q : Fin 16) (s : Fin 12) : Bool := match M q s with | some (y, _, _) => !(y == 8 && s != 8) || q == 8 | none => true
theorem I_chk : ∀ q s, inZone q s = true → okI q s = true := by decide

theorem i_by_I {q s y d q'} (hz : inZone q s = true) (hM : M q s = some (y, d, q')) (hy : y = 8) (hs : s ≠ 8) : q = 8 := by
  have := I_chk q s hz; simp only [okI, hM] at this; subst hy
  simpa [hs] using this

def okToI (q : Fin 16) (s : Fin 12) : Bool := match M q s with | some (_, d, q') => !(q' == 8) || q == 8 || (s == 0 && !d) | none => true
theorem toI_chk : ∀ q s, okToI q s = true := by decide

theorem toI {q s y d} (hM : M q s = some (y, d, 8)) : q = 8 ∨ (s = 0 ∧ d = false) := by
  have := toI_chk q s; simp only [okToI, hM] at this; simpa using this

def okIR (s : Fin 12) : Bool := match M 8 s with | some (y, true, _) => isRu y | _ => true
theorem IR_chk : ∀ s, isK s = true → okIR s = true := by decide

theorem I_right {s y q'} (hk : isK s = true) (hM : M 8 s = some (y, true, q')) : isRu y = true := by
  have := IR_chk s hk; simp only [okIR, hM] at this; exact this

def okIB (s : Fin 12) : Bool := match M 8 s with | some (_, false, _) => false | _ => true
theorem IB_chk : ∀ s : Fin 12, (s = 8 ∨ s = 10) → okIB s = true := by decide

theorem I_border {s y q'} (hs : s = 8 ∨ s = 10) (hM : M 8 s = some (y, false, q')) : False := by
  have := IB_chk s hs; simp only [okIB, hM] at this; exact Bool.false_ne_true this

def okRt (q : Fin 16) (s : Fin 12) : Bool := match M q s with | some (_, true, q') => q' == 8 || q' == 12 | _ => true
theorem Rt_chk : ∀ q s, inZone q s = true → (q = 9 ∨ q = 8 ∨ q = 12) → okRt q s = true := by decide

theorem right_JIM {q s y q'} (hz : inZone q s = true) (hq : q = 9 ∨ q = 8 ∨ q = 12) (hM : M q s = some (y, true, q')) :
    q' = 8 ∨ q' = 12 := by
  have := Rt_chk q s hz hq; simp only [okRt, hM] at this; simpa using this

def okMC (s : Fin 12) : Bool := match M 12 s with | some (y, _, _) => rk y != rk s | none => true
theorem MC_chk : ∀ s, isCJ s = true → okMC s = true := by decide

theorem M_cj {s y d q'} (hs : isCJ s = true) (hM : M 12 s = some (y, d, q')) : rk y ≠ rk s := by
  have := MC_chk s hs; simp only [okMC, hM] at this; simpa using this

theorem I_cj : ∀ s, isCJ s = true → M 8 s = some (s, false, 9) := by decide
theorem J_ru : ∀ s, isRu s = true → s ≠ 8 → M 9 s = some (s, false, 9) := by decide
theorem J_nr : ∀ s, isK s = true → isRu s = false → s = 0 ∨ isCJ s = true := by decide
theorem J_cj : ∀ s, isCJ s = true → M 9 s = some (s, false, 9) := by decide

def okH (q : Fin 16) : Bool := match M q 8 with | some (y, _, _) => !(y == 10) || q == 12 | none => true
theorem H_chk : ∀ q, okH q = true := by decide

theorem hashMark {q y d q'} (hM : M q 8 = some (y, d, q')) (hy : y = 10) : q = 12 := by
  have := H_chk q; simp only [okH, hM] at this; subst hy; simpa using this

theorem rk_cj {s : Fin 12} (h : rk s = 0) : isCJ s = true := by
  unfold rk at h; split at h
  · omega
  · split at h
    · assumption
    · omega
theorem rk_ru {s : Fin 12} (h : rk s = 2) : isRu s = true := by
  unfold rk at h; split at h
  · assumption
  · split at h <;> omega
theorem rk_of_ru {s : Fin 12} (h : isRu s = true) : rk s = 2 := by simp [rk, h]
end M16x12Left
