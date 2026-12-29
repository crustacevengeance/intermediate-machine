import IntermediateMachine.M16x12.NoMarkLeft
/-! The head cannot stay bounded on the right for ever. -/

namespace M16x12.F
open IntermediateMachine
variable {q : ℕ → Fin 16} {h : ℕ → ℤ} {t : ℕ → ℤ → Fin 12} {p : ℤ}

theorem broom {n0 n1 : ℕ} {b : ℤ} (T : SweepInfo q h t p n0 n1 b) (hB : ∀ j, n0 ≤ j → j ≤ n1 → h j ≤ b) (hC : Ctg (t n0) p) :
    ((∃ x, x < p ∧ t n0 x = 8 ∧ eqv (t n1 x) 6 ∧ ∀ y, y < p → y ≠ x → eqv (t n1 y) (t n0 y)) ∨
      (∃ (x : ℤ) (T1 : ℤ → Fin 12), x < p ∧ t n0 x = 0 ∧ t n0 (x - 1) = 0 ∧ t n1 x = 11 ∧ t n1 (x - 1) = 8 ∧ (∀ y, y < x - 1 → t n1 y = 0) ∧ (∀ y, x < y → y < p → eqv (T1 y) (t n0 y) ∧ ((T1 y = 7 ∧ t n1 y = 8) ∨ (T1 y = 11 ∧ t n1 y = 11))) ∧
        (∀ y, y < p → eqv (T1 y) (t n0 y)) ∧ (∀ (a : ℤ) (D : ℕ), a + D = p → total isg T1 a D ≤ total isg (t n0) a D + 5 * (b + 1 - p).toNat) ∧ ∀ y, y < p → t n1 y ≠ 7)) ∧
    ((∀ x, x < p → t n0 x ≠ 7) → ∀ x, x < p → t n1 x ≠ 7) := by
  have p10 := T.g.ov n0 T.h0
  constructor
  · obtain ⟨m, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10⟩ := phase1 T hB
    have F := flip T.g.p_ m3 m4 m5 m7
    have fin : ∀ m', m < m' → (∀ j, m ≤ j → j ≤ m' → q j ≠ 14) → m' ≤ n1 := fun m' _ k2 => by
      by_cases k : m' ≤ n1
      · exact k
      · exact absurd T.h1.1 (k2 n1 (by omega) (by omega))
    have wq : ∀ s, gs s → eqv (wM s) s := fun s hs => by
      rcases hs with rfl | rfl
      · exact .inr ⟨.inl rfl, .inr rfl⟩
      · exact .inl rfl
    rcases m6 with x0 | x8
    · right
      have z0 : t n0 (h m - 1) = 0 := by
        rcases m8 (h m - 1) (by omega) with k | ⟨k, _⟩
        · rw [← k]; exact x0
        · rw [x0] at k; exact absurd k (by decide)
      have z1 : ∀ y, y < h m - 1 → t n0 y = 0 := fun y hy => hC _ _ hy (by omega) z0
      have z2 : ∀ y, y < h m - 1 → t m y = 0 := fun y hy => by
        rcases m8 y (by omega) with k | ⟨_, k⟩
        · rw [k]; exact z1 y hy
        · rw [z1 y hy] at k; exact absurd k (by decide)
      obtain ⟨m', a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := F.2 x0 (z2 _ (by omega))
      have e1 := fin m' a1 a9
      have mid : ∀ y, h m ≤ y → y < p → (t m y = 7 ∧ t m' y = 8) ∨ (t m y = 11 ∧ t m' y = 11) := fun y y1 y2 => by
        rw [a7 y y1 y2]
        rcases m7 y y1 y2 with k | k <;> rw [k]
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨rfl, rfl⟩
      have cases4 : ∀ y, y < p → t m' y = 0 ∨ t m' y = 6 ∨ t m' y = 8 ∨ t m' y = 11 := fun y hy => by
        rcases (show y < h m - 2 ∨ y = h m - 2 ∨ y = h m - 1 ∨ h m ≤ y by omega) with k | k | k | k
        · left; rw [a8 y (.inl k)]; exact z2 y (by omega)
        · rw [k, a6]; exact .inr (.inr (.inl rfl))
        · rw [k, a5]; exact .inr (.inr (.inr rfl))
        · rcases mid y k hy with r | r <;> rw [r.2]
          · exact .inr (.inr (.inl rfl))
          · exact .inr (.inr (.inr rfl))
      have ctg' : Ctg (t m') p := fun u v uv up u0 => by
        rcases (show u < h m - 2 ∨ u = h m - 2 ∨ u = h m - 1 ∨ h m ≤ u by omega) with k | k | k | k
        · rw [a8 v (.inl (by omega))]; exact z2 v (by omega)
        · rw [k, a6] at u0; exact absurd u0 (by decide)
        · rw [k, a5] at u0; exact absurd u0 (by decide)
        · rcases mid u k up with r | r <;> rw [r.2] at u0 <;> exact absurd u0 (by decide)
      have G := left3 T (m := m') (by omega) e1 a4 (fun hz => by omega) (fun y hy => by
        rcases cases4 y hy with k | k | k | k <;> rw [k]
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inr (.inl rfl)))
        · exact .inr (.inr (.inr (.inr rfl))))
      have eq0 : ∀ {u v : Fin 12}, eqv u v → (v = 0 ∨ v = 8 ∨ v = 11) → u = v := fun {u v} h1 h2 => by
        rcases h1 with k | ⟨_, k⟩
        · exact k
        · exfalso; rcases h2 with rfl | rfl | rfl <;> exact absurd k (by decide)
      refine ⟨h m - 1, t m, by omega, z0, z1 _ (by omega), ?_, ?_, fun y hy => ?_, fun y y1 y2 => ⟨m8 y y2, ?_⟩, m8, m10, ngFin T (by omega) e1 a3 (.inr ⟨a2, a4⟩) cases4 ctg'⟩
      · have := G (h m - 1) (by omega); rw [a5] at this; exact eq0 this (.inr (.inr rfl))
      · have := G (h m - 1 - 1) (by omega); rw [show h m - 1 - 1 = h m - 2 by omega, a6] at this; rw [show h m - 1 - 1 = h m - 2 by omega]; exact eq0 this (.inr (.inl rfl))
      · have := G y (by omega); rw [a8 y (.inl (by omega)), z2 y (by omega)] at this; exact eq0 this (.inl rfl)
      · rcases mid y (by omega) y2 with ⟨k1, k2⟩ | ⟨k1, k2⟩
        · left; refine ⟨k1, ?_⟩; have := G y y2; rw [k2] at this; exact eq0 this (.inr (.inl rfl))
        · right; refine ⟨k1, ?_⟩; have := G y y2; rw [k2] at this; exact eq0 this (.inr (.inr rfl))
    · left
      obtain ⟨m', a1, a2, a3, a4, a5, a7, a8, a9⟩ := F.1 x8
      have e1 := fin m' a1 a9
      have rm : ∀ y, y < p → y ≠ h m - 1 → eqv (t m' y) (t n0 y) := fun y y1 y2 => by
        by_cases k : h m ≤ y
        · rw [a7 y k y1]; exact eqv_trans (wq _ (m7 y k y1)) (m8 y y1)
        · rw [a8 y (.inl (by omega))]; exact m8 y y1
      have G := left3 T (m := m') (by omega) e1 a4 (fun _ => a2) (fun y hy => by
        by_cases k : y = h m - 1
        · rw [k, a5]; exact .inr (.inl rfl)
        · exact eqv_cl (rm y hy k) (T.hl y hy))
      refine ⟨h m - 1, by omega, ?_, by have := G (h m - 1) (by omega); rwa [a5] at this, fun y y1 y2 => eqv_trans (G y y1) (rm y y1 y2)⟩
      rcases m8 (h m - 1) (by omega) with k | ⟨k, _⟩
      · rw [← k]; exact x8
      · rw [x8] at k; exact absurd k (by decide)
  · intro hN
    obtain ⟨y, mv, e, ht, hh⟩ := T.g.p_ n0
    rw [T.h0.1, T.h0.2] at e
    obtain ⟨rfl, rfl, e3⟩ : (8 : Fin 12) = y ∧ true = mv ∧ 0 = q (n0 + 1) := by have := Option.some.inj e; simpa only [Prod.mk.injEq] using this
    rw [ite_eq_left rfl, p10] at hh
    rw [p10] at ht
    have tz : ∀ x, x < p → t (n0 + 1) x = t n0 x := fun x hx => by rw [ht, ite_eq_right (by omega)]
    refine ngFin T (m := n0 + 1) (by omega) T.hn hh (.inl ⟨e3.symm, by rw [ht, ite_eq_left rfl]⟩) (fun x hx => ?_) (fun u v uv up u0 => ?_)
    · rw [tz x hx]
      rcases T.hl x hx with k | k | k | k | k
      · exact .inl k
      · exact .inr (.inl k)
      · exact absurd k (hN x hx)
      · exact .inr (.inr (.inl k))
      · exact .inr (.inr (.inr k))
    · rw [tz u up] at u0; rw [tz v (by omega)]; exact hC u v uv up u0

def isi (s : Fin 12) : ℕ := if s = 8 then 1 else 0
def isc (s : Fin 12) : ℕ := if s = 6 ∨ s = 7 ∨ s = 8 then 1 else 0
theorem total2 {φ ψ : Fin 12 → ℕ} {T1 T0 : ℤ → Fin 12} {a : ℤ} : ∀ d : ℕ, (∀ x, a ≤ x → x < a + d → φ (T1 x) = ψ (T0 x)) → total φ T1 a d = total ψ T0 a d
  | 0, _ => rfl
  | d + 1, h => by
    show total φ T1 a d + φ (T1 (a + d)) = total ψ T0 a d + ψ (T0 (a + d))
    rw [total2 d (fun x h1 h2 => h x h1 (by omega)), h (a + d) (by omega) (by omega)]
theorem total0 {φ : Fin 12 → ℕ} {T : ℤ → Fin 12} {a : ℤ} : ∀ d : ℕ, (∀ x, a ≤ x → x < a + d → φ (T x) = 0) → total φ T a d = 0
  | 0, _ => rfl
  | d + 1, h => by
    show total φ T a d + φ (T (a + d)) = 0
    rw [total0 d (fun x h1 h2 => h x h1 (by omega)), h (a + d) (by omega) (by omega)]
theorem total_add {φ : Fin 12 → ℕ} {T : ℤ → Fin 12} {a : ℤ} (k : ℕ) : ∀ d : ℕ, total φ T a (k + d) = total φ T a k + total φ T (a + k) d
  | 0 => rfl
  | d + 1 => by
    show total φ T a (k + d) + φ (T (a + (k + d : ℕ))) = total φ T a k + (total φ T (a + k) d + φ (T (a + k + d)))
    rw [total_add k d, show a + ((k + d : ℕ) : ℤ) = a + k + d by omega]; omega
def windowTotal (φ : Fin 12 → ℕ) (T : ℤ → Fin 12) (p a : ℤ) : ℕ := total φ T a (p - a).toNat
theorem windowTotal_low {φ : Fin 12 → ℕ} (h0 : φ 0 = 0) {T : ℤ → Fin 12} {a a' : ℤ} (h1 : a' ≤ a) (h2 : a ≤ p) (hT : ∀ x, x < a → T x = 0) : windowTotal φ T p a' = windowTotal φ T p a := by
  unfold windowTotal
  rw [show (p - a').toNat = (a - a').toNat + (p - a).toNat by omega, total_add, total0 _ (fun x x1 x2 => by rw [hT x (by omega)]; exact h0), show a' + ((a - a').toNat : ℤ) = a by omega]; omega

structure Glob (q : ℕ → Fin 16) (h : ℕ → ℤ) (t : ℕ → ℤ → Fin 12) (p : ℤ) (N0 : ℕ) (b : ℤ) : Prop where
  g : Bd q h t p
  pb : p < b
  hB : ∀ j, N0 ≤ j → h j ≤ b
  hl : ∀ n, N0 ≤ n → Ov q h t n → ∀ x, x < p → clp (t n x)
  pur : ∀ n, N0 ≤ n → Ov q h t n → ∀ x, p < x → pur3 (t n x)
  sup : ∀ n, N0 ≤ n → Ov q h t n → ∀ x, b < x → t n x = 0
theorem Glob.next {N0 : ℕ} {b : ℤ} (G : Glob q h t p N0 b) {n0 : ℕ} (h0 : N0 ≤ n0) (o : Ov q h t n0) : ∃ n1, SweepInfo q h t p n0 n1 b := by
  obtain ⟨n, n1, n2⟩ := G.g.next n0
  obtain ⟨n1, a1, a2, a3⟩ := least (P := Ov q h t) (n0 + 1) ⟨n, by omega, n2⟩
  exact ⟨n1, G.g, o, G.hl n0 h0 o, by omega, a2, fun m m1 m2 => a3 m (by omega) m2, G.pur n0 h0 o, G.sup n0 h0 o, G.pb⟩

theorem ctg_following {n0 n1 : ℕ} {b : ℤ} (T : SweepInfo q h t p n0 n1 b) (hB : ∀ j, n0 ≤ j → j ≤ n1 → h j ≤ b) (hC : Ctg (t n0) p) : Ctg (t n1) p := by
  have ez : ∀ {u v : Fin 12}, eqv u v → (u = 0 ↔ v = 0) := fun {u v} h1 => by
    rcases h1 with rfl | ⟨k1, k2⟩
    · exact Iff.rfl
    · constructor
      · intro z; rw [z] at k1; exact absurd k1 (by decide)
      · intro z; rw [z] at k2; exact absurd k2 (by decide)
  intro u v uv up u0
  rcases (broom T hB hC).1 with ⟨x, x1, x2, x3, x4⟩ | ⟨x, T1, x1, x2, x3, x4, x5, x6, x7, _⟩
  · have hu : u ≠ x := fun k => by rw [k] at u0; have := (ez x3).1 u0; exact absurd this (by decide)
    have z := (ez (x4 u up hu)).1 u0
    have z2 := hC u v uv up z
    have hv : v ≠ x := fun k => by rw [k, x2] at z2; exact absurd z2 (by decide)
    exact (ez (x4 v (by omega) hv)).2 z2
  · rcases (show u < x - 1 ∨ u = x - 1 ∨ u = x ∨ x < u by omega) with k | k | k | k
    · exact x6 v (by omega)
    · rw [k, x5] at u0; exact absurd u0 (by decide)
    · rw [k, x4] at u0; exact absurd u0 (by decide)
    · rcases (x7 u k up).2 with r | r <;> rw [r.2] at u0 <;> exact absurd u0 (by decide)

theorem eqv_isi : ∀ a b : Fin 12, eqb a b = true → isi a = isi b ∧ isc a = isc b := by decide +kernel
theorem eqv_eqb {a b : Fin 12} (h : eqv a b) : eqb a b = true := by
  rcases h with rfl | ⟨h1 | h1, h2 | h2⟩
  · revert a; decide +kernel
  all_goals (rw [h1, h2]; rfl)
theorem isc7 : ∀ s : Fin 12, eqb 7 s = true → isc s = 1 := by decide +kernel
theorem isc11 : ∀ s : Fin 12, eqb 11 s = true → isc s = 0 := by decide +kernel

theorem counting {n0 n1 : ℕ} {b : ℤ} (T : SweepInfo q h t p n0 n1 b) (hB : ∀ j, n0 ≤ j → j ≤ n1 → h j ≤ b) (hC : Ctg (t n0) p) {a : ℤ} (ha : a ≤ p) (hv : ∀ x, x < a → t n0 x = 0) :
    (∀ x, x < a → t n1 x = 0) ∧ windowTotal isc (t n1) p a = windowTotal isc (t n0) p a ∧ windowTotal isi (t n1) p a + 1 = windowTotal isi (t n0) p a ∨
    ∃ a', a' ≤ p ∧ (∀ x, x < a' → t n1 x = 0) ∧ windowTotal isc (t n1) p a' = windowTotal isc (t n0) p a + 1 ∧ (∀ y, y < p → t n1 y ≠ 7) ∧ ((∀ x, x < p → t n0 x ≠ 7) → windowTotal isc (t n0) p a ≤ 5 * (b + 1 - p).toNat) := by
  rcases (broom T hB hC).1 with ⟨x, x1, x2, x3, x4⟩ | ⟨x, T1, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10⟩
  · left
    have hx : a ≤ x := by
      by_cases k : a ≤ x
      · exact k
      · rw [hv x (by omega)] at x2; exact absurd x2 (by decide)
    have up1 := total_upd (φ := isi) (t := t n0) (t' := fun z => if z = x then 6 else t n0 z) (x := x) (y := 6) (fun z => rfl) (a := a) (p - a).toNat hx (by omega)
    have up2 := total_upd (φ := isc) (t := t n0) (t' := fun z => if z = x then 6 else t n0 z) (x := x) (y := 6) (fun z => rfl) (a := a) (p - a).toNat hx (by omega)
    have lw : ∀ y, y < p → eqb (t n1 y) (if y = x then 6 else t n0 y) = true := fun y hy => by
      by_cases k : y = x
      · rw [ite_eq_left k, k]; exact eqv_eqb x3
      · rw [ite_eq_right k]; exact eqv_eqb (x4 y hy k)
    have s1 : total isi (t n1) a (p - a).toNat = total isi (fun z => if z = x then 6 else t n0 z) a (p - a).toNat := total2 _ (fun y y1 y2 => (eqv_isi _ _ (lw y (by omega))).1)
    have s2 : total isc (t n1) a (p - a).toNat = total isc (fun z => if z = x then 6 else t n0 z) a (p - a).toNat := total2 _ (fun y y1 y2 => (eqv_isi _ _ (lw y (by omega))).2)
    rw [x2] at up1 up2
    have c1 : isi 8 = 1 := rfl
    have c2 : isi 6 = 0 := rfl
    have c3 : isc 8 = 1 := rfl
    have c4 : isc 6 = 1 := rfl
    refine ⟨fun y hy => ?_, by unfold windowTotal; omega, by unfold windowTotal; omega⟩
    rcases x4 y (by omega) (by omega) with k | ⟨_, k⟩
    · rw [k]; exact hv y hy
    · rw [hv y hy] at k; exact absurd k (by decide)
  · right
    refine ⟨min a (x - 1), by omega, fun y hy => x6 y (by omega), ?_, x10, fun hN => ?_⟩
    · rw [← windowTotal_low (φ := isc) (T := t n0) (a' := min a (x - 1)) rfl (by omega) ha hv]
      have up := total_upd (φ := isc) (t := t n0) (t' := fun z => if z = x - 1 then 8 else t n0 z) (x := x - 1) (y := 8) (fun z => rfl) (a := min a (x - 1)) (p - min a (x - 1)).toNat (by omega) (by omega)
      have s : total isc (t n1) (min a (x - 1)) (p - min a (x - 1)).toNat = total isc (fun z => if z = x - 1 then 8 else t n0 z) (min a (x - 1)) (p - min a (x - 1)).toNat := total2 _ (fun y y1 y2 => by
        rcases (show y < x - 1 ∨ y = x - 1 ∨ y = x ∨ x < y by omega) with k | k | k | k
        · rw [ite_eq_right (by omega), x6 y k, hC x y (by omega) x1 x2]
        · rw [ite_eq_left k, k, x5]
        · rw [ite_eq_right (by omega), k, x4, x2]; rfl
        · rw [ite_eq_right (by omega)]
          obtain ⟨r1, r2 | r2⟩ := x7 y k (by omega)
          · rw [r2.1] at r1; rw [r2.2, isc7 _ (eqv_eqb r1)]; rfl
          · rw [r2.1] at r1; rw [r2.2, isc11 _ (eqv_eqb r1)]; rfl)
      rw [x3] at up
      have c1 : isc 8 = 1 := rfl
      have c2 : isc 0 = 0 := rfl
      unfold windowTotal; omega
    · have s : total isg T1 a (p - a).toNat = total isc (t n0) a (p - a).toNat := total2 _ (fun y y1 y2 => by
        rcases (show y ≤ x ∨ x < y by omega) with k | k
        · have z : t n0 y = 0 := by
            by_cases kx : y = x
            · rw [kx]; exact x2
            · exact hC x y (by omega) x1 x2
          have e := x8 y (by omega)
          rw [z] at e ⊢
          rcases e with e | ⟨_, e⟩
          · rw [e]; rfl
          · exact absurd e (by decide)
        · obtain ⟨r1, r2 | r2⟩ := x7 y k (by omega)
          · rw [r2.1] at r1 ⊢; rw [isc7 _ (eqv_eqb r1)]; rfl
          · rw [r2.1] at r1 ⊢; rw [isc11 _ (eqv_eqb r1)]; rfl)
      have z : total isg (t n0) a (p - a).toNat = 0 := total0 _ (fun y y1 y2 => by unfold isg; rw [ite_eq_right (hN y (by omega))])
      have := x9 a (p - a).toNat (by omega)
      unfold windowTotal; omega

theorem desc {N0 : ℕ} {b : ℤ} (G : Glob q h t p N0 b) : ∀ (u i n0 : ℕ) (a : ℤ), N0 ≤ n0 → Ov q h t n0 → Ctg (t n0) p → (∀ x, x < p → t n0 x ≠ 7) → a ≤ p → (∀ x, x < a → t n0 x = 0) →
    5 * (b + 1 - p).toNat + 1 - windowTotal isc (t n0) p a = u → windowTotal isi (t n0) p a = i → False := by
  intro u
  induction u with
  | zero =>
    intro i
    induction i with
    | zero =>
      intro n0 a h0 o hC hN ha hv hu hi
      obtain ⟨n1, T⟩ := G.next h0 o
      rcases counting T (fun j j1 _ => G.hB j (by omega)) hC ha hv with ⟨_, _, c⟩ | ⟨_, _, _, _, _, c⟩
      · omega
      · have := c hN; omega
    | succ i ih =>
      intro n0 a h0 o hC hN ha hv hu hi
      obtain ⟨n1, T⟩ := G.next h0 o
      have hB : ∀ j, n0 ≤ j → j ≤ n1 → h j ≤ b := fun j j1 _ => G.hB j (by omega)
      rcases counting T hB hC ha hv with ⟨c1, c2, c3⟩ | ⟨_, _, _, _, _, c⟩
      · exact ih n1 a (by have := T.hn; omega) T.h1 (ctg_following T hB hC) ((broom T hB hC).2 hN) ha c1 (by omega) (by omega)
      · have := c hN; omega
  | succ u ihu =>
    intro i
    induction i with
    | zero =>
      intro n0 a h0 o hC hN ha hv hu hi
      obtain ⟨n1, T⟩ := G.next h0 o
      have hB : ∀ j, n0 ≤ j → j ≤ n1 → h j ≤ b := fun j j1 _ => G.hB j (by omega)
      rcases counting T hB hC ha hv with ⟨_, _, c⟩ | ⟨a', a1, a2, a3, a4, _⟩
      · omega
      · exact ihu _ n1 a' (by have := T.hn; omega) T.h1 (ctg_following T hB hC) a4 a1 a2 (by omega) rfl
    | succ i ih =>
      intro n0 a h0 o hC hN ha hv hu hi
      obtain ⟨n1, T⟩ := G.next h0 o
      have hB : ∀ j, n0 ≤ j → j ≤ n1 → h j ≤ b := fun j j1 _ => G.hB j (by omega)
      rcases counting T hB hC ha hv with ⟨c1, c2, c3⟩ | ⟨a', a1, a2, a3, a4, _⟩
      · exact ih n1 a (by have := T.hn; omega) T.h1 (ctg_following T hB hC) ((broom T hB hC).2 hN) ha c1 (by omega) (by omega)
      · exact ihu _ n1 a' (by have := T.hn; omega) T.h1 (ctg_following T hB hC) a4 a1 a2 (by omega) rfl

theorem bounded_contra {N0 : ℕ} {b : ℤ} (G : Glob q h t p N0 b) : ∀ (i n0 : ℕ) (a : ℤ), N0 ≤ n0 → Ov q h t n0 → Ctg (t n0) p → a ≤ p → (∀ x, x < a → t n0 x = 0) → windowTotal isi (t n0) p a = i → False := by
  intro i
  induction i with
  | zero =>
    intro n0 a h0 o hC ha hv hi
    obtain ⟨n1, T⟩ := G.next h0 o
    have hB : ∀ j, n0 ≤ j → j ≤ n1 → h j ≤ b := fun j j1 _ => G.hB j (by omega)
    rcases counting T hB hC ha hv with ⟨_, _, c⟩ | ⟨a', a1, a2, a3, a4, _⟩
    · omega
    · exact desc G _ _ n1 a' (by have := T.hn; omega) T.h1 (ctg_following T hB hC) a4 a1 a2 rfl rfl
  | succ i ih =>
    intro n0 a h0 o hC ha hv hi
    obtain ⟨n1, T⟩ := G.next h0 o
    have hB : ∀ j, n0 ≤ j → j ≤ n1 → h j ≤ b := fun j j1 _ => G.hB j (by omega)
    rcases counting T hB hC ha hv with ⟨c1, c2, c3⟩ | ⟨a', a1, a2, a3, a4, _⟩
    · exact ih n1 a (by have := T.hn; omega) T.h1 (ctg_following T hB hC) ha c1 (by omega)
    · exact desc G _ _ n1 a' (by have := T.hn; omega) T.h1 (ctg_following T hB hC) a4 a1 a2 rfl rfl
end M16x12.F
