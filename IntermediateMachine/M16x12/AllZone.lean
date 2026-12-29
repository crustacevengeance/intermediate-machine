import IntermediateMachine.M16x12.AllFacts
/-! Zone lemma for this case. -/

namespace M16x12All
open M16x12Left
open M16x12Digit hiding seg

structure Ctx (q : Nat → Fin 16) (h : Nat → Int) (τ : Nat → Int → Fin 12) (lam : Int) (T : Nat) : Prop where
  R : Run q h τ
  hC : HC q h τ
  hI : ∀ n, InvG lam (q n) (τ n) (h n)
  hT : ∀ n, T ≤ n → ∀ x, lam ≤ x → x < 0 → rkD (τ n x) = rkD (τ T x)
  hlam : lam ≤ 0

def Esc (h : Nat → Int) (a : Int) : Prop := ∃ Ta, ∀ n, Ta ≤ n → h n = a → h (n + 1) = a - 1 → False

section
variable {q : Nat → Fin 16} {h : Nat → Int} {τ : Nat → Int → Fin 12} {lam : Int} {T : Nat}

theorem Ctx.zone (C : Ctx q h τ lam T) (n : Nat) (hn : h n < 0) : inZoneG (q n) (τ n (h n)) = true :=
  zone_of_StG ((C.hI n).2 hn) hn (fun e => ⟨fun e3 => C.hC n e hn (.inl e3), fun e4 => C.hC n e hn (.inr e4)⟩)

theorem Ctx.unch (C : Ctx q h τ lam T) {n : Nat} {x : Int} (hx : x ≠ h n) : τ (n + 1) x = τ n x := by
  obtain ⟨_, _, _, hτ, _⟩ := C.R n; rw [hτ, upd_ne _ _ hx]

theorem Ctx.ru (C : Ctx q h τ lam T) {n x} (hn : T ≤ n) (h1 : lam ≤ x) (h2 : x < 0) (h3 : rkD (τ T x) = 2) :
    isRu (τ n x) = true := rkD_ru (by rw [C.hT n hn x h1 h2]; exact h3)

theorem Ctx.dg (C : Ctx q h τ lam T) {n x} (hn : T ≤ n) (h1 : lam ≤ x) (h2 : x < 0) (h3 : isDg (τ T x) = true) :
    isDg (τ n x) = true := rkD_dg (by rw [C.hT n hn x h1 h2]; exact rkD_of_dg _ h3)

theorem Ctx.left_dg (C : Ctx q h τ lam T) {n : Nat} {a : Int} (ha : a < 0) (e : h n = a) (hd : isDg (τ n a) = true)
    (e2 : h (n + 1) = a - 1) : q (n + 1) = 9 := by
  have z := C.zone n (by omega)
  obtain ⟨y, d, hM, _, hh⟩ := C.R n
  rw [e] at hM z
  cases d with
  | true => simp at hh; omega
  | false =>
    have hl := left_statesG z hM
    have : q n = 11 ∨ q n = 6 ∨ q n = 9 ∨ q n = 8 ∨ q n = 1 ∨ q n = 12 := by
      rcases inZoneG_q _ _ z with e | e | e | e | e | e <;> simp [e]
    rcases this with e1 | e1 | e1 | e1 | e1 | e1
    · rcases dg_read _ _ hd (.inl e1) with n1 | ⟨n1, _⟩
      · rw [n1] at hM; cases hM
      · omega
    · rcases dg_read _ _ hd (.inr (.inl e1)) with n1 | ⟨n1, _⟩
      · rw [n1] at hM; cases hM
      · omega
    · rcases dg_read _ _ hd (.inr (.inr (.inl e1))) with n1 | ⟨_, n1⟩
      · rw [n1] at hM; cases hM
      · rw [n1] at hM; simp only [Option.some.injEq, Prod.mk.injEq] at hM; exact hM.2.2.symm
    · rcases dg_read _ _ hd (.inr (.inr (.inr e1))) with n1 | ⟨n1, _⟩
      · rw [n1] at hM; cases hM
      · omega
    · exfalso
      have z' : isGS (τ n a) = true := inZoneG_B _ (e1 ▸ z)
      rw [GS_not_dg _ z'] at hd; cases hd
    · rw [e1, M_dg _ hd] at hM; simp at hM

theorem Ctx.walk (C : Ctx q h τ lam T) {T2 t : Nat} {p L0 : Int} (ht : T2 ≤ t) (hq : q t = 9) (hp : h t = p)
    (hru : ∀ n, T2 ≤ n → ∀ x, L0 ≤ x → x ≤ p → isRu (τ n x) = true)
    (hfix : ∀ n, T2 ≤ n → ∀ x, L0 ≤ x → x ≤ p → τ n x = 8 → τ (n + 1) x = 8) :
    ∀ j : Nat, (j : Int) ≤ p - L0 + 1 → q (t + j) = 9 ∧ h (t + j) = p - j := by
  intro j
  induction j with
  | zero => intro _; exact ⟨hq, by simp [hp]⟩
  | succ j ih =>
    intro hj
    obtain ⟨iq, ih2⟩ := ih (by omega)
    have ru := hru (t + j) (by omega) (h (t + j)) (by omega) (by omega)
    obtain ⟨y, d, hM, hτ, hh⟩ := C.R (t + j)
    rw [iq] at hM
    by_cases e : τ (t + j) (h (t + j)) = 8
    · exfalso
      rw [e, M_9_8] at hM
      simp only [Option.some.injEq, Prod.mk.injEq] at hM
      obtain ⟨rfl, rfl, _⟩ := hM
      have := hfix _ (by omega) _ (by omega) (by omega) e
      rw [hτ, upd_eq] at this; exact absurd this (by decide)
    · rw [J_ru _ ru e] at hM
      simp only [Option.some.injEq, Prod.mk.injEq] at hM
      obtain ⟨_, rfl, hq1⟩ := hM
      simp only [Bool.false_eq_true, ite_false] at hh
      refine ⟨hq1.symm, ?_⟩
      rw [show t + (j + 1) = t + j + 1 by omega, hh, ih2]; omega

theorem Ctx.trap (C : Ctx q h τ lam T) {γ : Int} (g1 : lam ≤ γ) (g2 : γ < 0) (g0 : rkD (τ T γ) = 0) {t0 : Nat} (ht : T ≤ t0)
    (hh0 : h t0 = γ - 1) : ∀ i, h (t0 + i) < γ ∨ (h (t0 + i) = γ ∧ q (t0 + i) = 8) := by
  have Fcj : ∀ k, T ≤ k → isCJ (τ k γ) = true := fun k hk => rkD_cj (by rw [C.hT k hk γ g1 g2, g0])
  have F0 : ∀ k, T ≤ k → rkD (τ k γ) = 0 := fun k hk => by rw [C.hT k hk γ g1 g2, g0]
  have nru : ∀ k, T ≤ k → isRu (τ k γ) = false := fun k hk => by
    cases e : isRu (τ k γ)
    · rfl
    · have := rkD_of_ru e; rw [F0 k hk] at this; cases this
  intro i
  induction i with
  | zero => exact .inl (by rw [Nat.add_zero, hh0]; omega)
  | succ i ih =>
    rw [← Nat.add_assoc]
    generalize hk' : t0 + i = k at ih
    have kT : T ≤ k := by omega
    obtain ⟨y, d, hM, hτ, hh'⟩ := C.R k
    rcases ih with lt | ⟨eqγ, qI⟩
    · by_cases e1 : h k < γ - 1
      · left; rw [hh']; cases d <;> simp <;> omega
      · have e2 : h k = γ - 1 := by omega
        cases d with
        | false => left; rw [hh']; simp; omega
        | true =>
          simp only [ite_true] at hh'
          have st := (C.hI k).2 (by omega)
          have z := C.zone k (by omega)
          have nrk := nru k kT
          have eγ : γ = h k + 1 := by omega
          rcases st with ⟨hq, sg⟩ | ⟨hq, sg⟩ | ⟨hq, sg⟩ | ⟨hq, _⟩ | ⟨hq, _⟩
          · exfalso; have := sg γ (by omega) g2
            rw [GS_ruD _ this] at nrk; cases nrk
          · exfalso; have := sg γ (by omega) g2
            rw [GS_ruD _ this] at nrk; cases nrk
          · exfalso; have := sg γ (by omega) g2
            exact GH_rk0 _ this (F0 k kT)
          all_goals
            rcases right_JIMG z (by first | exact (hq.elim .inl (fun e => .inr (.inl e))) | exact .inr (.inr hq)) hM with e | e
            · right; exact ⟨by rw [hh']; omega, e⟩
            · exfalso
              obtain ⟨y', d', hM', hτ', _⟩ := C.R (k + 1)
              rw [e, hh', ← eγ, M_cjD _ (Fcj (k + 1) (by omega))] at hM'
              simp only [Option.some.injEq, Prod.mk.injEq] at hM'
              obtain ⟨rfl, _, _⟩ := hM'
              have u := F0 (k + 1 + 1) (by omega)
              rw [hτ', hh', ← eγ, upd_eq] at u
              exact absurd u (by decide)
    · rw [qI, eqγ, I_cj _ (Fcj k kT)] at hM
      simp only [Option.some.injEq, Prod.mk.injEq] at hM
      obtain ⟨_, rfl, _⟩ := hM
      left; rw [hh']; simp; omega

theorem Ctx.noNewI (C : Ctx q h τ lam T) {T0 : Nat} {L a : Int} (ha : a ≤ 0)
    (hI : ∀ n, T0 ≤ n → q n = 8 → L ≤ h n → h n < a → False) :
    ∀ n, T0 ≤ n → ∀ x, L ≤ x → x < a → τ (n + 1) x = 8 → τ n x ≠ 8 → False := by
  intro n hn x h1 h2 b a'
  have ex : x = h n := Classical.byContradiction fun e => a' (by rw [← C.unch e]; exact b)
  obtain ⟨y, d, hM, hτ, _⟩ := C.R n
  rw [hτ, ← ex, upd_eq] at b
  have z := C.zone n (by omega); rw [← ex] at z hM
  exact hI n hn (i_by_IG z hM b a') (by omega) (by omega)

theorem Ctx.ifreeze (C : Ctx q h τ lam T) {T0 : Nat} {L a : Int} (ha : a ≤ 0)
    (Hc : ∀ n, T0 ≤ n → ∀ x, L ≤ x → x < a → τ (n + 1) x = 8 → τ n x ≠ 8 → False) :
    ∃ T2, T0 ≤ T2 ∧ ∀ n, T2 ≤ n → ∀ x, L ≤ x → x < a → τ n x = 8 → τ (n + 1) x = 8 := by
  obtain ⟨T2, hT2, hiT⟩ := freeze (fun n x => if x < a then (if τ n x = 8 then 0 else 1) else 0) 1
    (fun n x => by split <;> (try split) <;> omega) T0 L
    (fun n x hn h1 h2 => by
      by_cases xa : x < a
      · simp only [xa, ite_true]
        by_cases a1 : τ n x = 8
        · simp [a1]
        · by_cases b : τ (n + 1) x = 8
          · exact absurd (Hc n hn x h1 xa b a1) id
          · simp [a1, b]
      · simp [xa])
  refine ⟨T2, hT2, fun n hn x h1 h2 e => ?_⟩
  have u := hiT n hn x h1 (by omega); have v := hiT (n + 1) (by omega) x h1 (by omega)
  simp only [h2, e, ite_true] at u v
  rw [← u] at v
  exact Classical.byContradiction fun hc => by simp [hc] at v

theorem Ctx.ZL (C : Ctx q h τ lam T) {a lo : Int} (hla : lam ≤ a) (ha0 : a < 0) (hda : isDg (τ T a) = true)
    (hlo : lo < a) (hzone : ∀ x, lo < x → x < a → isDg (τ T x) = false)
    (hlo' : (lam ≤ lo ∧ isDg (τ T lo) = true ∧ Esc h lo) ∨ lo = lam - 1) : Esc h a := by
  have dga : ∀ n, T ≤ n → isDg (τ n a) = true := fun n hn => C.dg hn hla ha0 hda
  have lo_ge : lam - 1 ≤ lo := by rcases hlo' with ⟨h1, _⟩ | e <;> omega
  have noI : ∀ n, T ≤ n → q n = 8 → h n < a → (∀ y, h n ≤ y → y < a → τ n y = 0 ∨ isRu (τ n y) = true) → False :=
    fun n hn hq hxa hc => sweep C.R _ n (h n) rfl hxa hq rfl hc (dga n hn)
  by_cases hall : ∀ x, lo < x → x < a → rkD (τ T x) = 2
  · have Fru : ∀ n, T ≤ n → ∀ x, lo < x → x < a → isRu (τ n x) = true :=
      fun n hn x h1 h2 => C.ru hn (by omega) (by omega) (hall x h1 h2)
    rcases hlo' with ⟨l1, l2, Tl, hTl⟩ | elo
    ·
      have noIz : ∀ n, T ≤ n → q n = 8 → lo + 1 ≤ h n → h n < a → False := fun n hn hq h1 h2 =>
        noI n hn hq h2 (fun y y1 y2 => .inr (Fru n hn y (by omega) y2))
      obtain ⟨T2, hT2, iFix⟩ := C.ifreeze (T0 := max T Tl) (L := lo + 1) (by omega)
        (C.noNewI (by omega) (fun n hn => noIz n (by omega)))
      refine ⟨T2, fun n hn e1 e2 => ?_⟩
      have q1 := C.left_dg ha0 e1 (dga n (by omega)) e2
      have W := C.walk (T2 := T2) (t := n + 1) (p := a - 1) (L0 := lo + 1) (by omega) q1 e2
        (fun m hm x h1 h2 => Fru m (by omega) x (by omega) (by omega))
        (fun m hm x h1 h2 => iFix m hm x h1 (by omega))
      obtain ⟨wq, wh⟩ := W (a - 1 - lo).toNat (by omega)
      have wh' : h (n + 1 + (a - 1 - lo).toNat) = lo := by rw [wh]; omega
      have dl := C.dg (n := n + 1 + (a - 1 - lo).toNat) (by omega) l1 (by omega) l2
      obtain ⟨y, d, hM, _, hh⟩ := C.R (n + 1 + (a - 1 - lo).toNat)
      rw [wq, wh'] at hM
      rcases dg_read 9 _ dl (.inr (.inr (.inl rfl))) with n1 | ⟨_, n1⟩
      · rw [n1] at hM; cases hM
      · rw [n1] at hM
        simp only [Option.some.injEq, Prod.mk.injEq] at hM
        obtain ⟨_, rfl, _⟩ := hM
        simp only [Bool.false_eq_true, ite_false, wh'] at hh
        exact hTl _ (by omega) wh' hh
    ·
      have bor : ∀ n, T ≤ n → ∀ y, y < a → τ n y = 0 ∨ isRu (τ n y) = true := by
        intro n hn y hy
        by_cases yl : lam ≤ y
        · exact .inr (Fru n hn y (by omega) hy)
        · obtain ⟨m, _, _, hb, hr⟩ := (C.hI n).1
          by_cases ym : y < m
          · exact .inl (hb y ym)
          · exact .inr (hr y (by omega) (by omega))
      have noIb : ∀ n, T ≤ n → q n = 8 → h n < a → False := fun n hn hq h2 =>
        noI n hn hq h2 (fun y _ y2 => bor n hn y y2)
      have noJb : ∀ n, T ≤ n → q n = 9 → h n < a → τ n (h n) = 0 → False := by
        intro n hn hq h2 e
        obtain ⟨y, d, hM, _, hh⟩ := C.R n
        rw [hq, e, M_9_0] at hM
        simp only [Option.some.injEq, Prod.mk.injEq] at hM
        obtain ⟨_, rfl, hq1⟩ := hM
        simp only [Bool.false_eq_true, ite_false] at hh
        exact noIb (n + 1) (by omega) hq1.symm (by omega)
      have noBl : ∀ n, T ≤ n → h n < a → τ n (h n) ≠ 0 := by
        intro n hn h2 e
        have st := (C.hI n).2 (by omega)
        have da := dga n hn
        rcases st with ⟨_, sg⟩ | ⟨_, sg⟩ | ⟨_, sg⟩ | ⟨hq, _⟩ | ⟨_, sg⟩
        · rw [GS_not_dg _ (sg a (by omega) ha0)] at da; cases da
        · rw [GS_not_dg _ (sg a (by omega) ha0)] at da; cases da
        · rw [GH_not_dg _ (sg a (by omega) ha0)] at da; cases da
        · rcases hq with hq | hq
          · exact noJb n hn hq h2 e
          · exact noIb n hn hq h2
        · have := sg (h n) (Int.le_refl _) (by omega); rw [e] at this; exact absurd this (by decide)
      obtain ⟨m0, hm0, _, hb0, hr0⟩ := (C.hI T).1
      have blank : ∀ k, ∀ x, x < m0 → τ (T + k) x = 0 := by
        intro k
        induction k with
        | zero => exact hb0
        | succ k ih =>
          intro x hx
          by_cases e : x = h (T + k)
          · exact absurd (by rw [← e]; exact ih x hx) (noBl (T + k) (by omega) (by omega))
          · rw [← Nat.add_assoc, C.unch e]; exact ih x hx
      have rustay : ∀ k, ∀ x, m0 ≤ x → x < a → isRu (τ (T + k) x) = true := by
        intro k
        induction k with
        | zero =>
          intro x h1 h2
          by_cases xl : x < lam
          · exact hr0 x h1 xl
          · exact Fru T (Nat.le_refl _) x (by omega) h2
        | succ k ih =>
          intro x h1 h2
          by_cases e : x = h (T + k)
          · obtain ⟨y, d, hM, hτ, _⟩ := C.R (T + k)
            rw [← Nat.add_assoc, hτ, ← e, upd_eq]
            have z := C.zone (T + k) (by omega); rw [← e] at z hM
            have r := ih x h1 h2
            obtain ⟨m1, m2, m3⟩ := rkG_mono z hM
            rw [rkD_of_ru r] at m1
            cases dy : isDg y
            · exact rk2 y m1 dy (fun e => by have := m3 e; rw [this] at r; exact absurd r (by decide))
            · have := m2 dy; rw [dg_not_ru _ this] at r; cases r
          · rw [← Nat.add_assoc, C.unch e]; exact ih x h1 h2
      obtain ⟨T2, hT2, iFix⟩ := C.ifreeze (T0 := T) (L := m0) (by omega)
        (C.noNewI (by omega) (fun n hn hq _ h2 => noIb n hn hq h2))
      refine ⟨T2, fun n hn e1 e2 => ?_⟩
      have q1 := C.left_dg ha0 e1 (dga n (by omega)) e2
      have W := C.walk (T2 := T2) (t := n + 1) (p := a - 1) (L0 := m0) (by omega) q1 e2
        (fun m hm x h1 h2 => by have := rustay (m - T) x h1 (by omega); rwa [Nat.add_sub_cancel' (by omega)] at this)
        (fun m hm x h1 h2 => iFix m hm x h1 (by omega))
      obtain ⟨wq, wh⟩ := W (a - m0).toNat (by omega)
      have tt : T ≤ n + 1 + (a - m0).toNat := by omega
      have bl := blank (n + 1 + (a - m0).toNat - T) (m0 - 1) (by omega)
      rw [Nat.add_sub_cancel' tt] at bl
      exact noJb _ tt wq (by rw [wh]; omega) (by rw [wh, show a - 1 - ((a - m0).toNat : Int) = m0 - 1 by omega]; exact bl)
  ·
    have ex : ∃ x, lo + 1 ≤ x ∧ x < 0 ∧ (x < a ∧ rkD (τ T x) ≠ 2) := Classical.byContradiction fun hc =>
      hall fun x h1 h2 => Classical.byContradiction fun e => hc ⟨x, by omega, by omega, h2, e⟩
    obtain ⟨γ, g1, g2, ⟨g3, g4⟩, g5⟩ := max_case (fun x => x < a ∧ rkD (τ T x) ≠ 2) (lo + 1) ex
    have gl : lam ≤ γ := by omega
    have gnd := hzone γ (by omega) g3
    have Fru : ∀ n, T ≤ n → ∀ x, γ < x → x < a → isRu (τ n x) = true := fun n hn x h1 h2 =>
      C.ru hn (by omega) (by omega) (Classical.byContradiction fun e => g5 x h1 (by omega) ⟨h2, e⟩)
    have Fγ : ∀ n, T ≤ n → rkD (τ n γ) = rkD (τ T γ) := fun n hn => C.hT n hn γ gl g2
    have noIγ : ∀ n, T ≤ n → q n = 8 → γ + 1 ≤ h n → h n < a → False := fun n hn hq h1 h2 =>
      noI n hn hq h2 (fun y y1 y2 => .inr (Fru n hn y (by omega) y2))
    obtain ⟨T2, hT2, iFix⟩ := C.ifreeze (T0 := T) (L := γ + 1) (by omega) (C.noNewI (by omega) noIγ)
    by_cases exs : ∃ n1, T2 ≤ n1 ∧ h n1 = a ∧ h (n1 + 1) = a - 1
    · obtain ⟨n1, d1, e1, e2⟩ := exs
      have q1 := C.left_dg ha0 e1 (dga n1 (by omega)) e2
      have W := C.walk (T2 := T2) (t := n1 + 1) (p := a - 1) (L0 := γ + 1) (by omega) q1 e2
        (fun m hm x h1 h2 => Fru m (by omega) x (by omega) (by omega))
        (fun m hm x h1 h2 => iFix m hm x h1 (by omega))
      let j0 := (a - 1 - γ).toNat
      obtain ⟨wq, wh⟩ := W j0 (by omega)
      have wh' : h (n1 + 1 + j0) = γ := by rw [wh]; omega
      have tT : T ≤ n1 + 1 + j0 := by omega
      have hab : τ (n1 + 1 + j0) γ ≠ 3 ∧ τ (n1 + 1 + j0) γ ≠ 4 :=
        ⟨fun e => C.hC _ wq (by omega) (.inl (by rw [wh']; exact e)), fun e => C.hC _ wq (by omega) (.inr (by rw [wh']; exact e))⟩
      have nr : isRu (τ (n1 + 1 + j0) γ) = false := by
        cases e : isRu (τ (n1 + 1 + j0) γ)
        · rfl
        · exact absurd (by rw [← Fγ _ tT]; exact rkD_of_ru e) g4
      have nd : isDg (τ (n1 + 1 + j0) γ) = false := by
        cases e : isDg (τ (n1 + 1 + j0) γ)
        · rfl
        · have := C.hT T (Nat.le_refl _) γ gl g2
          have u := Fγ _ tT; rw [rkD_of_dg _ e] at u
          rw [rkD_dg u.symm] at gnd; cases gnd
      obtain ⟨y, d, hM, hτ, hh⟩ := C.R (n1 + 1 + j0)
      rw [wq, wh'] at hM
      rcases J_nrG _ nr nd hab.1 hab.2 with e | cj | e
      rotate_left 2
      · exfalso; rw [e, M_9_10] at hM; cases hM
      · exfalso
        rw [e, M_9_0] at hM
        simp only [Option.some.injEq, Prod.mk.injEq] at hM
        obtain ⟨rfl, _, _⟩ := hM
        have u := Fγ (n1 + 1 + j0 + 1) (by omega)
        rw [hτ, wh', upd_eq] at u
        exact g4 (by rw [← u]; rfl)
      · rw [J_cj _ cj] at hM
        simp only [Option.some.injEq, Prod.mk.injEq] at hM
        obtain ⟨_, rfl, _⟩ := hM
        simp only [Bool.false_eq_true, ite_false, wh'] at hh
        have r0 : rkD (τ T γ) = 0 := by
          rw [← Fγ _ tT]; exact rkD_of_cj _ cj
        have P := C.trap gl g2 r0 (t0 := n1 + 1 + j0 + 1) (by omega) hh
        refine ⟨n1 + 1, fun n hn f1 f2 => ?_⟩
        by_cases kk : n ≤ n1 + 1 + j0
        · have := (W (n - (n1 + 1)) (by omega)).2
          rw [Nat.add_sub_cancel' (by omega)] at this
          omega
        · have := P (n - (n1 + 1 + j0 + 1))
          rw [Nat.add_sub_cancel' (by omega)] at this
          rcases this with e | ⟨e, _⟩ <;> omega
    · exact ⟨T2, fun n hn e1 e2 => exs ⟨n, hn, e1, e2⟩⟩
end
end M16x12All
