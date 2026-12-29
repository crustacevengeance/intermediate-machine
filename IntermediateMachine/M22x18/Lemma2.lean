import IntermediateMachine.M22x18.Dirt
/-! LEMMA 2: every configuration halts, loops, walks for ever, or becomes a canonical start. -/
namespace M22x18
open D Relation IntermediateMachine Mach

def c4 : D → C4
  | Rt q L R => (q, L, hd R, R.tail)
  | Lt q L R => (q, L.tail, hd L, R)
theorem ds_c4 {d e : D} (h : ds d = some e) :
    ∃ y r q', M (c4 d).1 (c4 d).2.2.1 = some (y, r, q') ∧ c4 e = ap y r q' (c4 d).2.1 (c4 d).2.2.2 := by
  cases d with
  | Rt q L R =>
    simp only [ds] at h
    rcases hM : M q (hd R) with _ | ⟨y, _ | _, q'⟩ <;> rw [hM] at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h
    · exact ⟨y, false, q', hM, rfl⟩
    · exact ⟨y, true, q', hM, rfl⟩
  | Lt q L R =>
    simp only [ds] at h
    rcases hM : M q (hd L) with _ | ⟨y, _ | _, q'⟩ <;> rw [hM] at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h
    · exact ⟨y, false, q', hM, rfl⟩
    · exact ⟨y, true, q', hM, rfl⟩

/-- visible outcome -/
def Fi (e : D) : Prop := ds e = none ∨ Bo (c4 e) ∨ Ma (c4 e) ∨ ∃ ρ k J, true ∈ ρ ∧ e = Ovf ρ (k + 1) J 0
def Bn (d : D) : Prop := ∃ e, Rs d e ∧ Fi e
theorem Bn.of {d e} (h : Rs d e) (h' : Bn e) : Bn d := by obtain ⟨f, h1, h2⟩ := h'; exact ⟨f, h.trans h1, h2⟩
theorem Bn.st {d e} (h : ds d = some e) (h' : Bn e) : Bn d := .of (.single h) h'
theorem Bn.no {d} (h : ds d = none) : Bn d := ⟨d, .refl, .inl h⟩
theorem Ar.bn {d} (h : Ar d) : Bn d := by obtain ⟨e, h1, h2⟩ := h; exact ⟨e, h1, .inl h2⟩

/-! ### normal half-tapes -/
def nrm (L : List (Fin 18)) : Prop := strip L = L
theorem strip_push (s L) : strip (push s L) = push s (strip L) := by
  unfold push; split
  · rfl
  · rfl
theorem nrm.push {L} (h : nrm L) (s) : nrm (push s L) := by unfold nrm at *; rw [strip_push, h]
theorem nrm.tail {L} (h : nrm L) : nrm L.tail := by unfold nrm at *; rw [← strip_tail, h]
theorem nrm_strip (L) : nrm (strip L) := by
  induction L with
  | nil => rfl
  | cons s L ih => exact ih.push s
def nD (c : C4) : Prop := nrm c.2.1 ∧ nrm c.2.2.2
theorem nD_ap {y r q' L R} (h1 : nrm L) (h2 : nrm R) : nD (ap y r q' L R) := by
  cases r
  · exact ⟨h1.tail, h2.push y⟩
  · exact ⟨h1.push y, h2.tail⟩
theorem push0 {W : List (Fin 18)} (h : W ≠ []) : push 0 W = 0 :: W := by cases W <;> [exact absurd rfl h; rfl]
theorem push0_gp (a X) : push 0 (gp a X) = gp (a + 1) X := by simpa [push, dl] using push_gp 0 [] a X
theorem dec {R} (h : nrm R) : ∃ a X, R = gp a X ∧ (X = [] ∨ hd X ≠ 0) := by
  induction R with
  | nil => exact ⟨0, [], rfl, .inl rfl⟩
  | cons s R ih =>
    by_cases hs : s = 0
    · subst hs
      obtain ⟨a, X, h1, h2⟩ := ih h.tail
      refine ⟨a + 1, X, ?_, h2⟩
      rw [← push0_gp, ← h1]
      have : strip (0 :: R) = 0 :: R := h
      have h3 : strip R = R := h.tail
      rw [strip, h3] at this; exact this.symm
    · exact ⟨0, s :: R, rfl, .inr hs⟩

/-! ### phase 1: the rank leads to a cut -/
theorem tri (d : D) : nD (c4 d) → Bn d ∨ ∃ e L R, Rs d e ∧ nrm L ∧ nrm R ∧ c4 e = (18, L, 0, R) := by
  refine (InvImage.wf (fun d => rg (c4 d)) wellFounded_lt).induction (C := fun d => nD (c4 d) →
    Bn d ∨ ∃ e L R, Rs d e ∧ nrm L ∧ nrm R ∧ c4 e = (18, L, 0, R)) d ?_
  intro d ih hn
  by_cases h1 : (c4 d).1 = 18 ∧ (c4 d).2.2.1 = 0
  · exact .inr ⟨d, _, _, .refl, hn.1, hn.2, by rw [← h1.1, ← h1.2]⟩
  by_cases h2 : Bo (c4 d)
  · exact .inl ⟨d, .refl, .inr (.inl h2)⟩
  by_cases h3 : Ma (c4 d)
  · exact .inl ⟨d, .refl, .inr (.inr (.inl h3))⟩
  cases h : ds d with
  | none => exact .inl (.no h)
  | some e =>
    obtain ⟨y, r, q', hM, he⟩ := ds_c4 h
    have lt := rg_lt (L := (c4 d).2.1) (R := (c4 d).2.2.2) hM h1 h2 h3
    rcases ih e (by show rg (c4 e) < rg (c4 d); rw [he]; exact lt) (by rw [he]; exact nD_ap hn.1 hn.2) with h' | ⟨f, L, R, h4, h5⟩
    · exact .inl (.st h h')
    · exact .inr ⟨f, L, R, .head h h4, h5⟩

/-! ### phase 2: the cut on an arbitrary tape -/
theorem stopR {q L s R} (h : M q s = none) : ds (Rt q L (s :: R)) = none := by simp only [ds, hd_cons, h]

theorem balN (Y) : ∀ R, nrm R → ∀ ρ, true ∈ ρ → Bn (Rt 21 (rul ρ 0 0 ++ Y) R) ∨
    ∃ ρ' M22x18, nrm M22x18 ∧ true ∈ ρ' ∧ Rs (Rt 21 (rul ρ 0 0 ++ Y) R) (Rt 10 (10 :: (rul ρ' 0 0 ++ Y)) M22x18)
  | [], _, ρ, _ => .inl (.no rfl)
  | s :: R, hR, ρ, hρ => by
    have tb : ∀ s : Fin 18, s = 6 ∨ s = 7 ∨ s = 9 ∨ s = 10 ∨ M 21 s = none := by decide +kernel
    have go : ∀ b, ds (Rt 21 (rul ρ 0 0 ++ Y) (s :: R)) = some (Rt 21 (rul (b :: ρ) 0 0 ++ Y) R) → Bn (Rt 21 (rul ρ 0 0 ++ Y) (s :: R)) ∨
        ∃ ρ' M22x18, nrm M22x18 ∧ true ∈ ρ' ∧ Rs (Rt 21 (rul ρ 0 0 ++ Y) (s :: R)) (Rt 10 (10 :: (rul ρ' 0 0 ++ Y)) M22x18) := by
      intro b h
      rcases balN Y R hR.tail (b :: ρ) (by simp [hρ]) with h' | ⟨ρ', M22x18, h1, h2, h3⟩
      · exact .inl (.st h h')
      · exact .inr ⟨ρ', M22x18, h1, h2, .head h h3⟩
    rcases tb s with rfl | rfl | rfl | rfl | h
    · exact go false rfl
    · exact go false rfl
    · exact go true rfl
    · exact .inr ⟨ρ, R, hR.tail, hρ, .single rfl⟩
    · exact .inl (.no (stopR h))

theorem nul (Z) : ∀ m R, nrm R → ∃ R4, nrm R4 ∧ Rs (Lt 15 (List.replicate m 0 ++ Z) (push 0 R)) (Lt 15 Z (push 0 R4))
  | 0, R, h => ⟨R, h, .refl⟩
  | m + 1, R, h => by
    obtain ⟨R4, h1, h2⟩ := nul Z m (push 0 R) (h.push 0)
    exact ⟨R4, h1, .head rfl h2⟩

theorem balT {Z : List (Fin 18)} (hZ : Z ≠ []) : ∀ R, nrm R → ∀ m, Bn (Rt 12 (List.replicate m 0 ++ Z) R) ∨
    ∃ R4, nrm R4 ∧ Rs (Rt 12 (List.replicate m 0 ++ Z) R) (Lt 15 Z (push 0 R4))
  | [], h, m => by obtain ⟨R4, h1, h2⟩ := nul Z m [] h; exact .inr ⟨R4, h1, .head rfl h2⟩
  | s :: R, hR, m => by
    have tb : ∀ s : Fin 18, s = 0 ∨ M 12 s = some (0, true, 12) ∨ M 12 s = none := by decide +kernel
    rcases tb s with rfl | h | h
    · obtain ⟨R4, h1, h2⟩ := nul Z m R hR.tail; exact .inr ⟨R4, h1, .head rfl h2⟩
    · have e : ds (Rt 12 (List.replicate m 0 ++ Z) (s :: R)) = some (Rt 12 (List.replicate (m + 1) 0 ++ Z) R) := by
        simp only [ds, hd_cons, h, List.tail_cons]
        rw [push0 (by simp [hZ])]; rfl
      rcases balT hZ R hR.tail (m + 1) with h' | ⟨R4, h1, h2⟩
      · exact .inl (.st e h')
      · exact .inr ⟨R4, h1, .head e h2⟩
    · exact .inl (.no (stopR h))

theorem balJ {Z : List (Fin 18)} (hZ : Z ≠ []) : ∀ R, nrm R → ∀ J, Bn (Rt 11 (List.replicate J 12 ++ Z) R) ∨
    ∃ J' R4, nrm R4 ∧ Rs (Rt 11 (List.replicate J 12 ++ Z) R) (Lt 15 (List.replicate J' 12 ++ Z) (push 0 R4))
  | [], h, J => .inr ⟨J, [], h, .single rfl⟩
  | s :: R, hR, J => by
    have tb : ∀ s : Fin 18, s = 0 ∨ s = 12 ∨ M 11 s = some (0, true, 12) ∨ M 11 s = none := by decide +kernel
    have ne : List.replicate J 12 ++ Z ≠ [] := by simp [hZ]
    rcases tb s with rfl | rfl | h | h
    · exact .inr ⟨J, R, hR.tail, .single rfl⟩
    · have e : ds (Rt 11 (List.replicate J 12 ++ Z) (12 :: R)) = some (Rt 11 (List.replicate (J + 1) 12 ++ Z) R) := rfl
      rcases balJ hZ R hR.tail (J + 1) with h' | ⟨J', R4, h1, h2⟩
      · exact .inl (.st e h')
      · exact .inr ⟨J', R4, h1, .head e h2⟩
    · have e : ds (Rt 11 (List.replicate J 12 ++ Z) (s :: R)) = some (Rt 12 (List.replicate 1 0 ++ (List.replicate J 12 ++ Z)) R) := by
        simp only [ds, hd_cons, h, List.tail_cons]
        rw [push0 ne]; rfl
      rcases balT ne R hR.tail 1 with h' | ⟨R4, h1, h2⟩
      · exact .inl (.st e h')
      · exact .inr ⟨J, R4, h1, .head e h2⟩
    · exact .inl (.no (stopR h))

def Dg (w : List (Fin 18)) : Prop := ∀ s ∈ w, s = 1 ∨ s = 2 ∨ s = 5

theorem balQ (Z : List (Fin 18)) : ∀ R, nrm R → ∀ w, Dg w → Bn (Rt 10 (w ++ 10 :: Z) R) ∨
    ∃ w' J R4, Dg w' ∧ nrm R4 ∧ Rs (Rt 10 (w ++ 10 :: Z) R) (Lt 15 (List.replicate J 12 ++ (w' ++ 10 :: Z)) (push 0 R4))
  | [], h, w, hw => .inr ⟨w, 0, [], hw, h, .single rfl⟩
  | s :: R, hR, w, hw => by
    have tb : ∀ s : Fin 18, s = 0 ∨ ((s = 1 ∨ s = 2 ∨ s = 5) ∧ M 10 s = some (s, true, 10) ∧ s ≠ 0) ∨ s = 12 ∨ s = 17 ∨
      M 10 s = some (0, true, 12) ∨ M 10 s = none := by decide +kernel
    have ne : w ++ 10 :: Z ≠ [] := by simp
    rcases tb s with rfl | ⟨h, h', h0⟩ | rfl | rfl | h | h
    · exact .inr ⟨w, 0, R, hw, hR.tail, .single rfl⟩
    · have e : ds (Rt 10 (w ++ 10 :: Z) (s :: R)) = some (Rt 10 ((s :: w) ++ 10 :: Z) R) := by
        simp only [ds, hd_cons, h', List.tail_cons, push_ne h0]; rfl
      rcases balQ Z R hR.tail (s :: w) (by intro t ht; rcases List.mem_cons.1 ht with rfl | ht <;> [exact h; exact hw t ht]) with h' | ⟨w', J, R4, h1, h2, h3⟩
      · exact .inl (.st e h')
      · exact .inr ⟨w', J, R4, h1, h2, .head e h3⟩
    · have e : ds (Rt 10 (w ++ 10 :: Z) (12 :: R)) = some (Rt 11 (List.replicate 1 12 ++ (w ++ 10 :: Z)) R) := rfl
      rcases balJ ne R hR.tail 1 with h' | ⟨J, R4, h1, h2⟩
      · exact .inl (.st e h')
      · exact .inr ⟨w, J, R4, hw, h1, .head e h2⟩
    · have e : ds (Rt 10 (w ++ 10 :: Z) (17 :: R)) = some (Rt 12 (List.replicate 0 0 ++ (12 :: (w ++ 10 :: Z))) R) := rfl
      rcases balT (Z := 12 :: (w ++ 10 :: Z)) (by simp) R hR.tail 0 with h' | ⟨R4, h1, h2⟩
      · exact .inl (.st e h')
      · exact .inr ⟨w, 1, R4, hw, h1, .head e h2⟩
    · have e : ds (Rt 10 (w ++ 10 :: Z) (s :: R)) = some (Rt 12 (List.replicate 1 0 ++ (w ++ 10 :: Z)) R) := by
        simp only [ds, hd_cons, h, List.tail_cons]
        rw [push0 ne]; rfl
      rcases balT ne R hR.tail 1 with h' | ⟨R4, h1, h2⟩
      · exact .inl (.st e h')
      · exact .inr ⟨w, 0, R4, hw, h1, .head e h2⟩
    · exact .inl (.no (stopR h))

/-! ### phase 3: raw text (with cells `p`), clean tape, clock 0 -/
def rm : List (Fin 18) → ℕ
  | [] => 0
  | s :: w => (if s = 2 then 0 else 1) + 2 * rm w

theorem incB : ∀ w, Dg w → ∀ L R, (Lt 15 (w ++ L) R ⟶* Lt 15 L (List.replicate w.length 1 ++ R)) ∨
    ∃ w', w'.length = w.length ∧ Dg w' ∧ rm w' < rm w ∧ Lt 15 (w ++ L) R ⟶* Lt 4 L (w'.reverse ++ R)
  | [], _, L, R => .inl .refl
  | s :: w, h, L, R => by
    have hw : Dg w := fun t ht => h t (by simp [ht])
    have m4 : ∀ t ∈ w, idL 4 t := by intro t ht; rcases hw t ht with rfl | rfl | rfl <;> decide
    have one1 : s ≠ 2 → dc (Lt 15 (s :: (w ++ L)) R) = some (Lt 4 (w ++ L) (2 :: R)) → ∃ w', w'.length = (s :: w).length ∧ Dg w' ∧
        rm w' < rm (s :: w) ∧ Lt 15 ((s :: w) ++ L) R ⟶* Lt 4 L (w'.reverse ++ R) := fun h2 e =>
      ⟨2 :: w, rfl, by intro t ht; rcases List.mem_cons.1 ht with rfl | ht <;> [simp; exact hw t ht], by simp [rm, h2],
        one e (by simpa using iL 4 w m4 L (2 :: R))⟩
    rcases h s (by simp) with rfl | rfl | rfl
    · exact .inr (one1 (by decide) rfl)
    · rcases incB w hw L (1 :: R) with h' | ⟨w', h1, h2, h3, h4⟩
      · refine .inl (one (b := Lt 15 (w ++ L) (1 :: R)) rfl ?_)
        rw [List.length_cons, List.replicate_succ']; simpa using h'
      · refine .inr ⟨1 :: w', by simp [h1], ?_, ?_, one (b := Lt 15 (w ++ L) (1 :: R)) rfl (by simpa using h4)⟩
        · intro t ht; rcases List.mem_cons.1 ht with rfl | ht <;> [simp; exact h2 t ht]
        · simp [rm]; omega
    · exact .inr (one1 (by decide) rfl)

theorem brut (ρ : List Bool) (J : ℕ) : ∀ N w, rm w ≤ N → Dg w → Lt 15 (List.replicate J 12 ++ (w ++ 10 :: rul ρ 0 0)) [] ⟶* Ovf ρ w.length J 0 := by
  intro N
  induction N with
  | zero => ?_
  | succ N ih => ?_
  all_goals
    intro w hN hw
    have a := iL 15 (List.replicate J 12) (fa_rep (by decide) J) (w ++ 10 :: rul ρ 0 0) []
    rw [List.reverse_replicate, List.append_nil] at a
    refine a.trans ?_
    rcases incB w hw (10 :: rul ρ 0 0) (List.replicate J 12) with h | ⟨w', h1, h2, h3, h4⟩
    · exact h.trans (one rfl .refl)
  · omega
  · refine h4.trans (.trans ?_ (h1 ▸ ih w' (by omega) h2))
    have d1 : ∀ q, (∀ t : Fin 18, t = 1 ∨ t = 2 ∨ t = 5 → idR q t) → ∀ t ∈ w'.reverse, idR q t := fun q hq t ht => hq t (h2 t (by simpa using ht))
    have d2 : ∀ t ∈ w', idL 6 t := by intro t ht; rcases h2 t ht with rfl | rfl | rfl <;> decide
    refine one (b := Rt 17 (10 :: rul ρ 0 0) (w'.reverse ++ List.replicate J 12)) rfl ?_
    have p := iR 17 (w'.reverse ++ List.replicate J 12) (fa_app (d1 17 (by decide +kernel)) (fa_rep (by decide) J)) (10 :: rul ρ 0 0) []
    simp only [List.append_nil, List.reverse_append, List.reverse_reverse, List.reverse_replicate, List.append_assoc] at p
    refine p.trans (one (b := Rt 5 (16 :: (List.replicate J 12 ++ (w' ++ 10 :: rul ρ 0 0))) []) rfl
      (one (b := Lt 6 (16 :: (List.replicate J 12 ++ (w' ++ 10 :: rul ρ 0 0))) []) rfl
      (one (b := Lt 6 (List.replicate J 12 ++ (w' ++ 10 :: rul ρ 0 0)) [16]) rfl ?_)))
    refine (iL 6 _ (fa_rep (by decide) J) _ _).trans ((iL 6 w' d2 _ _).trans ?_)
    refine one (b := Lt 8 (rul ρ 0 0) (10 :: (w'.reverse ++ ((List.replicate J 12).reverse ++ [16])))) rfl ?_
    refine (rest ρ 0 (Nat.zero_le _) _).trans (one (b := Rt 10 (10 :: rul ρ 0 0) (w'.reverse ++ ((List.replicate J 12).reverse ++ [16]))) rfl ?_)
    refine (iR 10 _ (d1 10 (by decide +kernel)) _ _).trans ?_
    rw [List.reverse_reverse, List.reverse_replicate]
    cases J with
    | zero =>
      refine one (b := Rt 12 (0 :: (w' ++ 10 :: rul ρ 0 0)) []) ?_ (one (b := Lt 15 (0 :: (w' ++ 10 :: rul ρ 0 0)) []) rfl (one rfl .refl))
      show some (Rt 12 (push 0 (w' ++ 10 :: rul ρ 0 0)) []) = _
      rw [push0 (by simp)]
    | succ J =>
      refine one (b := Rt 11 (12 :: (w' ++ 10 :: rul ρ 0 0)) (List.replicate J 12 ++ [16])) rfl ?_
      refine (iR 11 _ (fa_rep (by decide) J) _ _).trans ?_
      rw [List.reverse_replicate, rep_snoc]
      exact one rfl (one rfl (one rfl .refl))

theorem zero (ρ : List Bool) (J : ℕ) : ∃ e, Ovf ρ 0 J 0 ⟶* e ∧ okd e = true ∧ ds e = none := by
  have a := swR 9 (fun _ => 16) (List.replicate J 12) (fa_rep (by decide) J) (11 :: rul ρ 0 0) []
  rw [List.append_nil, List.map_replicate, List.reverse_replicate] at a
  refine ⟨_, a.trans (one (b := Rt 16 (16 :: (List.replicate J 16 ++ 11 :: rul ρ 0 0)) []) rfl
    (one (b := Lt 15 (16 :: (List.replicate J 16 ++ 11 :: rul ρ 0 0)) []) rfl (one (b := Lt 15 (List.replicate J 16 ++ 11 :: rul ρ 0 0) [16]) rfl
    (iL 15 _ (fa_rep (by decide) J) _ _)))), rfl, rfl⟩

/-! ### phase 4: the contact is certain -/
theorem rul_len (ρ T t) : (rul ρ T t).length = ρ.length := by
  induction ρ generalizing T t with
  | nil => rfl
  | cons b ρ ih => cases b <;> cases T <;> cases t <;> simp [rul, ih]
theorem rul_brd (ρ T t) : ∀ s ∈ rul ρ T t, brd s = false := by
  induction ρ generalizing T t with
  | nil => simp [rul]
  | cons b ρ ih => cases b <;> cases T <;> cases t <;> intro s hs <;> simp only [rul, List.mem_cons] at hs <;>
      (rcases hs with rfl | hs <;> [rfl; exact ih _ _ s hs])
theorem cap_le (ρ) : cap ρ ≤ ρ.length := by
  induction ρ with
  | nil => simp [cap]
  | cons b ρ ih => cases b <;> simp [cap] <;> omega

variable {XL XR : List (Fin 18)} {K K' : ℕ}
theorem contact (hL : XL = [] ∨ hd XL ≠ 0) (hR : XR = [] ∨ hd XR ≠ 0) {n K0 : ℕ} (hn : 1 ≤ n)
    (hK : (XR ≠ [] ∧ K0 = K) ∨ (XL ≠ [] ∧ K0 = K')) (ρ : List Bool) (t J a b : ℕ) (hρ : true ∈ ρ) (ht : t ≤ cap ρ) (hJ : JO n t J)
    (i : Inv XL XR K K' (Ovf ρ n (J + S t n) t) a b) (hk : t ≤ K0 + 1) : Bn (sal XL XR a b (Ovf ρ n (J + S t n) t)) := by
  by_cases ha : acts n t
  · have f := finale (ρ := ρ) (J := J + S t n) hn ht
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 ((fin_iff hn hJ).2 ha)
    rw [hz] at f; obtain ⟨e, f1, f2, f3⟩ := f
    rcases sal_run hL hR f1 i with h | ⟨a', b', h, i'⟩
    · exact h.bn
    · exact .of h (.no (sal_stop hL hR f3 f2 i'))
  obtain ⟨J', j, b1, hb, g1, g2⟩ := pas_etape hn hρ ht hJ ha
  obtain ⟨o1, o2, o3⟩ := suiv_ok hρ ht
  by_cases hT : Tous (ρ.findIdx id) n (suiv ρ t).2
  · obtain ⟨e, k1, k2, k3⟩ := g1 hT
    rcases sal_run hL hR (one hb k1) i with h | ⟨a', b', h, i'⟩
    · exact h.bn
    refine .of h ?_
    rcases sal_run hL hR k2 i' with h | ⟨a2, b2, h, i2⟩
    · exact h.bn
    refine .of h ?_
    have s1 : (suiv ρ t).2 ≤ t + 1 := by unfold suiv; split <;> simp
    have le : (suiv ρ t).2 ≤ K0 + 1 := by
      rcases hK with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      · have big : ∀ T, Large e T → T ≤ K0 := by
          rintro T ⟨q, ρ1, T1, t1, c, R, rfl, h2, h3⟩
          have := i'.cr h1
          simp only [wd, List.reverse_cons, List.append_assoc] at this
          have := tw_ge R.reverse ([c] ++ rul ρ1 T1 t1) (by
            intro s hs; have := h2 s (by simpa using hs); simp [brd, this.1, this.2])
          rw [List.length_reverse] at this; omega
        rcases k3 with h | h
        · have := big _ h; omega
        · have := big _ h; omega
      · have := i2.cl h1
        simp only [Ovf, wd, List.reverse_append, List.reverse_reverse, List.reverse_cons, List.append_assoc] at this
        have h2 := tw_ge (rul (suiv ρ t).1 0 (suiv ρ t).2).reverse ([11] ++ (List.replicate n 1 ++ List.replicate (J' + S (suiv ρ t).2 n) 12))
          (by intro s hs; exact rul_brd _ _ _ s (by simpa using hs))
        rw [List.length_reverse, rul_len] at h2
        have := cap_le (suiv ρ t).1
        omega
    exact contact hL hR hn hK _ _ J' a2 b2 o1 o3 j i2 le
  · obtain ⟨e, k1, L, R, s, hs, rfl⟩ := g2 hT
    rcases sal_run hL hR (one hb k1) i with h | ⟨a', b', h, _⟩
    · exact h.bn
    · refine ⟨_, h, .inr (.inl (.inr ⟨rfl, .inr ⟨rfl, ?_⟩⟩))⟩
      rcases hs with rfl | rfl <;> simp [sal, c4]
termination_by (K0 + 2 - cap ρ, cap ρ - t)
decreasing_by
  unfold suiv
  split
  · exact Prod.Lex.right _ (by simp only; omega)
  · exact Prod.Lex.left _ _ (by simp only [cap_app]; omega)

theorem sal_nil (a b d) : sal [] [] a b d = d := by cases d <;> simp [sal]

/-- after the cut -/
theorem inc0 {w : List (Fin 18)} (hw : Dg w) {ρ} (hρ : true ∈ ρ) (J a0 b0) (hL : XL = [] ∨ hd XL ≠ 0) (hR : XR = [] ∨ hd XR ≠ 0) :
    Bn (sal XL XR (a0 + 1) (b0 + 1) (Lt 15 (List.replicate J 12 ++ (w ++ 10 :: rul ρ 0 0)) [])) := by
  have i : Inv XL XR _ _ (Lt 15 (List.replicate J 12 ++ (w ++ 10 :: rul ρ 0 0)) []) (a0 + 1) (b0 + 1) :=
    ⟨.inl (by omega), .inl (by omega), ⟨10, by simp [wd], rfl⟩, fun _ => rfl, fun _ => rfl⟩
  rcases sal_run hL hR (brut ρ J _ w le_rfl hw) i with h | ⟨a, b, h, i⟩
  · exact h.bn
  refine .of h ?_
  rcases Nat.eq_zero_or_pos w.length with h0 | h0
  · rw [h0] at i ⊢
    obtain ⟨e, f1, f2, f3⟩ := zero ρ J
    rcases sal_run hL hR f1 i with h | ⟨a', b', h, i'⟩
    · exact h.bn
    · exact .of h (.no (sal_stop hL hR f3 f2 i'))
  · have e0 : Ovf ρ w.length J 0 = Ovf ρ w.length (J + S 0 w.length) 0 := by rw [S_zero]; rfl
    by_cases hX : XR = []
    · by_cases hX' : XL = []
      · subst hX hX'
        rw [sal_nil]
        exact ⟨_, .refl, .inr (.inr (.inr ⟨ρ, w.length - 1, J, hρ, by rw [Nat.sub_add_cancel h0]⟩))⟩
      · rw [e0] at i ⊢
        exact contact hL hR h0 (.inr ⟨hX', rfl⟩) ρ 0 J a b hρ (Nat.zero_le _) (fun _ => ⟨by simp, by simp⟩) i (Nat.zero_le _)
    · rw [e0] at i ⊢
      exact contact hL hR h0 (.inl ⟨hX, rfl⟩) ρ 0 J a b hρ (Nat.zero_le _) (fun _ => ⟨by simp, by simp⟩) i (Nat.zero_le _)

theorem coupe {L R} (nL : nrm L) (nR : nrm R) : Bn (Lt 19 L (9 :: R)) := by
  by_cases h1 : hd L = 0
  swap
  · exact .no (by simp only [ds, tb_x 19 _ (by decide) h1])
  refine .st (e := Lt 20 L.tail (6 :: 9 :: R)) (by simp only [ds, h1]; rfl) ?_
  by_cases h2 : hd L.tail = 0
  swap
  · exact .no (by simp only [ds, tb_x 20 _ (by decide) h2])
  refine .st (e := Rt 21 (push 0 L.tail.tail) (6 :: 9 :: R)) (by simp only [ds, h2]; rfl) ?_
  obtain ⟨b0, XL, e, hL⟩ := dec nL.tail.tail
  rw [e, push0_gp]
  refine .st (e := Rt 21 (6 :: gp (b0 + 1) XL) (9 :: R)) rfl (.st (e := Rt 21 (rul [true, false] 0 0 ++ gp (b0 + 1) XL) R) rfl ?_)
  rcases balN (gp (b0 + 1) XL) R nR [true, false] (by simp) with h | ⟨ρ, M22x18, n2, hρ, h⟩
  · exact h
  refine .of h ?_
  rcases balQ (rul ρ 0 0 ++ gp (b0 + 1) XL) M22x18 n2 [] (by intro s hs; simp at hs) with h | ⟨w, J, R4, hw, n4, h⟩
  · exact h
  refine .of h ?_
  obtain ⟨a0, XR, e, hR⟩ := dec n4
  rw [e, push0_gp]
  simpa [sal] using inc0 hw hρ J a0 b0 hL hR

theorem tout (d : D) (h : nD (c4 d)) : Bn d := by
  rcases tri d h with h | ⟨e, L, R, h, nL, nR, he⟩
  · exact h
  refine .of h (.st (e := Lt 19 L (9 :: R)) ?_ (coupe nL nR))
  cases e <;> simp only [c4, Prod.mk.injEq] at he <;> obtain ⟨rfl, rfl, h0, rfl⟩ := he <;> simp only [ds, h0] <;> rfl

/-! ### back to the real machine -/
theorem c4_nf (e : D) : c4 (nf e) = c4 e := by cases e <;> simp [nf, c4]
theorem c4_view (c : Cfg 22 17) : c4 (view c) = (c.1, strip c.2.1, c.2.2.1, strip c.2.2.2) := by simp [view, c4, strip]
theorem suivre {d e : D} (h : Rs d e) (c : Cfg 22 17) (hc : view c = nf d) : ∃ m, view (it M m c) = nf e := by
  induction h with
  | refl => exact ⟨0, hc⟩
  | @tail b e _ h ih =>
    obtain ⟨m, hm⟩ := ih
    have v := view_step (it M m c)
    rw [hm, ds_nf, h] at v
    cases hs : step M (it M m c) with
    | none => rw [hs] at v; cases v
    | some c' =>
      rw [hs] at v
      refine ⟨m + 1, ?_⟩
      have : it M (m + 1) c = c' := by
        have : it M (m + 1) c = (step M (it M m c)).getD (it M m c) := Function.iterate_succ_apply' _ _ _
        rw [this, hs]; rfl
      rw [this]; exact Option.some.inj v
theorem strip_eq (L : List (Fin 18)) : ∃ p, L = strip L ++ List.replicate p 0 := by
  induction L with
  | nil => exact ⟨0, rfl⟩
  | cons y L ih =>
    obtain ⟨p, hp⟩ := ih
    by_cases h : y = 0 ∧ strip L = []
    · obtain ⟨rfl, h⟩ := h
      rw [h] at hp
      exact ⟨p + 1, by rw [strip, h, hp]; rfl⟩
    · refine ⟨p, ?_⟩
      have : push y (strip L) = y :: strip L := by
        by_cases h0 : y = 0
        · subst h0; exact push0 fun e => h ⟨rfl, e⟩
        · exact push_ne h0 _
      rw [strip, this, List.cons_append, ← hp]

theorem bo2 {q L s R} (h : Bo (q, strip L, s, strip R)) : it M 2 (q, L, s, R) = (q, L, s, R) := by
  simp only [Bo, strip_head, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, ⟨hs, hx⟩ | ⟨hs, hx⟩⟩ | ⟨rfl, ⟨hs, hx⟩ | ⟨hs, hx⟩⟩
  · cases L with
    | nil => simp at hx
    | cons x L => simp only [hd_cons] at hx; rcases hs with rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl <;> rfl
  · cases R with
    | nil => simp at hx
    | cons x R => simp only [hd_cons] at hx; rcases hs with rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl <;> rfl
  · cases L with
    | nil => simp at hx
    | cons x L => simp only [hd_cons] at hx; subst hx; rcases hs with rfl | rfl <;> rfl
  · cases R with
    | nil => simp at hx
    | cons x R => simp only [hd_cons] at hx; subst hs; rcases hx with rfl | rfl <;> rfl

/-- LEMMA 2. -/
theorem trie : Trie := by
  intro c
  obtain ⟨e, h1, h2⟩ := tout (view c) (by rw [c4_view]; exact ⟨nrm_strip _, nrm_strip _⟩)
  obtain ⟨m, hm⟩ := suivre h1 c rfl
  have h4 := c4_view (it M m c)
  rw [hm, c4_nf] at h4
  rcases h2 with h | h | h | ⟨ρ, k, J, hρ, rfl⟩
  · refine ⟨m, .inl ?_⟩
    have v := view_step (it M m c)
    rw [hm, ds_nf, h] at v
    cases hs : step M (it M m c) with
    | none => rfl
    | some => rw [hs] at v; cases v
  · rw [h4] at h
    exact ⟨2 + m, .inr (.inl ⟨m, by omega, by rw [it_add]; exact (bo2 h).symm⟩)⟩
  · rw [h4] at h
    obtain ⟨h5, h6, h7⟩ := h
    refine ⟨m, .inr (.inr (.inl ⟨h5, h6, ?_⟩))⟩
    obtain ⟨p, hp⟩ := strip_eq (it M m c).2.1
    simp only at h7
    rw [h7] at hp; rw [hp]
    intro x hx; exact List.eq_of_mem_replicate (by simpa using hx)
  · obtain ⟨p, hp⟩ := strip_eq (it M m c).2.1
    obtain ⟨p', hp'⟩ := strip_eq (it M m c).2.2.2
    simp only [Ovf, c4, List.replicate_succ, List.cons_append, hd_cons, List.tail_cons, Prod.mk.injEq] at h4
    obtain ⟨e1, e2, e3, e4⟩ := h4
    rw [← e2, rul_zero] at hp; rw [← e4] at hp'
    refine ⟨m, .inr (.inr (.inr ⟨ρ, k, J, p, p', hρ, ?_⟩))⟩
    refine Prod.ext e1.symm (Prod.ext ?_ (Prod.ext e3.symm ?_))
    · rw [hp]; rfl
    · rw [hp']; simp [depart]

/-- what remains after Lemma 2: `DegreA` -/
theorem table_intermediaire'' (h3 : DegreA) : Intermediaire := table_intermediaire suit trie h3
end M22x18
