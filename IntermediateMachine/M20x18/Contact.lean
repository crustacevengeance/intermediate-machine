import IntermediateMachine.M20x18.Correspondence
/-! THE WEAK MACHINE, part 2: runs with rubbish on the right, and the contact argument. -/
namespace M22x18
open D Relation IntermediateMachine
namespace Fb

/-! ### visible outcomes -/
def BoW (c : WC) : Prop := Bo (c.1, [c.2.1 0], hd c.2.2, c.2.2.tail)
def Fw (c : WC) : Prop := dw c = none ∨ BoW c ∨ ∃ ρ k J, true ∈ ρ ∧ c = wv (Ovf ρ (k + 1) J 0)
def BW (a : WC) : Prop := ∃ e, RW a e ∧ Fw e
theorem BW.of {a b} (h : RW a b) (h' : BW b) : BW a := by obtain ⟨e, h1, h2⟩ := h'; exact ⟨e, h.trans h1, h2⟩

theorem boW {e : D} (g : Good e) (h : Bo (c4 e)) : BoW (wv e) := by
  cases e with
  | Rt q L R =>
    have a : hd [app L 0] = hd L := app_hd L
    simpa only [BoW, wv, Bo, c4, a] using h
  | Lt q L R =>
    have a : hd L.tail ≠ 0 → tl (app L) 0 = hd L.tail := by
      intro h0
      cases L with
      | nil => exact absurd rfl h0
      | cons s L => exact app_hd L
    have b : hd (push (app L 0) R) = hd L := by rw [push_head, app_hd]
    simp only [BoW, wv, Bo, c4, b, push_tail, hd_cons] at h ⊢
    rcases h with ⟨h1, ⟨h2, h3⟩ | h2⟩ | ⟨h1, ⟨h2, h3⟩ | h2⟩
    · rw [a (by rintro e; rw [e] at h3; exact absurd h3 (by decide))]; exact .inl ⟨h1, .inl ⟨h2, h3⟩⟩
    · exact .inl ⟨h1, .inr h2⟩
    · rw [a (by rintro e; rw [e] at h3; exact absurd h3 (by decide))]; exact .inr ⟨h1, .inl ⟨h2, h3⟩⟩
    · exact .inr ⟨h1, .inr h2⟩

theorem boW_step {c : WC} (h : BoW c) : ∃ d, dw c = some d ∧ BoW d := by
  obtain ⟨q, f, R⟩ := c
  cases R with
  | nil => simp [BoW, Bo] at h
  | cons s R =>
    simp only [BoW, Bo, hd_cons, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, ⟨hs, hx⟩ | ⟨hs, hx⟩⟩ | ⟨rfl, ⟨hs, hx⟩ | ⟨hs, hx⟩⟩
    · rcases hs with rfl | rfl | rfl <;> refine ⟨_, rfl, .inl ⟨rfl, .inr ⟨?_, ?_⟩⟩⟩ <;>
        first | (simp only [push_head, push_tail]; simpa using hx) | (simp only [push_tail, List.tail_cons]; decide)
    · rcases hs with rfl | rfl | rfl <;> refine ⟨_, rfl, .inl ⟨rfl, .inl ⟨?_, ?_⟩⟩⟩ <;>
        first | (simpa using hx) | decide
    · rcases hs with rfl | rfl <;> refine ⟨_, rfl, .inr ⟨rfl, .inr ⟨?_, ?_⟩⟩⟩ <;>
        first | (simp only [push_head]; exact hx) | (simp only [push_tail, List.tail_cons, push_head]; decide)
    · subst hs; refine ⟨_, rfl, .inr ⟨rfl, .inl ⟨?_, ?_⟩⟩⟩ <;> first | (simpa using hx) | rfl

abbrev HW (c : WC) : Prop := ∃ n, HaltsIn dw n c
theorem HW_step {a b : WC} (h : dw a = some b) : HW a ↔ HW b := by
  constructor
  · rintro ⟨n, hn⟩
    cases hn with
    | stop e => rw [h] at e; cases e
    | next e h' => rw [h] at e; cases e; exact ⟨_, h'⟩
  · rintro ⟨n, hn⟩; exact ⟨n + 1, .next h hn⟩
theorem HW_red {a b : WC} (h : RW a b) : HW a ↔ HW b := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (HW_step h)
theorem HW_stop {a : WC} (h : dw a = none) : HW a := ⟨0, .stop h⟩
theorem neverW (S : WC → Prop) (h : ∀ a, S a → ¬ HW a ∨ ∃ b c, dw a = some b ∧ RW b c ∧ S c) : ∀ a, S a → ¬ HW a := by
  have back : ∀ {b c : WC}, RW b c → ∀ {n}, HaltsIn dw n b → ∃ k ≤ n, HaltsIn dw k c := by
    intro b c r
    induction r using ReflTransGen.head_induction_on with
    | refl => intro n hn; exact ⟨n, le_rfl, hn⟩
    | head e _ ih =>
      intro n hn
      cases hn with
      | stop e' => rw [e] at e'; cases e'
      | @next n _ _ e' hn => rw [e] at e'; cases e'; obtain ⟨k, h1, h2⟩ := ih hn; exact ⟨k, by omega, h2⟩
  have key : ∀ n a, S a → ¬ HaltsIn dw n a := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a ha hh
      rcases h a ha with h1 | ⟨b, c, h1, h2, h3⟩
      · exact h1 ⟨_, hh⟩
      · cases hh with
        | stop e => rw [h1] at e; cases e
        | @next n _ _ e hh =>
          rw [h1] at e; cases e
          obtain ⟨k, k1, k2⟩ := back h2 hh
          exact ih k (by omega) c h3 k2
  rintro a ha ⟨n, hn⟩
  exact key n a ha hn
theorem boW_not {c} (h : BoW c) : ¬ HW c := neverW BoW (fun a ha => by
  obtain ⟨d, h1, h2⟩ := boW_step ha; exact .inr ⟨d, d, h1, .refl, h2⟩) c h

/-! ### phase 1: the rank leads to a cut -/
theorem triW (d : D) : Good d → nD (c4 d) → BW (wv d) ∨ ∃ e, RW (wv d) (wv e) ∧ Good e ∧ nD (c4 e) ∧
    mu (wd e) ≤ mu (wd d) ∧ (Ai d → Ai e) ∧ st e = 18 ∧ rd e = 0 := by
  refine (InvImage.wf (fun d => rg (c4 d)) wellFounded_lt).induction (C := fun d => Good d → nD (c4 d) →
    BW (wv d) ∨ ∃ e, RW (wv d) (wv e) ∧ Good e ∧ nD (c4 e) ∧ mu (wd e) ≤ mu (wd d) ∧ (Ai d → Ai e) ∧ st e = 18 ∧ rd e = 0) d ?_
  intro d ih g hn
  by_cases h1 : st d = 18 ∧ rd d = 0
  · exact .inr ⟨d, .refl, g, hn, le_rfl, id, h1⟩
  by_cases h2 : Bo (c4 d)
  · exact .inl ⟨_, .refl, .inr (.inl (boW g h2))⟩
  have h3 : ¬ Ma (c4 d) := by
    cases d with
    | Rt q L R =>
      rintro ⟨_, h, h'⟩
      simp only [c4] at h h'
      have w : wl L R := g.w
      rw [h'] at w
      exact clr0 w h
    | Lt q L R =>
      rintro ⟨h0, h, h'⟩
      simp only [c4] at h0 h h'
      cases L with
      | nil => have := g.z rfl; subst h0; revert this; decide
      | cons s L => simp only [List.tail_cons] at h'; subst h'; exact clr0 (show clr s = true from g.w) h
  have h1' : ¬ ((c4 d).1 = 18 ∧ (c4 d).2.2.1 = 0) := by cases d <;> exact h1
  cases h : ds d with
  | none => exact .inl ⟨_, .refl, .inl (stopG g h)⟩
  | some e =>
    obtain ⟨y, r, q', hM, he⟩ := ds_c4 h
    have lt := rg_lt (L := (c4 d).2.1) (R := (c4 d).2.2.2) hM h1' h2 h3
    obtain ⟨g1, g2, g3, g4⟩ := stepG g h1 h
    rcases ih e (by show rg (c4 e) < rg (c4 d); rw [he]; exact lt) g1 (by rw [he]; exact nD_ap hn.1 hn.2) with h' | ⟨f, h4, h5, h6, h7, h8, h9⟩
    · exact .inl (.of (.single g2) h')
    · exact .inr ⟨f, .head g2 h4, h5, h6, h7.trans g3, fun h => h8 (g4 h), h9⟩

/-! ### after a cut at the edge, outside state A -/
def dn (d : D) : Option D := if st d = 18 then none else ds d
abbrev Rm := ReflTransGen fun a b => dn a = some b
def Bm (d : D) : Prop := ∃ e, Rm d e ∧ ds e = none
theorem Bm.of {d e} (h : Rm d e) (h' : Bm e) : Bm d := by obtain ⟨f, h1, h2⟩ := h'; exact ⟨f, h.trans h1, h2⟩
theorem Bm.st {d e} (h : dn d = some e) (h' : Bm e) : Bm d := .of (.single h) h'
theorem Bm.no {d} (h : ds d = none) : Bm d := ⟨d, .refl, h⟩
theorem runM {d e} (h : Rm d e) (g : Good d) : RW (wv d) (wv e) ∧ Good e := by
  induction h with
  | refl => exact ⟨.refl, g⟩
  | tail _ h ih =>
    unfold dn at h; split at h
    · cases h
    · next h1 => obtain ⟨g1, g2, _⟩ := stepG ih.2 (fun e => h1 e.1) h; exact ⟨ih.1.tail g2, g1⟩
theorem Bm.bw {d} (h : Bm d) (g : Good d) : BW (wv d) := by
  obtain ⟨e, h1, h2⟩ := h
  obtain ⟨r, g'⟩ := runM h1 g
  exact ⟨_, r, .inl (stopG g' h2)⟩


theorem balN (Y) : ∀ R, nrm R → ∀ ρ, true ∈ ρ → Bm (Rt 21 (rul ρ 0 0 ++ Y) R) ∨
    ∃ ρ' M22x18, nrm M22x18 ∧ true ∈ ρ' ∧ Rm (Rt 21 (rul ρ 0 0 ++ Y) R) (Rt 10 (10 :: (rul ρ' 0 0 ++ Y)) M22x18)
  | [], _, ρ, _ => .inl (.no rfl)
  | s :: R, hR, ρ, hρ => by
    have tb : ∀ s : Fin 18, s = 6 ∨ s = 7 ∨ s = 9 ∨ s = 10 ∨ M 21 s = none := by decide +kernel
    have go : ∀ b, dn (Rt 21 (rul ρ 0 0 ++ Y) (s :: R)) = some (Rt 21 (rul (b :: ρ) 0 0 ++ Y) R) → Bm (Rt 21 (rul ρ 0 0 ++ Y) (s :: R)) ∨
        ∃ ρ' M22x18, nrm M22x18 ∧ true ∈ ρ' ∧ Rm (Rt 21 (rul ρ 0 0 ++ Y) (s :: R)) (Rt 10 (10 :: (rul ρ' 0 0 ++ Y)) M22x18) := by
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

theorem nul (Z) : ∀ m R, nrm R → ∃ R4, nrm R4 ∧ Rm (Lt 15 (List.replicate m 0 ++ Z) (push 0 R)) (Lt 15 Z (push 0 R4))
  | 0, R, h => ⟨R, h, .refl⟩
  | m + 1, R, h => by
    obtain ⟨R4, h1, h2⟩ := nul Z m (push 0 R) (h.push 0)
    exact ⟨R4, h1, .head rfl h2⟩

theorem balT {Z : List (Fin 18)} (hZ : Z ≠ []) : ∀ R, nrm R → ∀ m, Bm (Rt 12 (List.replicate m 0 ++ Z) R) ∨
    ∃ R4, nrm R4 ∧ Rm (Rt 12 (List.replicate m 0 ++ Z) R) (Lt 15 Z (push 0 R4))
  | [], h, m => by obtain ⟨R4, h1, h2⟩ := nul Z m [] h; exact .inr ⟨R4, h1, .head rfl h2⟩
  | s :: R, hR, m => by
    have tb : ∀ s : Fin 18, s = 0 ∨ M 12 s = some (0, true, 12) ∨ M 12 s = none := by decide +kernel
    rcases tb s with rfl | h | h
    · obtain ⟨R4, h1, h2⟩ := nul Z m R hR.tail; exact .inr ⟨R4, h1, .head rfl h2⟩
    · have e : dn (Rt 12 (List.replicate m 0 ++ Z) (s :: R)) = some (Rt 12 (List.replicate (m + 1) 0 ++ Z) R) := by
        simp only [dn, st, ds, hd_cons, h, List.tail_cons]
        rw [push0 (by simp [hZ])]; rfl
      rcases balT hZ R hR.tail (m + 1) with h' | ⟨R4, h1, h2⟩
      · exact .inl (.st e h')
      · exact .inr ⟨R4, h1, .head e h2⟩
    · exact .inl (.no (stopR h))

theorem balJ {Z : List (Fin 18)} (hZ : Z ≠ []) : ∀ R, nrm R → ∀ J, Bm (Rt 11 (List.replicate J 12 ++ Z) R) ∨
    ∃ J' R4, nrm R4 ∧ Rm (Rt 11 (List.replicate J 12 ++ Z) R) (Lt 15 (List.replicate J' 12 ++ Z) (push 0 R4))
  | [], h, J => .inr ⟨J, [], h, .single rfl⟩
  | s :: R, hR, J => by
    have tb : ∀ s : Fin 18, s = 0 ∨ s = 12 ∨ M 11 s = some (0, true, 12) ∨ M 11 s = none := by decide +kernel
    have ne : List.replicate J 12 ++ Z ≠ [] := by simp [hZ]
    rcases tb s with rfl | rfl | h | h
    · exact .inr ⟨J, R, hR.tail, .single rfl⟩
    · have e : dn (Rt 11 (List.replicate J 12 ++ Z) (12 :: R)) = some (Rt 11 (List.replicate (J + 1) 12 ++ Z) R) := rfl
      rcases balJ hZ R hR.tail (J + 1) with h' | ⟨J', R4, h1, h2⟩
      · exact .inl (.st e h')
      · exact .inr ⟨J', R4, h1, .head e h2⟩
    · have e : dn (Rt 11 (List.replicate J 12 ++ Z) (s :: R)) = some (Rt 12 (List.replicate 1 0 ++ (List.replicate J 12 ++ Z)) R) := by
        simp only [dn, st, ds, hd_cons, h, List.tail_cons]
        rw [push0 ne]; rfl
      rcases balT ne R hR.tail 1 with h' | ⟨R4, h1, h2⟩
      · exact .inl (.st e h')
      · exact .inr ⟨J, R4, h1, .head e h2⟩
    · exact .inl (.no (stopR h))

def Dg (w : List (Fin 18)) : Prop := ∀ s ∈ w, s = 1 ∨ s = 2 ∨ s = 5

theorem balQ (Z : List (Fin 18)) : ∀ R, nrm R → ∀ w, Dg w → Bm (Rt 10 (w ++ 10 :: Z) R) ∨
    ∃ w' J R4, Dg w' ∧ nrm R4 ∧ Rm (Rt 10 (w ++ 10 :: Z) R) (Lt 15 (List.replicate J 12 ++ (w' ++ 10 :: Z)) (push 0 R4))
  | [], h, w, hw => .inr ⟨w, 0, [], hw, h, .single rfl⟩
  | s :: R, hR, w, hw => by
    have tb : ∀ s : Fin 18, s = 0 ∨ ((s = 1 ∨ s = 2 ∨ s = 5) ∧ M 10 s = some (s, true, 10) ∧ s ≠ 0) ∨ s = 12 ∨ s = 17 ∨
      M 10 s = some (0, true, 12) ∨ M 10 s = none := by decide +kernel
    have ne : w ++ 10 :: Z ≠ [] := by simp
    rcases tb s with rfl | ⟨h, h', h0⟩ | rfl | rfl | h | h
    · exact .inr ⟨w, 0, R, hw, hR.tail, .single rfl⟩
    · have e : dn (Rt 10 (w ++ 10 :: Z) (s :: R)) = some (Rt 10 ((s :: w) ++ 10 :: Z) R) := by
        simp only [dn, st, ds, hd_cons, h', List.tail_cons, push_ne h0]; rfl
      rcases balQ Z R hR.tail (s :: w) (by intro t ht; rcases List.mem_cons.1 ht with rfl | ht <;> [exact h; exact hw t ht]) with h' | ⟨w', J, R4, h1, h2, h3⟩
      · exact .inl (.st e h')
      · exact .inr ⟨w', J, R4, h1, h2, .head e h3⟩
    · have e : dn (Rt 10 (w ++ 10 :: Z) (12 :: R)) = some (Rt 11 (List.replicate 1 12 ++ (w ++ 10 :: Z)) R) := rfl
      rcases balJ ne R hR.tail 1 with h' | ⟨J, R4, h1, h2⟩
      · exact .inl (.st e h')
      · exact .inr ⟨w, J, R4, hw, h1, .head e h2⟩
    · have e : dn (Rt 10 (w ++ 10 :: Z) (17 :: R)) = some (Rt 12 (List.replicate 0 0 ++ (12 :: (w ++ 10 :: Z))) R) := rfl
      rcases balT (Z := 12 :: (w ++ 10 :: Z)) (by simp) R hR.tail 0 with h' | ⟨R4, h1, h2⟩
      · exact .inl (.st e h')
      · exact .inr ⟨w, 1, R4, hw, h1, .head e h2⟩
    · have e : dn (Rt 10 (w ++ 10 :: Z) (s :: R)) = some (Rt 12 (List.replicate 1 0 ++ (w ++ 10 :: Z)) R) := by
        simp only [dn, st, ds, hd_cons, h, List.tail_cons]
        rw [push0 ne]; rfl
      rcases balT ne R hR.tail 1 with h' | ⟨R4, h1, h2⟩
      · exact .inl (.st e h')
      · exact .inr ⟨w, 0, R4, hw, h1, .head e h2⟩
    · exact .inl (.no (stopR h))


/-! ### a clean run with rubbish on the right: what the weak machine does -/
variable {XR : List (Fin 18)} {K K' : ℕ}
/-- `x` is the image of the run: exact image, or one of the four steps of the cut of `M`, or a dead end of `M` -/
def Pw (a : WC) (x : D) : Prop := (Good x ∧ RW a (wv x)) ∨
  (∃ R, (x = Lt 19 [] (9 :: R) ∨ x = Lt 20 [] (6 :: 9 :: R) ∨ x = Rt 21 [] (6 :: 9 :: R) ∨ x = Rt 21 [6] (9 :: R)) ∧
    Good (Rt 21 [9, 6] R) ∧ RW a (wv (Rt 21 [9, 6] R))) ∨ ∃ s L R, x = Lt 19 (s :: L) R

def EW (a : WC) : Prop := ∃ e, RW a e ∧ dw e = none
theorem EW.bw {a} (h : EW a) : BW a := by obtain ⟨e, h1, h2⟩ := h; exact ⟨e, h1, .inl h2⟩
theorem Pw.stop {a x} (p : Pw a x) (h : ds x = none) (h19 : st x ≠ 19) : EW a := by
  rcases p with ⟨g, r⟩ | ⟨R, h' | h' | h' | h', _⟩ | ⟨s, L, R, rfl⟩
  · exact ⟨_, r, stopG g h⟩
  all_goals first | (subst h'; cases h) | exact absurd rfl h19

def S0 (XR : List (Fin 18)) (a : ℕ) (d : D) : D := sal [] XR a 1 d
theorem sal_b (XR a b d) : sal [] XR a b d = S0 XR a d := by cases d <;> simp [S0, sal]
theorem S0_st (a d) : st (S0 XR a d) = st d := by cases d <;> rfl

def P (XR : List (Fin 18)) (K K' : ℕ) (a0 : WC) (d : D) : Prop := ∃ a b, Inv [] XR K K' d a b ∧ Pw a0 (S0 XR a d)

theorem Pstep (hR : XR = [] ∨ hd XR ≠ 0) {a0 : WC} {d e : D} (h : dc d = some e) (p : P XR K K' a0 d) : (EW a0 ∧ XR ≠ []) ∨ P XR K K' a0 e := by
  obtain ⟨a, b, i, p⟩ := p
  have hok : okd d = true := by unfold dc at h; split at h <;> [assumption; cases h]
  have ncut : st d ≠ 19 ∨ ∃ R, d = Lt 19 [] R := by
    by_cases h1 : st d = 19
    · right
      cases d with
      | Rt q L R =>
        simp only [st] at h1; subst h1
        cases R with
        | nil => simp [okd] at hok
        | cons s R =>
          have h2 := dc_ds h
          by_cases h0 : s = 0
          · subst h0
            exfalso
            rcases p with ⟨g, _⟩ | ⟨R', h' | h' | h' | h', _⟩ | ⟨s, L, R, h'⟩
            · exact g.s.1 rfl
            all_goals cases h'
          · simp only [ds, hd_cons, tb_x 19 s (by decide) h0] at h2; cases h2
      | Lt q L R =>
        simp only [st] at h1; subst h1
        cases L with
        | nil => exact ⟨R, rfl⟩
        | cons s L =>
          exfalso
          have h2 := dc_ds h
          by_cases h0 : s = 0
          · subst h0; simp [okd] at hok
          · simp only [ds, hd_cons, tb_x 19 s (by decide) h0] at h2; cases h2
    · exact .inl h1
  rcases sal_step (.inl rfl) hR h i with hs | ⟨a', b', hs, i'⟩
  · rw [sal_b] at hs
    left
    refine ⟨?_, by rintro rfl; rw [show S0 [] a d = d by cases d <;> simp [S0, sal], dc_ds h] at hs; cases hs⟩
    rcases ncut with h1 | ⟨R, rfl⟩
    · exact p.stop hs (by rw [S0_st]; exact h1)
    · simp [S0, sal, ds, show M 19 0 = some (6, false, 20) from rfl] at hs
  · rw [sal_b, sal_b] at hs
    right
    refine ⟨a', b', i', ?_⟩
    generalize hx : S0 XR a d = x at p hs
    generalize S0 XR a' e = y at hs
    rcases p with ⟨g, r⟩ | ⟨R, h', g, r⟩ | ⟨s, L, R, rfl⟩
    · by_cases hc : st x = 18 ∧ rd x = 0
      · cases x with
        | Lt q L R =>
          obtain ⟨h1, h2⟩ := hc
          simp only [st, rd] at h1 h2; subst h1
          cases L with
          | nil =>
            have : y = Lt 19 [] (9 :: R) := (Option.some.inj hs).symm
            exact .inr (.inl ⟨R, .inl this, cutE_good g, r.tail (cutE R)⟩)
          | cons s L =>
            simp only [hd_cons] at h2; subst h2
            have : y = Lt 19 L (9 :: R) := (Option.some.inj hs).symm
            cases L with
            | nil => exact absurd (show clr 0 = true from g.w) (by decide)
            | cons s L => exact .inr (.inr ⟨s, L, _, this⟩)
        | Rt q L R =>
          obtain ⟨h1, h2⟩ := hc
          simp only [st, rd] at h1 h2; subst h1
          have : y = Lt 19 L (9 :: R.tail) := by
            simp only [ds, h2] at hs; exact (Option.some.inj hs).symm
          cases L with
          | nil => exact absurd (show clr (hd R) = true from g.w) (by rw [h2]; decide)
          | cons s L => exact .inr (.inr ⟨s, L, _, this⟩)
      · obtain ⟨g1, g2, _⟩ := stepG g hc hs
        exact .inl ⟨g1, r.tail g2⟩
    · rcases h' with rfl | rfl | rfl | rfl
      · exact .inr (.inl ⟨R, .inr (.inl (Option.some.inj hs).symm), g, r⟩)
      · exact .inr (.inl ⟨R, .inr (.inr (.inl (Option.some.inj hs).symm)), g, r⟩)
      · exact .inr (.inl ⟨R, .inr (.inr (.inr (Option.some.inj hs).symm)), g, r⟩)
      · have : y = Rt 21 [9, 6] R := (Option.some.inj hs).symm
        subst this; exact .inl ⟨g, r⟩
    · exfalso
      rcases ncut with h1 | ⟨R', rfl⟩
      · apply h1; have := S0_st (XR := XR) a d; rw [hx] at this; exact this.symm
      · simp [S0, sal] at hx

theorem Prun (hR : XR = [] ∨ hd XR ≠ 0) {a0 : WC} {d e : D} (h : d ⟶* e) (p : P XR K K' a0 d) : (EW a0 ∧ XR ≠ []) ∨ P XR K K' a0 e := by
  induction h with
  | refl => exact .inr p
  | tail _ h ih => rcases ih with h' | p <;> [exact .inl h'; exact Pstep hR h p]

theorem Pstop (hR : XR = [] ∨ hd XR ≠ 0) {a0 : WC} {d : D} (p : P XR K K' a0 d) (h : ds d = none) (hok : okd d = true) (h19 : st d ≠ 19) : EW a0 := by
  obtain ⟨a, b, i, p⟩ := p
  have := sal_stop (.inl rfl) hR h hok i
  rw [sal_b] at this
  exact p.stop this (by rw [S0_st]; exact h19)

/-- a clean configuration that is not in state 21 is the exact image -/
theorem Pexact {a0 : WC} {d : D} (p : P XR K K' a0 d) (h : st d ≠ 19 ∧ st d ≠ 20 ∧ st d ≠ 21) :
    ∃ a b, Inv [] XR K K' d a b ∧ Good (S0 XR a d) ∧ RW a0 (wv (S0 XR a d)) := by
  obtain ⟨a, b, i, p⟩ := p
  rw [← S0_st (XR := XR) a d] at h
  refine ⟨a, b, i, ?_⟩
  rcases p with p | ⟨R, h' | h' | h' | h', _⟩ | ⟨s, L, R, h'⟩
  · exact p
  all_goals rw [h'] at h; revert h; simp [st]

/-! ### program `n` halts, with the final state -/
theorem finale13 {ρ n J t} (hn : 1 ≤ n) (ht : t ≤ cap ρ) (h : (runGo (parse (text n)) (q0 n J) 0 0 t).isSome) :
    ∃ e, Ovf ρ n J t ⟶* e ∧ okd e = true ∧ ds e = none ∧ st e ≠ 19 := by
  obtain ⟨k, hk, b0, hb0, a⟩ := debut (ρ := ρ) (J := J) (t := t) hn
  have ok : Ok 0 0 (q0 n J) := by
    unfold q0; split
    · refine ⟨fun h => ?_, fun _ _ => ⟨_, _, List.replicate_succ, .inl rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
      have := List.eq_of_mem_replicate (List.mem_of_mem_tail h); cases this
    · refine ⟨fun h => ?_, fun _ _ => ⟨_, _, rfl, .inr rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
      have := List.eq_of_mem_replicate h; cases this
  have r := course ρ 11 (.inr rfl) k (text n) 0 t ht t 0 0 (q0 n J) (by omega) ok
  obtain ⟨⟨T, d⟩, hr⟩ := Option.isSome_iff_exists.1 h
  rw [hr] at r
  obtain ⟨_, _, r3⟩ := r
  exact ⟨_, one hb0 (a.trans (r3.trans (iL 13 _ (fa_rep (by decide) k) _ _))), rfl, rfl, by simp [st]⟩

/-! ### contact -/
theorem contactW (hR : XR = [] ∨ hd XR ≠ 0) {a0 : WC} {n : ℕ} (hn : 1 ≤ n) (hX : XR ≠ []) (ρ : List Bool) (t J : ℕ)
    (hρ : true ∈ ρ) (ht : t ≤ cap ρ) (hJ : JO n t J) (p : P XR K K' a0 (Ovf ρ n (J + S t n) t)) (hk : t ≤ K + 1) : BW a0 := by
  by_cases ha : acts n t
  · obtain ⟨e, f1, f2, f3, f4⟩ := finale13 (ρ := ρ) (J := J + S t n) hn ht ((fin_iff hn hJ).2 ha)
    rcases Prun hR f1 p with h | p
    · exact h.1.bw
    · exact (Pstop hR p f3 f2 f4).bw
  obtain ⟨J', j, b1, hb, g1, g2⟩ := pas_etape hn hρ ht hJ ha
  obtain ⟨o1, o2, o3⟩ := suiv_ok hρ ht
  by_cases hT : Tous (ρ.findIdx id) n (suiv ρ t).2
  · obtain ⟨e, k1, k2, k3⟩ := g1 hT
    rcases Prun hR (one hb k1) p with h | p
    · exact h.1.bw
    obtain ⟨_, _, i', _⟩ := id p
    rcases Prun hR k2 p with h | p2
    · exact h.1.bw
    have s1 : (suiv ρ t).2 ≤ t + 1 := by unfold suiv; split <;> simp
    have le : (suiv ρ t).2 ≤ K + 1 := by
      have big : ∀ T, Large e T → T ≤ K := by
        rintro T ⟨q, ρ1, T1, t1, c, R, rfl, h2, h3⟩
        have := i'.cr hX
        simp only [wd, List.reverse_cons, List.append_assoc] at this
        have := tw_ge R.reverse ([c] ++ rul ρ1 T1 t1) (by
          intro s hs; have := h2 s (by simpa using hs); simp [brd, this.1, this.2])
        rw [List.length_reverse] at this; omega
      rcases k3 with h | h
      · have := big _ h; omega
      · have := big _ h; omega
    exact contactW hR hn hX _ _ J' o1 o3 j p2 le
  · obtain ⟨e, k1, L, R, s, hs, rfl⟩ := g2 hT
    rcases Prun hR (one hb k1) p with h | p
    · exact h.1.bw
    · obtain ⟨a, b, _, g, r⟩ := Pexact p (by simp [st])
      refine ⟨_, r, .inr (.inl (boW g (.inr ⟨rfl, .inr ⟨rfl, ?_⟩⟩)))⟩
      rcases hs with rfl | rfl <;> simp [S0, sal, c4]
termination_by (K + 2 - cap ρ, cap ρ - t)
decreasing_by
  unfold suiv
  split
  · exact Prod.Lex.right _ (by simp only; omega)
  · exact Prod.Lex.left _ _ (by simp only [cap_app]; omega)
end Fb
end M22x18
