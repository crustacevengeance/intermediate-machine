import IntermediateMachine.M22x18.Lemma1
import IntermediateMachine.M22x18.Rank
/-! DIRT: a clean tape surrounded by dirt `XL`, `XR` (beyond blanks). The dirty run follows the clean run,
or halts at the first contact; the distance from the edge to each piece of dirt is constant. -/
namespace M22x18
open D Relation

/-- `a` blanks, then the dirt; nothing if there is no dirt -/
def gp (a : ℕ) (X : List (Fin 18)) : List (Fin 18) := match X with
  | [] => []
  | x :: X => List.replicate a 0 ++ x :: X
@[simp] theorem gp_nil (a) : gp a [] = [] := rfl
theorem gp_zero (X) : gp 0 X = X := by cases X <;> rfl
theorem gp_succ (a) {X} (h : X ≠ []) : gp (a + 1) X = 0 :: gp a X := by
  cases X with
  | nil => exact absurd rfl h
  | cons x X => simp [gp, List.replicate_succ]

/-- 1 if writing `y` at the end leaves no trace -/
def dl (y : Fin 18) (B : List (Fin 18)) : ℕ := if y = 0 ∧ B = [] then 1 else 0
theorem push_gp (y B b X) : push y (B ++ gp b X) = push y B ++ gp (b + dl y B) X := by
  by_cases hy : y = 0
  · subst hy
    cases B with
    | cons c B => simp [push, dl]
    | nil =>
      cases X with
      | nil => rfl
      | cons x X =>
        rw [show dl 0 [] = 1 from rfl, gp_succ b (by simp)]
        cases b <;> simp [push, gp, List.replicate_succ]
  · simp [push_ne hy, dl, hy]

def sal (XL XR : List (Fin 18)) (a b : ℕ) : D → D
  | Rt q L R => Rt q (L ++ gp b XL) (R ++ gp a XR)
  | Lt q L R => Lt q (L ++ gp b XL) (R ++ gp a XR)

/-! ### the edge -/
def brd (s : Fin 18) : Bool := s == 10 || s == 11
def tw : List (Fin 18) → ℕ
  | [] => 0
  | s :: L => bif brd s then 0 else tw L + 1
def Br (W : List (Fin 18)) : Prop := ∃ s ∈ W, brd s = true
theorem tw_cell (A B) {s y : Fin 18} (h : brd y = brd s) : tw (A ++ y :: B) = tw (A ++ s :: B) := by
  induction A with
  | nil => simp [tw, h]
  | cons c A ih => simp [tw, ih]
theorem tw_app (A B) (h : Br A) : tw (A ++ B) = tw A := by
  induction A with
  | nil => obtain ⟨_, h, _⟩ := h; simp at h
  | cons c A ih =>
    cases hc : brd c with
    | true => simp [tw, hc]
    | false =>
      obtain ⟨s, h1, h2⟩ := h
      rcases List.mem_cons.1 h1 with rfl | h1
      · rw [hc] at h2; cases h2
      · simp [tw, hc, ih ⟨s, h1, h2⟩]
theorem tw_ge (A B) (h : ∀ s ∈ A, brd s = false) : A.length ≤ tw (A ++ B) := by
  induction A with
  | nil => simp
  | cons c A ih => simp [tw, h c (by simp)]; exact ih fun s hs => h s (by simp [hs])
theorem Br.rev {W} (h : Br W) : Br W.reverse := by obtain ⟨s, h1, h2⟩ := h; exact ⟨s, by simpa using h1, h2⟩

/-- effect of rewriting a cell: `s` becomes `y`, forgotten at the end -/
theorem wcell (A B) {s y : Fin 18} (h : brd y = brd s) (hb : Br (A ++ s :: B)) :
    tw (A ++ push y B) = tw (A ++ s :: B) ∧ tw (A ++ push y B).reverse + dl y B = tw (A ++ s :: B).reverse ∧ Br (A ++ push y B) := by
  by_cases hy : y = 0 ∧ B = []
  · obtain ⟨rfl, rfl⟩ := hy
    have hs : brd s = false := h.symm
    have hA : Br A := by
      obtain ⟨t, h1, h2⟩ := hb
      rcases List.mem_append.1 h1 with h1 | h1
      · exact ⟨t, h1, h2⟩
      · obtain rfl : t = s := by simpa using h1
        rw [hs] at h2; cases h2
    refine ⟨?_, ?_, ?_⟩
    · rw [tw_app A [s] hA]; simp [push]
    · simp [push, dl, tw, hs]
    · simpa [push] using hA
  · have e : push y B = y :: B := by
      by_cases h0 : y = 0
      · subst h0; cases B with
        | nil => simp at hy
        | cons => rfl
      · exact push_ne h0 B
    have e2 : dl y B = 0 := by simp only [dl, hy, ite_false]
    rw [e, e2]
    refine ⟨tw_cell A B h, ?_, ?_⟩
    · simpa using tw_cell B.reverse A.reverse h
    · obtain ⟨t, h1, h2⟩ := hb
      rcases List.mem_append.1 h1 with h1 | h1
      · exact ⟨t, by simp [h1], h2⟩
      · rcases List.mem_cons.1 h1 with rfl | h1
        · exact ⟨y, by simp, h.trans h2⟩
        · exact ⟨t, by simp [h1], h2⟩

def wd : D → List (Fin 18)
  | Rt _ L R => R.reverse ++ L
  | Lt _ L R => R.reverse ++ L

structure Inv (XL XR : List (Fin 18)) (K K' : ℕ) (d : D) (a b : ℕ) : Prop where
  r : 1 ≤ a ∨ ∃ q L, (q = 5 ∨ q = 16) ∧ d = Rt q L []
  l : 1 ≤ b ∨ ∃ q R, (q = 19 ∨ q = 20) ∧ d = Lt q [] R
  br : Br (wd d)
  cr : XR ≠ [] → tw (wd d) + a = K
  cl : XL ≠ [] → tw (wd d).reverse + b = K'

/-! ### facts about the table -/
theorem tb_brd {q s y r q'} (h : M q s = some (y, r, q')) : brd y = brd s := by
  have : ∀ (q : Fin 22) (s : Fin 18), (M q s).all (fun z => brd z.1 == brd s) = true := by decide +kernel
  have := this q s; rw [h] at this; simpa using this
theorem tb_r {q y r q'} (h : M q 0 = some (y, r, q')) (hq : ¬ (q = 8 ∨ q = 18 ∨ q = 19 ∨ q = 20)) :
    (y = 0 ∧ r = false) ∨ (y ≠ 0 ∧ r = true ∧ (q' = 5 ∨ q' = 16)) := by
  have : ∀ (q : Fin 22), ¬ (q = 8 ∨ q = 18 ∨ q = 19 ∨ q = 20) →
    (M q 0).all (fun z => decide ((z.1 = 0 ∧ z.2.1 = false) ∨ (z.1 ≠ 0 ∧ z.2.1 = true ∧ (z.2.2 = 5 ∨ z.2.2 = 16)))) = true := by decide +kernel
  have := this q hq; rw [h] at this; simpa using this
theorem tb_l {q y r q'} (h : M q 0 = some (y, r, q')) (hq : q = 8 ∨ q = 18 ∨ q = 19 ∨ q = 20) :
    (y = 0 ∧ r = true) ∨ (y ≠ 0 ∧ r = false ∧ (q' = 19 ∨ q' = 20)) := by
  have : ∀ (q : Fin 22), (q = 8 ∨ q = 18 ∨ q = 19 ∨ q = 20) →
    (M q 0).all (fun z => decide ((z.1 = 0 ∧ z.2.1 = true) ∨ (z.1 ≠ 0 ∧ z.2.1 = false ∧ (z.2.2 = 19 ∨ z.2.2 = 20)))) = true := by decide +kernel
  have := this q hq; rw [h] at this; simpa using this
theorem tb_x : ∀ (q : Fin 22) (s : Fin 18), (q = 5 ∨ q = 16 ∨ q = 19 ∨ q = 20) → s ≠ 0 → M q s = none := by decide +kernel

/-- reading at the right / left end: the dirt is touched (halt) or a blank is read -/
theorem lire {X : List (Fin 18)} (hX : X = [] ∨ hd X ≠ 0) (a : ℕ) :
    (a = 0 ∧ hd (gp a X) ≠ 0) ∨ (hd (gp a X) = 0 ∧ (X = [] ∨ 1 ≤ a ∧ (gp a X).tail = gp (a - 1) X)) := by
  rcases hX with rfl | hX
  · exact .inr ⟨rfl, .inl rfl⟩
  · cases a with
    | zero => exact .inl ⟨rfl, by rwa [gp_zero]⟩
    | succ a =>
      have : X ≠ [] := by rintro rfl; exact hX rfl
      rw [gp_succ a this]; exact .inr ⟨rfl, .inr ⟨by omega, rfl⟩⟩

variable {XL XR : List (Fin 18)} {K K' : ℕ}

set_option maxHeartbeats 2000000 in
theorem sal_step (hL : XL = [] ∨ hd XL ≠ 0) (hR : XR = [] ∨ hd XR ≠ 0) {d e : D} (h : dc d = some e) {a b : ℕ}
    (i : Inv XL XR K K' d a b) :
    ds (sal XL XR a b d) = none ∨ ∃ a' b', ds (sal XL XR a b d) = some (sal XL XR a' b' e) ∧ Inv XL XR K K' e a' b' := by
  have hok : okd d = true := by unfold dc at h; split at h <;> [assumption; cases h]
  have hs := dc_ds h
  obtain ⟨i1, i2, i3, i4, i5⟩ := i
  cases d with
  | Rt q L R =>
    have b1 : 1 ≤ b := i2.resolve_right (by rintro ⟨_, _, _, h⟩; cases h)
    cases R with
    | cons s R =>
      have a1 : 1 ≤ a := i1.resolve_right (by rintro ⟨_, _, _, h⟩; cases h)
      simp only [ds, hd_cons, List.tail_cons] at hs
      simp only [sal, ds, List.cons_append, hd_cons, List.tail_cons]
      simp only [wd, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at i3 i4 i5
      rcases hM : M q s with _ | ⟨y, _ | _, q'⟩ <;> rw [hM] at hs <;> simp only [Option.some.injEq, reduceCtorEq] at hs <;> subst hs
      · have w := wcell L.reverse R (tb_brd hM) (s := s) (y := y) (by simpa using i3.rev)
        simp only [List.reverse_append, List.reverse_cons, List.reverse_reverse, List.append_assoc, List.cons_append, List.nil_append] at w i5
        refine .inr ⟨a + dl y R, b, by simp [push_gp], .inl (by omega), .inl b1, by simpa [wd] using w.2.2.rev, fun h => ?_, fun h => ?_⟩
        · have := i4 h; have := w.2.1; simp only [wd]; omega
        · have := i5 h; have := w.1; simp only [wd, List.reverse_append, List.reverse_reverse]; omega
      · have w := wcell R.reverse L (tb_brd hM) (s := s) (y := y) i3
        refine .inr ⟨a, b + dl y L, by simp [push_gp], .inl a1, .inl (by omega), w.2.2, fun h => ?_, fun h => ?_⟩
        · have := i4 h; have := w.1; simp only [wd]; omega
        · have := i5 h; have := w.2.1; simp only [wd]; omega
    | nil =>
      have hq : ¬ (q = 8 ∨ q = 18 ∨ q = 19 ∨ q = 20) := by simpa [okd, and_assoc] using hok
      simp only [ds, hd_nil, List.tail_nil] at hs
      simp only [sal, ds, List.nil_append]
      simp only [wd, List.reverse_nil, List.nil_append] at i3 i4 i5
      rcases lire hR a with ⟨rfl, h0⟩ | ⟨h0, h1⟩
      · left
        obtain ⟨q1, L1, h1, h2⟩ := i1.resolve_left (by omega)
        cases h2
        rw [tb_x q _ (by tauto) h0]
      · right
        rw [h0]
        rcases hM : M q 0 with _ | ⟨y, r, q'⟩
        · rw [hM] at hs; cases hs
        rw [hM] at hs
        have hby := tb_brd hM
        rcases tb_r hM hq with ⟨rfl, rfl⟩ | ⟨hy, rfl, hq'⟩ <;> simp only [Option.some.injEq] at hs <;> subst hs
        · rcases h1 with rfl | ⟨h1, h2⟩
          · exact ⟨1, b, by simp [sal, push], .inl le_rfl, .inl b1, by simpa [wd, push] using i3, fun h => absurd rfl h,
              fun h => by simpa [wd, push] using i5 h⟩
          · refine ⟨a, b, ?_, .inl h1, .inl b1, by simpa [wd, push] using i3, fun h => by simpa [wd, push] using i4 h,
              fun h => by simpa [wd, push] using i5 h⟩
            have := push_gp 0 [] (a - 1) XR
            simp only [List.nil_append] at this
            simp only [h2, this, show dl 0 [] = 1 from rfl, Nat.sub_add_cancel h1, sal]
        · have e1 : brd y = false := hby
          refine ⟨a - 1, b, ?_, .inr ⟨q', _, hq', rfl⟩, .inl b1, ?_, fun h => ?_, fun h => ?_⟩
          · have : (gp a XR).tail = gp (a - 1) XR := by
              rcases h1 with rfl | h1
              · rfl
              · exact h1.2
            simp [sal, push_ne hy, this]
          · obtain ⟨t, h3, h4⟩ := i3; exact ⟨t, by simp [wd, push_ne hy, h3], h4⟩
          · have := i4 h; have := (h1.resolve_left h).1
            simp only [wd, push_ne hy, List.reverse_nil, List.nil_append, tw, e1, Bool.cond_false]; omega
          · have := i5 h
            simp only [wd, push_ne hy, List.reverse_nil, List.nil_append, List.reverse_cons, tw_app _ _ i3.rev]; omega
  | Lt q L R =>
    have a1 : 1 ≤ a := i1.resolve_right (by rintro ⟨_, _, _, h⟩; cases h)
    cases L with
    | cons s L =>
      have b1 : 1 ≤ b := i2.resolve_right (by rintro ⟨_, _, _, h⟩; cases h)
      simp only [ds, hd_cons, List.tail_cons] at hs
      simp only [sal, ds, List.cons_append, hd_cons, List.tail_cons]
      simp only [wd] at i3 i4 i5
      rcases hM : M q s with _ | ⟨y, _ | _, q'⟩ <;> rw [hM] at hs <;> simp only [Option.some.injEq, reduceCtorEq] at hs <;> subst hs
      · have w := wcell L.reverse R (tb_brd hM) (s := s) (y := y) (by simpa using i3.rev)
        simp only [List.reverse_append, List.reverse_cons, List.reverse_reverse, List.append_assoc, List.cons_append, List.nil_append] at w i5
        refine .inr ⟨a + dl y R, b, by simp [push_gp], .inl (by omega), .inl b1, by simpa [wd] using w.2.2.rev, fun h => ?_, fun h => ?_⟩
        · have := i4 h; have := w.2.1; simp only [wd]; omega
        · have := i5 h; have := w.1; simp only [wd, List.reverse_append, List.reverse_reverse]; omega
      · have w := wcell R.reverse L (tb_brd hM) (s := s) (y := y) i3
        refine .inr ⟨a, b + dl y L, by simp [push_gp], .inl a1, .inl (by omega), w.2.2, fun h => ?_, fun h => ?_⟩
        · have := i4 h; have := w.1; simp only [wd]; omega
        · have := i5 h; have := w.2.1; simp only [wd]; omega
    | nil =>
      have hq : q = 8 ∨ q = 18 ∨ q = 19 ∨ q = 20 := by simpa [okd, or_assoc] using hok
      simp only [ds, hd_nil, List.tail_nil] at hs
      simp only [sal, ds, List.nil_append]
      simp only [wd, List.append_nil, List.reverse_reverse] at i3 i4 i5
      rcases lire hL b with ⟨rfl, h0⟩ | ⟨h0, h1⟩
      · left
        obtain ⟨q1, L1, h1, h2⟩ := i2.resolve_left (by omega)
        cases h2
        rw [tb_x q _ (by tauto) h0]
      · right
        rw [h0]
        rcases hM : M q 0 with _ | ⟨y, r, q'⟩
        · rw [hM] at hs; cases hs
        rw [hM] at hs
        have hby := tb_brd hM
        rcases tb_l hM hq with ⟨rfl, rfl⟩ | ⟨hy, rfl, hq'⟩ <;> simp only [Option.some.injEq] at hs <;> subst hs
        · rcases h1 with rfl | ⟨h1, h2⟩
          · exact ⟨a, 1, by simp [sal, push], .inl a1, .inl le_rfl, by simpa [wd, push] using i3, fun h => by simpa [wd, push] using i4 h,
              fun h => absurd rfl h⟩
          · refine ⟨a, b, ?_, .inl a1, .inl h1, by simpa [wd, push] using i3, fun h => by simpa [wd, push] using i4 h,
              fun h => by simpa [wd, push] using i5 h⟩
            have := push_gp 0 [] (b - 1) XL
            simp only [List.nil_append] at this
            simp only [h2, this, show dl 0 [] = 1 from rfl, Nat.sub_add_cancel h1, sal]
        · have e1 : brd y = false := hby
          refine ⟨a, b - 1, ?_, .inl a1, .inr ⟨q', _, hq', rfl⟩, ?_, fun h => ?_, fun h => ?_⟩
          · have : (gp b XL).tail = gp (b - 1) XL := by
              rcases h1 with rfl | h1
              · rfl
              · exact h1.2
            simp [sal, push_ne hy, this]
          · obtain ⟨t, h3, h4⟩ := i3; exact ⟨t, by simp [wd, push_ne hy] at h3 ⊢; exact .inl h3, h4⟩
          · have := i4 h
            simp only [wd, push_ne hy, List.append_nil, List.reverse_cons, tw_app _ _ i3]; omega
          · have := i5 h; have := (h1.resolve_left h).1
            simp only [wd, push_ne hy, List.append_nil, List.reverse_reverse, tw, e1, Bool.cond_false]; omega

abbrev Rs := ReflTransGen fun a b => ds a = some b
/-- the dirty run reaches a halt -/
def Ar (d : D) : Prop := ∃ e, Rs d e ∧ ds e = none

theorem sal_run (hL : XL = [] ∨ hd XL ≠ 0) (hR : XR = [] ∨ hd XR ≠ 0) {d e : D} (h : d ⟶* e) {a b : ℕ} (i : Inv XL XR K K' d a b) :
    Ar (sal XL XR a b d) ∨ ∃ a' b', Rs (sal XL XR a b d) (sal XL XR a' b' e) ∧ Inv XL XR K K' e a' b' := by
  induction h with
  | refl => exact .inr ⟨a, b, .refl, i⟩
  | tail _ h ih =>
    rcases ih with ih | ⟨a', b', r, i⟩
    · exact .inl ih
    · rcases sal_step hL hR h i with h | ⟨a2, b2, h, i⟩
      · exact .inl ⟨_, r, h⟩
      · exact .inr ⟨a2, b2, r.tail h, i⟩

theorem sal_stop (hL : XL = [] ∨ hd XL ≠ 0) (hR : XR = [] ∨ hd XR ≠ 0) {d : D} (h : ds d = none) (hok : okd d = true) {a b : ℕ}
    (i : Inv XL XR K K' d a b) : ds (sal XL XR a b d) = none := by
  cases d with
  | Rt q L R =>
    have hM : M q (hd R) = none := by
      simp only [ds] at h; rcases hM : M q (hd R) with _ | ⟨y, _ | _, q'⟩ <;> rw [hM] at h <;> first | rfl | cases h
    have : M q (hd (R ++ gp a XR)) = none := by
      cases R with
      | cons s R => exact hM
      | nil =>
        rcases lire hR a with ⟨rfl, h0⟩ | ⟨h0, _⟩
        · obtain ⟨q1, L1, h1, h2⟩ := i.r.resolve_left (by omega)
          cases h2
          exact tb_x q _ (by tauto) h0
        · rw [List.nil_append, h0]; exact hM
    simp only [sal, ds, this]
  | Lt q L R =>
    have hM : M q (hd L) = none := by
      simp only [ds] at h; rcases hM : M q (hd L) with _ | ⟨y, _ | _, q'⟩ <;> rw [hM] at h <;> first | rfl | cases h
    have : M q (hd (L ++ gp b XL)) = none := by
      cases L with
      | cons s R => exact hM
      | nil =>
        rcases lire hL b with ⟨rfl, h0⟩ | ⟨h0, _⟩
        · obtain ⟨q1, L1, h1, h2⟩ := i.l.resolve_left (by omega)
          cases h2
          exact tb_x q _ (by tauto) h0
        · rw [List.nil_append, h0]; exact hM
    simp only [sal, ds, this]
end M22x18
