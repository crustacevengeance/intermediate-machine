import IntermediateMachine.M22x18.Lemma2
/-! THE WEAK MACHINE, part 1: the table `Wt` (22 x 18 without the states 7 and 8, state names of the 22 x 18 machine), the left background
... _ i _ i, and the step-by-step correspondence with the 22 x 18 machine `M`. -/
namespace M22x18
open D Relation IntermediateMachine

/-- the weak table, with the state names of `M` -/
def Wt : TM 22 17 := fun q s => if q = 18 ∧ s = 0 then some (9, true, 21) else M q s

namespace Fb
abbrev Str := ℕ → Fin 18
def cons (s : Fin 18) (f : Str) : Str := fun n => Nat.casesOn n s f
def tl (f : Str) : Str := fun n => f (n + 1)
@[simp] theorem cons_zero (s f) : cons s f 0 = s := rfl
@[simp] theorem tl_cons (s f) : tl (cons s f) = f := rfl
@[simp] theorem cons_eta (f : Str) : cons (f 0) (tl f) = f := by funext n; cases n <;> rfl
def bk : Str := fun n => if n % 2 = 0 then 0 else 6
theorem bk_eq : bk = cons 0 (cons 6 bk) := by
  funext n
  rcases n with _ | _ | n
  · rfl
  · rfl
  · show (if (n + 2) % 2 = 0 then _ else _) = if n % 2 = 0 then _ else _
    rw [Nat.add_mod_right]
/-- the left half-tape `L`, then the background -/
def app : List (Fin 18) → Str
  | [] => bk
  | s :: L => cons s (app L)
theorem app_hd (L) : app L 0 = hd L := by cases L <;> rfl

/-- (state, infinite left half, right half whose first cell is read) -/
abbrev WC := Fin 22 × Str × List (Fin 18)
def dw (c : WC) : Option WC := match Wt c.1 (hd c.2.2) with
  | none => none
  | some (y, true, q') => some (q', cons y c.2.1, c.2.2.tail)
  | some (y, false, q') => some (q', tl c.2.1, push (c.2.1 0) (push y c.2.2.tail))
def wv : D → WC
  | Rt q L R => (q, app L, R)
  | Lt q L R => (q, tl (app L), push (app L 0) R)
abbrev RW := ReflTransGen fun a b => dw a = some b

def st : D → Fin 22 | Rt q _ _ => q | Lt q _ _ => q
def rd : D → Fin 18 | Rt _ _ R => hd R | Lt _ L _ => hd L
def clr (s : Fin 18) : Bool := s == 6 || s == 7 || s == 8 || s == 9
theorem clr0 {s} (h : clr s = true) : s ≠ 0 := by rintro rfl; cases h

/-- the leftmost cell is a ruler cell -/
def wl : List (Fin 18) → List (Fin 18) → Prop
  | [], R => clr (hd R) = true
  | [s], _ => clr s = true
  | _ :: b :: L, R => wl (b :: L) R
theorem wl_ne {L R} (R') (h : L ≠ []) (w : wl L R) : wl L R' := by
  induction L with
  | nil => exact absurd rfl h
  | cons s L ih => cases L with
    | nil => exact w
    | cons b L => exact ih (by simp) w
theorem wl_cons (s) {L R} (R') (h : L ≠ []) (w : wl L R) : wl (s :: L) R' := by
  cases L with
  | nil => exact absurd rfl h
  | cons b L => exact (wl_ne R' h w : wl (b :: L) R')
theorem wl_tail {s L R} (R') (h : L ≠ []) (w : wl (s :: L) R) : wl L R' := by
  cases L with
  | nil => exact absurd rfl h
  | cons b L => exact wl_ne R' h (show wl (b :: L) R from w)

def WL : D → Prop | Rt _ L R => wl L R | Lt _ L R => wl L R
/-- the head is left of the last ruler cell only in the states 8, 14, 18 -/
def Zo : D → Prop | Rt _ _ _ => True | Lt q L _ => L = [] → q = 8 ∨ q = 14 ∨ q = 18
structure Good (x : D) : Prop where
  w : WL x
  z : Zo x
  s : st x ≠ 19 ∧ st x ≠ 20

/-! ### facts read in the table -/
theorem t_cl {q s y r q'} (h : M q s = some (y, r, q')) (hs : clr s = true) : clr y = true ∧ (r = false → q' = 8 ∨ q' = 14 ∨ q' = 18) := by
  have : ∀ (q : Fin 22) (s : Fin 18), clr s = true → (M q s).all (fun z => clr z.1 && (z.2.1 || decide (z.2.2 = 8 ∨ z.2.2 = 14 ∨ z.2.2 = 18))) = true := by decide +kernel
  have := this q s hs; rw [h] at this
  simp only [Option.all_some, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1, fun e => this.2.resolve_left (by simp [e])⟩
theorem t_19 {q s y r q'} (h : M q s = some (y, r, q')) (hc : ¬ (q = 18 ∧ s = 0)) (hq : q ≠ 19 ∧ q ≠ 20) : q' ≠ 19 ∧ q' ≠ 20 := by
  have : ∀ (q : Fin 22) (s : Fin 18), ¬ (q = 18 ∧ s = 0) → q ≠ 19 ∧ q ≠ 20 → (M q s).all (fun z => decide (z.2.2 ≠ 19 ∧ z.2.2 ≠ 20)) = true := by decide +kernel
  have := this q s hc hq; rw [h] at this; simpa using this
theorem t_18 {q s y r q'} (h : M q s = some (y, r, q')) (e : q' = 18) : r = false ∧ (brd y = true ∨ q = 18 ∧ clr y = true) := by
  have : ∀ (q : Fin 22) (s : Fin 18), (M q s).all (fun z => !(z.2.2 == 18) || (!z.2.1 && (brd z.1 || (q == 18 && clr z.1)))) = true := by decide +kernel
  have := this q s; rw [h] at this; subst e; simpa using this

/-! ### a measure of the inner cuts (state A on a blank inside the written part), and what is on the right of state A -/
def nc : List (Fin 18) → ℕ | [] => 0 | s :: W => (if clr s = true then 0 else 1) + nc W
/-- number of non-ruler cells on the left of the last border; the tape is read from right to left -/
def mu : List (Fin 18) → ℕ | [] => 0 | s :: W => if brd s = true then nc W else mu W
theorem nc_cell (A B) {s y : Fin 18} (h : clr s = true → clr y = true) : nc (A ++ y :: B) ≤ nc (A ++ s :: B) := by
  induction A with
  | nil => simp only [List.nil_append, nc]; split <;> split <;> simp_all
  | cons c A ih => simp only [List.cons_append, nc]; omega
theorem mu_cell (A B) {s y : Fin 18} (hb : brd y = brd s) (h : clr s = true → clr y = true) : mu (A ++ y :: B) ≤ mu (A ++ s :: B) := by
  induction A with
  | nil => simp [mu, hb]
  | cons c A ih => simp only [List.cons_append, mu]; split <;> [exact nc_cell A B h; exact ih]
theorem nc_lt (A B) : nc (A ++ 9 :: B) < nc (A ++ 0 :: B) := by
  induction A with
  | nil => simp [nc, clr]
  | cons c A ih => simp only [List.cons_append, nc]; omega
theorem mu_lt (A B) (h : Br A) : mu (A ++ 9 :: B) < mu (A ++ 0 :: B) := by
  induction A with
  | nil => obtain ⟨_, h, _⟩ := h; simp at h
  | cons c A ih =>
    simp only [List.cons_append, mu]
    split
    · exact nc_lt A B
    · next hc =>
      obtain ⟨s, h1, h2⟩ := h
      rcases List.mem_cons.1 h1 with rfl | h1
      · exact absurd h2 hc
      · exact ih ⟨s, h1, h2⟩
def ash : List (Fin 18) → Prop | [] => False | s :: R => brd s = true ∨ clr s = true ∧ ash R
theorem ash_br : ∀ R, ash R → Br R
  | s :: R, h => by
    rcases h with h | ⟨_, h⟩
    · exact ⟨s, by simp, h⟩
    · obtain ⟨t, h1, h2⟩ := ash_br R h; exact ⟨t, by simp [h1], h2⟩
def Ai : D → Prop | Rt q _ _ => q ≠ 18 | Lt q _ R => q = 18 → ash R

theorem mu_pushR {y s : Fin 18} (R L) (hb : brd y = brd s) (h : clr s = true → clr y = true) :
    mu ((push y R).reverse ++ L) ≤ mu (R.reverse ++ s :: L) := by
  by_cases e : y = 0 ∧ R = []
  · obtain ⟨rfl, rfl⟩ := e
    have : brd s = false := hb.symm
    simp [push, mu, this]
  · have : push y R = y :: R := by
      by_cases h0 : y = 0
      · subst h0; exact push0 fun e' => e ⟨rfl, e'⟩
      · exact push_ne h0 R
    rw [this]; simpa using mu_cell R.reverse L hb h

/-- THE CORRESPONDENCE, except at cuts -/
theorem stepG {x y : D} (g : Good x) (hc : ¬ (st x = 18 ∧ rd x = 0)) (h : ds x = some y) :
    Good y ∧ dw (wv x) = some (wv y) ∧ mu (wd y) ≤ mu (wd x) ∧ (Ai x → Ai y) := by
  obtain ⟨w, z, s1⟩ := g
  cases x with
  | Rt q L R =>
    simp only [st, rd] at hc s1
    simp only [ds] at h
    have hW : Wt q (hd R) = M q (hd R) := by simp only [Wt, hc, ite_false]
    have pt : ∀ {y : Fin 18}, brd y = brd (hd R) → (clr (hd R) = true → clr y = true) → mu (R.tail.reverse ++ y :: L) ≤ mu (R.reverse ++ L) := by
      intro y hb hcl
      cases R with
      | nil => have : brd y = false := hb; simp [mu, this]
      | cons s R => simpa using mu_cell R.reverse L hb hcl
    have pl : ∀ {y : Fin 18}, brd y = brd (hd R) → (clr (hd R) = true → clr y = true) → mu ((push y R.tail).reverse ++ L) ≤ mu (R.reverse ++ L) := by
      intro y hb hcl
      cases R with
      | nil =>
        have : brd y = false := hb
        by_cases h0 : y = 0
        · subst h0; simp [push]
        · simp [push_ne h0, mu, this]
      | cons s R => simpa using mu_pushR R L hb hcl
    rcases hM : M q (hd R) with _ | ⟨y, _ | _, q'⟩ <;> rw [hM] at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h
    · have tc := t_cl hM
      refine ⟨⟨?_, ?_, t_19 hM hc s1⟩, by simp only [wv, dw, hW, hM], pl (tb_brd hM) fun h => (tc h).1, fun ha e => ?_⟩
      · by_cases hL : L = []
        · subst hL; show clr (hd (push y R.tail)) = true; rw [push_head]; exact (tc w).1
        · exact wl_ne _ hL w
      · rintro rfl; exact (tc w).2 rfl
      · rcases (t_18 hM e).2 with h | h
        · rw [push_ne (by rintro rfl; cases h)]; exact .inl h
        · exact absurd h.1 ha
    · have tc := t_cl hM
      have hp : push y L = y :: L := by
        by_cases h0 : y = 0
        · subst h0; refine push0 ?_; rintro rfl; exact absurd (tc w).1 (by decide)
        · exact push_ne h0 L
      refine ⟨⟨?_, trivial, t_19 hM hc s1⟩, by simp only [wv, dw, hW, hM, hp, app], by simpa only [wd, hp] using pt (tb_brd hM) fun h => (tc h).1,
        fun _ e => by have := (t_18 hM e).1; cases this⟩
      show wl (push y L) _
      rw [hp]
      by_cases hL : L = []
      · subst hL; exact (tc w).1
      · exact wl_cons _ _ hL w
  | Lt q L R =>
    simp only [st, rd] at hc s1
    simp only [ds] at h
    have hW : Wt q (hd L) = M q (hd L) := by simp only [Wt, hc, ite_false]
    cases L with
    | nil =>
      rcases z rfl with rfl | rfl | rfl
      · have : y = Rt 9 [] R := (Option.some.inj h).symm
        subst this
        refine ⟨⟨w, trivial, by simp [st]⟩, ?_, le_rfl, fun _ => by simp [Ai]⟩
        show dw (8, tl bk, push (bk 0) R) = _
        simp only [dw, push_head, push_tail]
        show some ((9 : Fin 22), cons (bk 0) (tl bk), R) = _
        rw [cons_eta]; rfl
      · cases h
      · exact absurd ⟨rfl, rfl⟩ hc
    | cons s L =>
      simp only [hd_cons, List.tail_cons] at h hW hc
      rcases hM : M q s with _ | ⟨y, _ | _, q'⟩ <;> rw [hM] at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h
      · have tc := t_cl hM
        refine ⟨⟨?_, ?_, t_19 hM hc s1⟩, by simp only [wv, dw, app, cons_zero, tl_cons, push_head, push_tail, hW, hM], mu_pushR R L (tb_brd hM) fun h => (tc h).1, fun ha e => ?_⟩
        · by_cases hL : L = []
          · subst hL; show clr (hd (push y R)) = true; rw [push_head]; exact (tc w).1
          · exact wl_tail _ hL w
        · rintro rfl; exact (tc w).2 rfl
        · rcases (t_18 hM e).2 with h | h
          · rw [push_ne (by rintro rfl; cases h)]; exact .inl h
          · rw [push_ne (clr0 h.2)]; exact .inr ⟨h.2, ha h.1⟩
      · have tc := t_cl hM
        have hp : push y L = y :: L := by
          by_cases h0 : y = 0
          · subst h0; refine push0 ?_; rintro rfl; exact absurd (tc w).1 (by decide)
          · exact push_ne h0 L
        refine ⟨⟨?_, trivial, t_19 hM hc s1⟩, by simp only [wv, dw, app, cons_zero, tl_cons, push_head, push_tail, hW, hM, hp],
          by simpa only [wd, hp] using mu_cell R.reverse L (tb_brd hM) fun h => (tc h).1, fun _ e => by have := (t_18 hM e).1; cases this⟩
        show wl (push y L) _
        rw [hp]
        by_cases hL : L = []
        · subst hL; exact (tc w).1
        · exact wl_cons _ _ hL (wl_tail R hL w)

theorem stopG {x : D} (g : Good x) (h : ds x = none) : dw (wv x) = none := by
  cases x with
  | Rt q L R =>
    simp only [ds] at h
    rcases hM : M q (hd R) with _ | ⟨y, _ | _, q'⟩ <;> rw [hM] at h <;> first | cases h | skip
    have hW : Wt q (hd R) = none := by
      unfold Wt; rw [ite_eq_right]
      · exact hM
      · rintro ⟨rfl, e⟩; rw [e] at hM; cases hM
    simp only [wv, dw, hW]
  | Lt q L R =>
    simp only [ds] at h
    rcases hM : M q (hd L) with _ | ⟨y, _ | _, q'⟩ <;> rw [hM] at h <;> first | cases h | skip
    have hW : Wt q (hd L) = none := by
      unfold Wt; rw [ite_eq_right]
      · exact hM
      · rintro ⟨rfl, e⟩; rw [e] at hM; cases hM
    simp only [wv, dw, app_hd, push_head, hW]

/-- cut at the edge of the background -/
theorem cutE (R) : dw (wv (Lt 18 [] R)) = some (wv (Rt 21 [9, 6] R)) := by
  show dw (18, tl bk, push (bk 0) R) = _
  simp only [dw, push_head, push_tail]
  show some ((21 : Fin 22), cons 9 (tl bk), R) = some (21, cons 9 (cons 6 bk), R)
  have : tl bk = cons 6 bk := by conv_lhs => rw [bk_eq]
                                 rfl
  rw [this]
theorem cutE_good {R} (g : Good (Lt 18 [] R)) : Good (Rt 21 [9, 6] R) := ⟨rfl, trivial, by simp [st]⟩
/-- inner cut -/
theorem cutI (L R) : dw (wv (Lt 18 (0 :: L) R)) = some (wv (Rt 21 (9 :: L) R)) := by
  simp only [wv, dw, app, cons_zero, tl_cons, push_head, push_tail]; rfl
theorem cutR (L R) (h : hd R = 0) : dw (wv (Rt 18 L R)) = some (wv (Rt 21 (9 :: L) R.tail)) := by
  simp only [wv, dw, app, h]; rfl
theorem cut_good {q L R R'} (h : L ≠ []) (w : wl L R) (hq : q ≠ 19 ∧ q ≠ 20) : Good (Rt q (9 :: L) R') := ⟨wl_cons _ _ h w, trivial, hq⟩
end Fb
end M22x18
