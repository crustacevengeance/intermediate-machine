import IntermediateMachine.M22x18.Term.Predicates
/-! Reading the input `0^n 1 0^k` (counter `cCount`), and the infinite list of the texts (`cL`, `cG`). -/
namespace M22x18.Term
open A3.Term
open M22x18 (text)

theorem ll_liste : ∀ (l : List Bool) (e), LL RB l fun s => (.mk (listTerm l) e, s)
  | [], e => fun x y s => by adv; exact fut_now rfl
  | b :: l, e => fun k s => by
    adv; rw [arg_listTerm]
    refine fut_now ⟨_, _, ?_, ll_liste l _, rfl⟩
    cases b
    · intro x y s; adv; exact fut_now rfl
    · intro x y s; adv; exact fut_now rfl

theorem num_succ {j N} (h : Num j N) (a b c d e) : Num (j + 1) (.mk l88 (a :: b :: c :: d :: N :: e)) := fun f z =>
  ⟨.mk p78 (z :: f :: a :: b :: c :: d :: N :: e), (h f z).pre fun s => by adv; exact fut_now rfl, fun s => by adv; exact fut_now rfl⟩

/-- The counter: reads `0`s up to the first `1`. -/
theorem count_to_one {e κ s q} : ∀ k {R N x j}, Rec (.mk cCount e) R → Num j N → LL RB (List.replicate k false ++ true :: q) (fun s => (x, s)) →
    Fut (.mk cCount e, R :: N :: x :: κ :: s) fun B => ∃ N' x', Num (j + k) N' ∧ LL RB q (fun s => (x', s)) ∧ B = (κ, N' :: x' :: s) := by
  intro k
  induction k with
  | zero =>
    intro R N x j hR hN hx
    adv; refine (hx _ _).andThen ?_
    rintro _ ⟨b, T, hb, hT, rfl⟩
    adv; refine use_eq (hb _ _ _) ?_
    adv; exact fut_now ⟨_, _, hN, hT, rfl⟩
  | succ k ih =>
    intro R N x j hR hN hx
    adv; refine (hx _ _).andThen ?_
    rintro _ ⟨b, T, hb, hT, rfl⟩
    adv; refine use_eq (hb _ _ _) ?_
    adv; refine (hR.out _).andThen ?_
    rintro _ ⟨R', hR', rfl⟩
    rw [show j + (k + 1) = j + 1 + k by omega]
    exact ih hR' (num_succ hN _ _ _ _ _) hT
/-- The counter: reads `0`s up to the end. -/
theorem count_to_end {e κ s} : ∀ k {R N x j}, Rec (.mk cCount e) R → Num j N → LL RB (List.replicate k false) (fun s => (x, s)) →
    Fut (.mk cCount e, R :: N :: x :: κ :: s) fun B => ∃ N' x', Num (j + k) N' ∧ B = (κ, N' :: x' :: s) := by
  intro k
  induction k with
  | zero =>
    intro R N x j hR hN hx
    adv; refine use_eq (hx _ _ _) ?_
    adv; exact fut_now ⟨_, _, hN, rfl⟩
  | succ k ih =>
    intro R N x j hR hN hx
    adv; refine (hx _ _).andThen ?_
    rintro _ ⟨b, T, hb, hT, rfl⟩
    adv; refine use_eq (hb _ _ _) ?_
    adv; refine (hR.out _).andThen ?_
    rintro _ ⟨R', hR', rfl⟩
    rw [show j + (k + 1) = j + 1 + k by omega]
    exact ih hR' (num_succ hN _ _ _ _ _) hT

/-! ### The texts -/
theorem text_zero : text 0 = [] := rfl
theorem text_one : text 1 = [true] := by simp [text]
theorem text_bit (x : ℕ) (b : Bool) (h : 0 < x) : text (2 * x + b.toNat) = text x ++ [b] := by
  have : Nat.digits 2 (2 * x + b.toNat) = b.toNat :: Nat.digits 2 x := by
    rw [Nat.digits_def' (by norm_num) (by omega)]
    cases b <;> simp; omega
  unfold text; rw [this]; cases b <;> simp

abbrev TX (x : ℕ) : Cl → Prop := DL RB (text x)

/-- The common environment: `cons`, …, `Y`, the input. -/
abbrev E7 (e7 : List Cl) (a6 a5 a4 a3 a2 : Cl) (eY : List Cl) (a0 : Cl) : List Cl :=
  [.mk cCons e7, a6, a5, a4, a3, a2, .mk cY eY, a0]
variable {e7 : List Cl} {a6 a5 a4 a3 a2 : Cl} {eY : List Cl} {a0 : Cl}

/-- `λz. w (cons b z)` adds a digit on the right. -/
theorem tx_l14 {x w} (h : 0 < x) (hw : TX x w) (l a g x9) : TX (2 * x) (.mk l14 (l :: w :: a :: g :: x9 :: E7 e7 a6 a5 a4 a3 a2 eY a0)) := by
  intro z r hr
  rw [show 2 * x = 2 * x + false.toNat from rfl, text_bit x _ h, List.append_assoc]
  refine LL.pre (fun s => ?_) (hw (.mk p5 (z :: l :: w :: a :: g :: x9 :: E7 e7 a6 a5 a4 a3 a2 eY a0)) (false :: r)
    (LL.pre (fun s => ?_) (ll_cons (e := e7) (rb_T (z :: l :: w :: a :: g :: x9 :: E7 e7 a6 a5 a4 a3 a2 eY a0)) hr)))
  · adv; exact fut_now rfl
  · adv until cCons; exact fut_now rfl
theorem tx_l15 {x w} (h : 0 < x) (hw : TX x w) (l a g x9) : TX (2 * x + 1) (.mk l15 (l :: w :: a :: g :: x9 :: E7 e7 a6 a5 a4 a3 a2 eY a0)) := by
  intro z r hr
  rw [show 2 * x + 1 = 2 * x + true.toNat from rfl, text_bit x _ h, List.append_assoc]
  refine LL.pre (fun s => ?_) (hw (.mk p7 (z :: l :: w :: a :: g :: x9 :: E7 e7 a6 a5 a4 a3 a2 eY a0)) (true :: r)
    (LL.pre (fun s => ?_) (ll_cons (e := e7) (rb_F (z :: l :: w :: a :: g :: x9 :: E7 e7 a6 a5 a4 a3 a2 eY a0)) hr)))
  · adv; exact fut_now rfl
  · adv until cCons; exact fut_now rfl
theorem tx_one (x9) : TX 1 (.mk p4 (x9 :: E7 e7 a6 a5 a4 a3 a2 eY a0)) := by
  intro z r hr
  rw [text_one]
  refine LL.pre (fun s => ?_) (ll_cons (e := e7) (rb_F (x9 :: E7 e7 a6 a5 a4 a3 a2 eY a0)) hr)
  adv until cCons; exact fut_now rfl

/-- The list `L_p` of the texts of `p+1, p+2, …` (`E` is the common environment). -/
inductive SL (E : List Cl) : ℕ → Cl → Prop
  | top {X} : Rec (.mk cL E) X → SL E 0 X
  | g {p l X} : SL E p l → (∀ s, Fut (X, s) fun B => ∃ x9 g, Rec (.mk cG (x9 :: E)) g ∧ B = (.mk cG (x9 :: E), g :: l :: s)) →
      SL E (2 * p + 1) X
  | half {p l w a g x9} : SL E (p + 1) l → TX (p + 1) w → Rec (.mk cG (x9 :: E)) g →
      SL E (2 * p + 2) (.mk p10 (l :: w :: a :: g :: x9 :: E))

theorem SL.out {p X} (h : SL (E7 e7 a6 a5 a4 a3 a2 eY a0) p X) : ∀ k s, Fut (X, k :: s) fun B =>
    ∃ h T, TX (p + 1) h ∧ SL (E7 e7 a6 a5 a4 a3 a2 eY a0) (p + 1) T ∧ B = (k, h :: T :: s) := by
  have rG : ∀ x9 g l s, Rec (.mk cG (x9 :: E7 e7 a6 a5 a4 a3 a2 eY a0)) g →
      Fut (g, l :: s) fun B => ∃ x9 g, Rec (.mk cG (x9 :: E7 e7 a6 a5 a4 a3 a2 eY a0)) g ∧
        B = (.mk cG (x9 :: E7 e7 a6 a5 a4 a3 a2 eY a0), g :: l :: s) := fun x9 g l s hg =>
    (hg.out _).andThen fun _ ⟨g', h, e⟩ => fut_now ⟨x9, g', h, e⟩
  induction h with
  | top hX =>
    intro k s
    refine (hX.out _).andThen ?_
    rintro _ ⟨X', hX', rfl⟩
    adv
    refine fut_now ⟨_, _, tx_one _, .g (p := 0) (.top hX') fun s => ?_, rfl⟩
    adv until cY; refine (Y_rec _ _ _).andThen ?_
    rintro _ ⟨g, hg, rfl⟩
    exact fut_now ⟨_, _, hg, rfl⟩
  | @g p l X hl hX ih =>
    intro k s
    refine (hX _).andThen ?_
    rintro _ ⟨x9, g, hg, rfl⟩
    adv; refine (ih _ _).andThen ?_
    rintro _ ⟨w, T, hw, hT, rfl⟩
    adv; exact fut_now ⟨_, _, tx_l14 (Nat.succ_pos p) hw _ _ _ _, .half hT hw hg, rfl⟩
  | @half p l w a g x9 hl hw hg ih =>
    intro k s
    adv; refine fut_now ⟨_, _, tx_l15 (Nat.succ_pos p) hw _ _ _ _, .g hl fun s => ?_, rfl⟩
    adv; exact rG _ _ _ _ hg

/-- `c` is the list of the texts of `p, p+1, …`. -/
def TL (E : List Cl) (p : ℕ) (c : Cp) : Prop :=
  ∀ k s, Fut (c (k :: s)) fun B => ∃ h T, TX p h ∧ SL E p T ∧ B = (k, h :: T :: s)
/-- `n` times the tail. -/
theorem tl_iter {E z e} (hE : ∀ p X, SL E p X → ∀ k s, Fut (X, k :: s) fun B => ∃ h T, TX (p + 1) h ∧ SL E (p + 1) T ∧ B = (k, h :: T :: s))
    {p} (hz : TL E p fun s => (z, s)) : ∀ n c, IterC (.mk cTl e) z n c → TL E (p + n) c := by
  intro n
  induction n with
  | zero => intro c h k s; exact use_eq (h _) (hz k s)
  | succ n ih =>
    rintro c ⟨X, h1, h2⟩ k s
    refine use_eq (h2 _) ?_
    adv; refine (ih _ h1 _ _).andThen ?_
    rintro _ ⟨h, T, _, hT, rfl⟩
    adv; exact hE _ _ hT _ _
end M22x18.Term
