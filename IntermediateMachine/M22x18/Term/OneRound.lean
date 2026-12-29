import IntermediateMachine.M22x18.Term.Input
/-! One round of the queue language: the loop `cE` reads the text as `M22x18.round (parse l)` does. -/
namespace M22x18.Term
open A3.Term
open M22x18 (Cell Cmd parse round roundDel)

/-- `u` tokens. -/
abbrev Toks (u : ℕ) : List Cell := List.replicate u .tok
theorem rc_bit {b B} (h : RB b B) (a0 a1 e) : RC (.bit b) (.mk l61 (a0 :: a1 :: B :: e)) := fun x y z s => by
  adv; refine use_eq (h _ _ _) (fut_now ?_)
  cases b <;> rfl

section
variable (d' o d k e h w t st r N D0 : Cl) (e7 : List Cl) (a6 a5 a4 a3 a2 : Cl) (eY : List Cl) (a0 : Cl)
/-- Environment of `cE`: rest `d'` of the budget, first element `o`, next round `k`, exits `e` (budget used up)
and `h` (halt). -/
abbrev EE : List Cl := d' :: o :: d :: k :: e :: h :: w :: t :: st :: r :: N :: D0 :: E7 e7 a6 a5 a4 a3 a2 eY a0

/-- End of a round: halt (`none`) or next round. -/
def Fin1 (c : ℕ) (s : List Cl) (cs : List Cmd) (q : List Cell) (u : ℕ) (B : St) : Prop :=
  match round cs q u with
  | none => ∃ A, DL RC (Toks (c + roundDel cs q u)) A ∧ B = (h, o :: A :: s)
  | some (q', u') => ∃ Q A, DL RC q' Q ∧ DL RC (Toks (c + u')) A ∧ B = (k, d' :: Q :: A :: s)

variable {d' o d k e h w t st r N D0 e7 a6 a5 a4 a3 a2 eY a0}

/-- `cH`: appends a digit if the first cell counts as one, then goes on reading. -/
theorem push_digit {c0 q Q C x X T s v w' b A W R} (hQ : DL RC (c0 :: q) Q) (hC : RC c0 C) (hX : RB x X) :
    Fut (.mk cH (C :: v :: w' :: b :: A :: Q :: W :: R :: EE d' o d k e h w t st r N D0 e7 a6 a5 a4 a3 a2 eY a0), X :: T :: s)
      fun B => ∃ Q', DL RC (if c0.one then (c0 :: q) ++ [Cell.bit x] else c0 :: q) Q' ∧ B = (R, T :: Q' :: A :: s) := by
  have h1 : DL RC ((c0 :: q) ++ [Cell.bit x]) (.mk l67 (T :: X :: C :: v :: w' :: b :: A :: Q :: W :: R ::
      EE d' o d k e h w t st r N D0 e7 a6 a5 a4 a3 a2 eY a0)) := by
    intro z r' hr
    rw [List.append_assoc]
    refine LL.pre (fun s => ?_) (hQ (.mk p46 (z :: T :: X :: C :: v :: w' :: b :: A :: Q :: W :: R ::
      EE d' o d k e h w t st r N D0 e7 a6 a5 a4 a3 a2 eY a0)) (.bit x :: r')
      (LL.pre (fun s => ?_) (ll_cons (e := e7) (rc_bit hX z T (C :: v :: w' :: b :: A :: Q :: W :: R ::
      EE d' o d k e h w t st r N D0 e7 a6 a5 a4 a3 a2 eY a0)) hr)))
    · adv; exact fut_now rfl
    · adv until cCons; exact fut_now rfl
  adv
  refine use_eq (hC _ _ _ _) ?_
  cases c0 with
  | bit b0 =>
    cases b0
    · simp only [reduceCtorEq, ite_false, Cell.one]
      adv; exact fut_now ⟨_, hQ, rfl⟩
    · simp only [reduceCtorEq, ite_false, ite_true, Cell.one]
      adv; exact fut_now ⟨_, h1, rfl⟩
  | tok => simp only [ite_true, Cell.one]; adv; exact fut_now ⟨_, h1, rfl⟩
  | spec => simp only [reduceCtorEq, ite_false, ite_true, Cell.one]; adv; exact fut_now ⟨_, h1, rfl⟩

theorem queue_dl {c0 q Q} (hQ : DL RC (c0 :: q) Q) (x0 x1 x2 x3 x4 x5 x6 x7 e) :
    DL RC q (.mk l58 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: Q :: e)) := by
  intro z r' hr
  refine LL.pre (c' := fun s => (Q, z :: .mk cF (z :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: Q :: e) :: s)) (fun s => ?_) ?_
  · adv; exact fut_now rfl
  · have h := hQ z r' hr
    have key : ∀ s, Fut (Q, z :: .mk cF (z :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: Q :: e) :: s)
      fun B => ∃ T, LL RC (q ++ r') (fun s => (T, s)) ∧ B = (T, s) := fun s => (h _ _).andThen fun _ ⟨h0, T, _, hT, e⟩ => by
        subst e; adv; exact fut_now ⟨T, hT, rfl⟩
    cases hl : q ++ r' with
    | nil => intro x y s; refine (key _).andThen ?_; rintro _ ⟨T, hT, rfl⟩; rw [hl] at hT; exact hT _ _ _
    | cons a l => intro x s; refine (key _).andThen ?_; rintro _ ⟨T, hT, rfl⟩; rw [hl] at hT; exact hT _ _
theorem token_dl {n A} (hA : DL RC (Toks n) A) (x0 x1 x2 x3 x4 x5 x6 Q W R) : DL RC (Toks (n + 1)) (.mk l59 (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 ::
    A :: Q :: W :: R :: EE d' o d k e h w t st r N D0 e7 a6 a5 a4 a3 a2 eY a0)) := by
  intro z r' hr
  refine LL.pre (fun s => ?_) (ll_cons (e := e7) (rc_tok (z :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 ::
    A :: Q :: W :: R :: EE d' o d k e h w t st r N D0 e7 a6 a5 a4 a3 a2 eY a0)) (LL.pre (c := fun s => (.mk p37 (z :: x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 ::
    A :: Q :: W :: R :: EE d' o d k e h w t st r N D0 e7 a6 a5 a4 a3 a2 eY a0), s)) (fun s => ?_) (hA z r' hr)))
  · adv until cCons; exact fut_now rfl
  · adv; exact fut_now rfl

theorem one_round (c : ℕ) (s) : ∀ (l : List Bool) (q : List Cell) (u : ℕ) (R W Q A : Cl),
    LL RB l (fun s => (W, s)) → DL RC q Q → DL RC (Toks (c + u)) A →
    Rec (.mk cE (EE d' o d k e h w t st r N D0 e7 a6 a5 a4 a3 a2 eY a0)) R →
    Fut (.mk cE (EE d' o d k e h w t st r N D0 e7 a6 a5 a4 a3 a2 eY a0), R :: W :: Q :: A :: s)
      (Fin1 d' o k h c s (parse l) q u)
  | [], q, u, R, W, Q, A, hW, hQ, hA, hR => by
    adv; refine use_eq (hW _ _ _) ?_
    adv; exact fut_now ⟨_, _, hQ, hA, rfl⟩
  | b :: l, [], u, R, W, Q, A, hW, hQ, hA, hR => by
    adv; refine (hW _ _).andThen ?_
    rintro _ ⟨B, T, hB, hT, rfl⟩
    adv; refine use_eq (hQ.fin _ _ _ _) ?_
    adv
    cases b
    · exact fut_now ⟨_, hA, rfl⟩
    · cases l <;> exact fut_now ⟨_, hA, rfl⟩
  | false :: l, c0 :: q, u, R, W, Q, A, hW, hQ, hA, hR => by
    adv; refine (hW _ _).andThen ?_
    rintro _ ⟨B, T, hB, hT, rfl⟩
    adv; refine (hQ.fin _ _ _).andThen ?_
    rintro _ ⟨C, Q1, hC, _, rfl⟩
    adv; refine use_eq (hB _ _ _) ?_
    simp only [Bool.false_eq_true, ite_false]
    adv; refine use_eq (hC _ _ _ _) ?_
    have hr : round (parse (false :: l)) (c0 :: q) u = if c0 = Cell.tok then some (q, u + 1) else round (parse l) q (u + 1) := rfl
    have hd : c0 ≠ Cell.tok → roundDel (parse (false :: l)) (c0 :: q) u = roundDel (parse l) q (u + 1) := fun h => by
      rw [parse, roundDel, ite_eq_right h]
    have hQ' := queue_dl hQ
    have hA' := fun x0 x1 x2 x3 x4 x5 x6 => token_dl hA x0 x1 x2 x3 x4 x5 x6 Q W R (d' := d') (o := o) (d := d) (k := k) (e := e)
      (h := h) (w := w) (t := t) (st := st) (r := r) (N := N) (D0 := D0) (e7 := e7) (a6 := a6) (a5 := a5) (a4 := a4) (a3 := a3)
      (a2 := a2) (eY := eY) (a0 := a0)
    rw [Nat.add_assoc] at hA'
    unfold Fin1
    by_cases hc : c0 = Cell.tok
    · rw [hr, ite_eq_left hc, ite_eq_left hc]
      adv; exact fut_now ⟨_, _, hQ' _ _ _ _ _ _ _ _ _, hA' _ _ _ _ _ _ _, rfl⟩
    · rw [hr, hd hc, ite_eq_right hc, ite_eq_right hc]
      simp only [ite_self]
      adv; refine (hR.out _).andThen ?_
      rintro _ ⟨R', hR', rfl⟩
      exact one_round c s l q (u + 1) R' T _ _ hT (hQ' _ _ _ _ _ _ _ _ _) (hA' _ _ _ _ _ _ _) hR'
  | [true], c0 :: q, u, R, W, Q, A, hW, hQ, hA, hR => by
    adv; refine (hW _ _).andThen ?_
    rintro _ ⟨B, T, hB, hT, rfl⟩
    adv; refine (hQ.fin _ _ _).andThen ?_
    rintro _ ⟨C, Q1, hC, _, rfl⟩
    adv; refine use_eq (hB _ _ _) ?_
    simp only [ite_true]
    adv; refine use_eq (hT _ _ _) ?_
    adv until cH
    refine (push_digit hQ hC (rb_T _)).andThen ?_
    rintro _ ⟨Q', hQ', rfl⟩
    refine (hR.out _).andThen ?_
    rintro _ ⟨R', hR', rfl⟩
    exact one_round c s [] _ u R' T Q' A hT hQ' hA hR'
  | true :: x :: l, c0 :: q, u, R, W, Q, A, hW, hQ, hA, hR => by
    adv; refine (hW _ _).andThen ?_
    rintro _ ⟨B, T, hB, hT, rfl⟩
    adv; refine (hQ.fin _ _ _).andThen ?_
    rintro _ ⟨C, Q1, hC, _, rfl⟩
    adv; refine use_eq (hB _ _ _) ?_
    simp only [ite_true]
    adv; refine (hT _ _).andThen ?_
    rintro _ ⟨X, T', hX, hT', rfl⟩
    adv until cH
    refine (push_digit hQ hC hX).andThen ?_
    rintro _ ⟨Q', hQ', rfl⟩
    refine (hR.out _).andThen ?_
    rintro _ ⟨R', hR', rfl⟩
    exact one_round c s l _ u R' T' Q' A hT' hQ' hA hR'
end
end M22x18.Term
