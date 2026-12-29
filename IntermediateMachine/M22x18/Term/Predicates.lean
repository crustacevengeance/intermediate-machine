import IntermediateMachine.M22x18.Term.Pieces
import IntermediateMachine.A3.Term.RowLoop
import IntermediateMachine.M22x18.SetA
/-! Behaviour predicates: the fixed point `Y`, numerals (iterations), lists and difference lists, bits, cells. -/
namespace M22x18.Term
open A3.Term
open M22x18 (Cell)

/-- `X` unfolds to `f X'`, for ever. -/
def Rec (f X : Cl) : Prop :=
  ∃ S : Cl → Prop, S X ∧ ∀ X, S X → ∀ s, Fut (X, s) fun B => ∃ X', S X' ∧ B = (f, X' :: s)
theorem Rec.out {f X} (h : Rec f X) (s) : Fut (X, s) fun B => ∃ X', Rec f X' ∧ B = (f, X' :: s) := by
  obtain ⟨S, h1, h2⟩ := h
  obtain ⟨n, X', a, b⟩ := h2 X h1 s
  exact ⟨n, X', ⟨S, a, h2⟩, b⟩
theorem Y_rec (f : Cl) (e s) : Fut (.mk cY e, f :: s) fun B => ∃ X', Rec f X' ∧ B = (f, X' :: s) := by
  adv
  refine fut_now ⟨_, ⟨fun X => X = .mk p92 (f :: e) ∨ X = .mk p91 (f :: e) ∨ X = .mk p90 (f :: e) ∨ X = .mk p89 (f :: e) ∨
    X = .mk p87 (.mk l94 (f :: e) :: f :: e), .inl rfl, ?_⟩, rfl⟩
  rintro X (rfl | rfl | rfl | rfl | rfl) s
  · adv; exact fut_now ⟨_, .inr (.inl rfl), rfl⟩
  · adv; exact fut_now ⟨_, .inr (.inr (.inl rfl)), rfl⟩
  · adv; exact fut_now ⟨_, .inr (.inr (.inr (.inl rfl))), rfl⟩
  · adv; exact fut_now ⟨_, .inr (.inr (.inr (.inr rfl))), rfl⟩
  · adv; exact fut_now ⟨_, .inr (.inr (.inr (.inr rfl))), rfl⟩

/-- A computation waiting for its stack. -/
abbrev Cp := List Cl → St
/-- `c` behaves like `f (f (… z))`, `j` times. -/
def IterC (f z : Cl) : ℕ → Cp → Prop
  | 0, c => ∀ s, Fut (c s) (· = (z, s))
  | j + 1, c => ∃ X, IterC f z j (fun s => (X, s)) ∧ ∀ s, Fut (c s) (· = (f, X :: s))
theorem IterC.pre {f z c c'} (h : ∀ s, Fut (c s) (· = c' s)) : ∀ {j}, IterC f z j c' → IterC f z j c
  | 0, k => fun s => use_eq (h s) (k s)
  | _ + 1, ⟨X, a, b⟩ => ⟨X, a, fun s => use_eq (h s) (b s)⟩
/-- Church numeral. -/
def Num (j : ℕ) (a : Cl) : Prop := ∀ f z, IterC f z j fun s => (a, f :: z :: s)
theorem num_zero (e) : Num 0 (.mk cF e) := fun f z s => by adv; exact fut_now rfl
theorem num_two (e) : Num 2 (.mk cTwo e) := fun f z =>
  ⟨.mk p17 (z :: f :: e), ⟨z, fun s => fut_now rfl, fun s => by adv; exact fut_now rfl⟩, fun s => by adv; exact fut_now rfl⟩

/-! ### Lists -/
variable {α : Type}
/-- `c` is the finite list `l`, its elements coded by `R`; `[]` is `λx y. y`. -/
def LL (R : α → Cl → Prop) : List α → Cp → Prop
  | [], c => ∀ x y s, Fut (c (x :: y :: s)) (· = (y, s))
  | a :: l, c => ∀ k s, Fut (c (k :: s)) fun B => ∃ h T, R a h ∧ LL R l (fun s => (T, s)) ∧ B = (k, h :: T :: s)
theorem LL.pre {R : α → Cl → Prop} {c c' : Cp} (h : ∀ s, Fut (c s) (· = c' s)) : ∀ {l}, LL R l c' → LL R l c
  | [], k => fun x y s => use_eq (h _) (k x y s)
  | _ :: _, k => fun x s => use_eq (h _) (k x s)
/-- `Q` is the function `z ↦ l ++ z`. -/
def DL (R : α → Cl → Prop) (l : List α) (Q : Cl) : Prop :=
  ∀ z r, LL R r (fun s => (z, s)) → LL R (l ++ r) fun s => (Q, z :: s)
theorem LL.nil (R : α → Cl → Prop) (e) : LL R [] fun s => (.mk cF e, s) := fun x y s => by adv; exact fut_now rfl
theorem DL.nil (R : α → Cl → Prop) (e) : DL R [] (.mk cI e) := fun z r h => LL.pre (fun s => by adv; exact fut_now rfl) h
/-- `cons h t`. -/
theorem ll_cons {R : α → Cl → Prop} {a l h t e} (ha : R a h) (hl : LL R l fun s => (t, s)) :
    LL R (a :: l) fun s => (.mk cCons e, h :: t :: s) := fun k s => by adv; exact fut_now ⟨_, _, ha, hl, rfl⟩
theorem DL.fin {R : α → Cl → Prop} {l Q} (h : DL R l Q) (e) : LL R l fun s => (Q, .mk cF e :: s) := by
  have := h (.mk cF e) [] (LL.nil R e); rwa [List.append_nil] at this

/-- Bit: 0 chooses the first argument, 1 the second. -/
def RB (b : Bool) (B : Cl) : Prop := ∀ x y s, Fut (B, x :: y :: s) (· = (if b then y else x, s))
/-- Cell of the queue: 0, one, or token. -/
def RC (c : Cell) (B : Cl) : Prop :=
  ∀ x y z s, Fut (B, x :: y :: z :: s) (· = (if c = Cell.tok then z else if c.one then y else x, s))
theorem rb_T (e) : RB false (.mk cT e) := fun x y s => by adv; exact fut_now rfl
theorem rb_F (e) : RB true (.mk cF e) := fun x y s => by adv; exact fut_now rfl
theorem rc_tok (e) : RC .tok (.mk l31 e) := fun x y z s => by adv; exact fut_now rfl
theorem rc_spec (e) : RC .spec (.mk l38 e) := fun x y z s => by adv; exact fut_now rfl
end M22x18.Term
