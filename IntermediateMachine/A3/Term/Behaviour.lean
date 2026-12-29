import IntermediateMachine.A3.Term.Pieces
/-! Computations of the environment machine: the predicate `Fut`, the tactic `adv`, and the behaviour in head position
of closures (booleans, lists, streams, coded S/K programs, stacks). -/
namespace A3.Term
open Lean Meta Elab Tactic

/-- The run from `A` reaches a state that satisfies `P`. -/
def Fut (A : St) (P : St → Prop) : Prop := ∃ n, P (run n A)
theorem fut_now {A P} (h : P A) : Fut A P := ⟨0, h⟩
theorem Fut.adv (n : ℕ) {A P} (h : Fut (run n A) P) : Fut A P := by
  obtain ⟨m, h⟩ := h; exact ⟨n + m, by rwa [run_add]⟩
theorem Fut.andThen {A P Q} (h : Fut A P) (k : ∀ B, P B → Fut B Q) : Fut A Q := by
  obtain ⟨m, h⟩ := h; obtain ⟨n, h'⟩ := k _ h; exact ⟨m + n, by rwa [run_add]⟩

/-! ### The tactic: runs the machine while the head is an explicit closure -/
partial def getE (e : Expr) (i : ℕ) : MetaM (Option Expr) := do
  let e ← whnf e
  match e.getAppFnArgs, i with
  | (``List.cons, #[_, c, _]), 0 => return some c
  | (``List.cons, #[_, _, r]), i + 1 => getE r i
  | _, _ => return none
def natE (i : Expr) : MetaM (Option ℕ) := do
  let i ← instantiateMVars i
  match i.nat? with
  | some n => return some n
  | none => match (← whnf i) with
    | .lit (.natVal n) => return some n
    | _ => return none
def argE (a e : Expr) : MetaM (Option Expr) := do
  match (← whnf a).getAppFnArgs with
  | (``Lam.var, #[i]) => match ← natE i with
    | some i => getE e i
    | none => return none
  | (``Lam.lam, _) | (``Lam.app, _) => return some (mkApp2 (mkConst ``Cl.mk) a e)
  | _ => return some (mkApp2 (mkConst ``arg) a e)
def stepE (c s : Expr) : MetaM (Option (Expr × Expr)) := do
  let cl := mkConst ``Cl
  match (← whnf c).getAppFnArgs with
  | (``Cl.mk, #[t, e]) =>
    match (← whnf t).getAppFnArgs with
    | (``Lam.app, #[f, a]) =>
      let some a' ← argE a e | return none
      return some (mkApp2 (mkConst ``Cl.mk) f e, mkApp3 (mkConst ``List.cons [.zero]) cl a' s)
    | (``Lam.lam, #[b]) =>
      match (← whnf s).getAppFnArgs with
      | (``List.cons, #[_, x, s']) =>
        return some (mkApp2 (mkConst ``Cl.mk) b (mkApp3 (mkConst ``List.cons [.zero]) cl x e), s')
      | _ => return none
    | (``Lam.var, #[i]) =>
      let some i ← natE i | return none
      let some c ← getE e i | return none
      return some (c, s)
    | _ => return none
  | _ => return none

def advance (max : ℕ) (stop : Option Name) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let ty ← whnfR ty
  let (``Fut, #[A, P]) := ty.getAppFnArgs | throwError "adv: the goal is not Fut"
  let A' ← whnf A
  let (``Prod.mk, #[tc, ts, c0, s0]) := A'.getAppFnArgs | throwError "adv: the state is not explicit"
  let mut c := c0
  let mut s := s0
  let mut n := 0
  while n < max do
    match ← stepE c s with
    | some (c', s') =>
      c := c'; s := s'; n := n + 1
      if let some nm := stop then
        if c.isAppOf ``Cl.mk && (c.getArg! 0).isConstOf nm then break
    | none => break
  let B ← mkAppOptM ``Prod.mk #[tc, ts, c, s]
  let newTy := mkApp2 (mkConst ``Fut) B P
  let g' ← mkFreshExprSyntheticOpaqueMVar newTy
  let hty := mkApp2 (mkConst ``Fut) (mkApp2 (mkConst ``run) (mkRawNatLit n) A) P
  let pf := mkApp4 (mkConst ``Fut.adv) (mkRawNatLit n) A P (← mkExpectedTypeHint g' hty)
  g.assign pf
  replaceMainGoal [g'.mvarId!]
/-- `adv` runs until the head is opaque (or is an abstraction without argument).
`adv until c` stops when the head is a closure of the piece `c`. -/
syntax "adv" (&" until " ident)? : tactic
elab_rules : tactic
  | `(tactic| adv) => advance 400 none
  | `(tactic| adv until $i:ident) => do advance 400 (some (← resolveGlobalConstNoOverload i))

/-! ### Predicates -/
/-- `λx y. y`, the head of every halted computation. -/
abbrev FF : Lam := .lam (.lam (.var 0))
/-- `Q` is a list whose head satisfies `H` and whose tail satisfies `P`. -/
def Cons (H P : Cl → Prop) (Q : Cl) : Prop :=
  ∀ k s, Fut (Q, k :: s) fun B => ∃ h T, H h ∧ P T ∧ B = (k, h :: T :: s)
def HaltedFalse (B : St) (s : List Cl) : Prop := ∃ e, B = (.mk FF e, s)
/-- The empty stack. -/
def Nil (Q : Cl) : Prop := ∀ k s, Fut (Q, k :: s) fun B => HaltedFalse B s

def AppRep (Hx Hy : Cl → Prop) (X : Cl) : Prop :=
  ∀ P Q s, P Q → Fut (X, Q :: s) fun B => ∃ x Q', Hx x ∧ Cons Hy P Q' ∧ B = (x, Q' :: s)
def KRep (X : Cl) : Prop :=
  (∀ Hx Hy P Q s, Cons Hx (Cons Hy P) Q → Fut (X, Q :: s) fun B => ∃ x Q', Hx x ∧ P Q' ∧ B = (x, Q' :: s)) ∧
  (∀ Q s, Nil Q → Fut (X, Q :: s) fun B => HaltedFalse B s) ∧
  (∀ H Q s, Cons H Nil Q → Fut (X, Q :: s) fun B => HaltedFalse B s)
def SRep (X : Cl) : Prop :=
  (∀ Hx Hy Hz P Q k s, Cons Hx (Cons Hy (Cons Hz P)) Q → Fut (X, Q :: k :: s) fun B => ∃ k' u, B = (k, k' :: u :: s) ∧
    ∃ x Q', Hx x ∧ Cons Hz (Cons (AppRep Hy Hz) P) Q' ∧ ∀ s, Fut (u, s) (· = (x, Q' :: s))) ∧
  (∀ Q s, Nil Q → Fut (X, Q :: s) fun B => HaltedFalse B s) ∧
  (∀ H Q s, Cons H Nil Q → Fut (X, Q :: s) fun B => HaltedFalse B s) ∧
  (∀ H H' Q s, Cons H (Cons H' Nil) Q → Fut (X, Q :: s) fun B => HaltedFalse B s)
def NumRep : ℕ → Cl → Prop
  | 0, X => (∀ Hx P Q s, Cons Hx P Q → Fut (X, Q :: s) fun B => ∃ x Q', Hx x ∧ P Q' ∧ B = (x, Q' :: s)) ∧
      (∀ Q s, Nil Q → Fut (X, Q :: s) fun B => HaltedFalse B s)
  | j + 1, X => (∀ Hx P Q s, Cons Hx P Q → Fut (X, Q :: s) fun B => ∃ x Q', Hx x ∧ Cons (NumRep j) P Q' ∧
        B = (x, Q' :: s)) ∧ (∀ Q s, Nil Q → Fut (X, Q :: s) fun B => HaltedFalse B s)
/-- `X` behaves like the S/K term `t` (run on a coded stack). -/
def TmRep : A3.Tm → Cl → Prop
  | .S => SRep
  | .K => KRep
  | .app t u => AppRep (TmRep t) (TmRep u)
  | .num j => NumRep j
def StRep : List A3.Tm → Cl → Prop
  | [] => Nil
  | t :: p => Cons (TmRep t) (StRep p)
/-- `l`, applied to `pre`, is the S/K computation started from `st`. -/
def Simulates (st : A3.State) (l : Cl) (pre : List Cl) : Prop :=
  ∀ s, Fut (l, pre ++ s) fun B => ∃ X Q, TmRep st.1 X ∧ StRep st.2 Q ∧ B = (X, Q :: s)

def IsBit (b : Prop) (B : Cl) : Prop :=
  (¬ b → ∀ x y s, Fut (B, x :: y :: s) (· = (x, s))) ∧ (b → ∀ x y s, Fut (B, x :: y :: s) (· = (y, s)))
/-- `w` is the infinite stream of the bits `β 0, β 1, …` (coinductive). -/
def BitStream (β : ℕ → Prop) (w : Cl) : Prop :=
  ∃ S : (ℕ → Prop) → Cl → Prop, S β w ∧ ∀ β w, S β w → Cons (IsBit (β 0)) (S fun i => β (i + 1)) w

theorem Cons.mono {H H' P P' : Cl → Prop} {Q} (h : Cons H P Q) (h1 : ∀ x, H x → H' x) (h2 : ∀ x, P x → P' x) :
    Cons H' P' Q := fun k s => by
  obtain ⟨n, x, T, a, b, c⟩ := h k s
  exact ⟨n, x, T, h1 _ a, h2 _ b, c⟩
theorem BitStream.out {β w} (h : BitStream β w) : Cons (IsBit (β 0)) (BitStream fun i => β (i + 1)) w := by
  obtain ⟨S, h1, h2⟩ := h
  exact (h2 _ _ h1).mono (fun _ h => h) fun x hx => ⟨S, hx, h2⟩
theorem BitStream.mk {β w} (h : Cons (IsBit (β 0)) (BitStream fun i => β (i + 1)) w) : BitStream β w := by
  refine ⟨fun β w => BitStream β w ∨ Cons (IsBit (β 0)) (BitStream fun i => β (i + 1)) w, .inr h, ?_⟩
  rintro β w (h | h)
  · exact h.out.mono (fun _ h => h) fun _ => .inl
  · exact h.mono (fun _ h => h) fun _ => .inl

/-- Use inside a computation. -/
theorem Cons.use {H P Q k s G} (h : Cons H P Q) (g : ∀ x T, H x → P T → Fut (k, x :: T :: s) G) :
    Fut (Q, k :: s) G := (h k s).andThen fun _ ⟨x, T, a, b, c⟩ => c ▸ g x T a b
theorem Nil.use {Q k s G} (h : Nil Q) (g : ∀ e, Fut (.mk FF e, s) G) : Fut (Q, k :: s) G :=
  (h k s).andThen fun _ ⟨e, c⟩ => c ▸ g e
theorem use_eq {A B G} (h : Fut A (· = B)) (g : Fut B G) : Fut A G := h.andThen fun _ c => c ▸ g

/-! ### Tests of the tactic: the fixed point operator Y -/
abbrev fixC (f : Cl) : Cl := .mk p75 [.mk cU [f], f]
theorem Y_run (f : Cl) (s) : Fut (.mk cY [], f :: s) (· = (f, fixC f :: s)) := by adv; exact fut_now rfl
theorem fixC_run (f : Cl) (s) : Fut (fixC f, s) (· = (f, fixC f :: s)) := by adv; exact fut_now rfl
end A3.Term
