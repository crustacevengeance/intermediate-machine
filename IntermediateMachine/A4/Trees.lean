import IntermediateMachine.A4.Sim
/-! Trees over `X` that behave like S and K, a conversion of numerals, and the translation of S/K terms.
Everything is checked by running the machine (tactics `go`, `go1`). -/
namespace A4
open Relation StateTransition

infixl:70 " ◇ " => Tree.app
/-- `K` and the call-by-value `S`, as trees -/
def kT : Tree := .X ◇ (.X ◇ .X ◇ .X ◇ .X ◇ .X)
def sT : Tree := .X ◇ .X ◇ .X
def iT : Tree := sT ◇ kT ◇ kT
/-- `\y z u. y z u`, a delayed application -/
def dT : Tree := sT ◇ (sT ◇ (kT ◇ sT) ◇ (sT ◇ (kT ◇ (sT ◇ (kT ◇ sT))) ◇
  (sT ◇ (sT ◇ (kT ◇ sT) ◇ (sT ◇ (kT ◇ kT) ◇ (sT ◇ (kT ◇ sT) ◇ kT))) ◇ (kT ◇ kT)))) ◇ (kT ◇ (kT ◇ iT))
/-- the call-by-name `S`: `\x y. S x (dT y)` -/
def nT : Tree := sT ◇ (sT ◇ (kT ◇ sT) ◇ (sT ◇ (kT ◇ kT) ◇ sT)) ◇ (kT ◇ dT)
/-- `\a b. b a` -/
def fT : Tree := sT ◇ (kT ◇ (sT ◇ iT)) ◇ (sT ◇ (kT ◇ kT) ◇ iT)
/-- `\g n x. n f (\m d. x (g g m)) x`: converts `N j` (with `g` = itself) to a numeral whose zero is the identity -/
def wT : Tree := sT ◇ (sT ◇ (kT ◇ sT) ◇ (sT ◇ (kT ◇ (sT ◇ (kT ◇ sT))) ◇ (sT ◇ (kT ◇ (sT ◇ (sT ◇ (kT ◇ sT) ◇ (sT ◇ (sT
  ◇ (kT ◇ sT) ◇ (sT ◇ (kT ◇ kT) ◇ iT)) ◇ (kT ◇ (kT ◇ fT)))))) ◇ (sT ◇ (kT ◇ (sT ◇ (kT ◇ (sT ◇ (sT ◇ (kT ◇ sT) ◇ (sT ◇
  (kT ◇ (sT ◇ (kT ◇ sT))) ◇ (sT ◇ (kT ◇ (sT ◇ (kT ◇ kT))) ◇ (sT ◇ (kT ◇ kT) ◇ iT)))))))) ◇ (sT ◇ (sT ◇ (kT ◇ sT) ◇ (sT ◇
  (kT ◇ (sT ◇ (kT ◇ sT))) ◇ (sT ◇ (kT ◇ (sT ◇ (kT ◇ (sT ◇ (kT ◇ sT))))) ◇ (sT ◇ (kT ◇ (sT ◇ (kT ◇ (sT ◇ (kT ◇ (sT ◇ (kT
  ◇ sT))))))) ◇ (sT ◇ (sT ◇ (kT ◇ sT) ◇ (sT ◇ (kT ◇ (sT ◇ (kT ◇ sT))) ◇ (sT ◇ (kT ◇ (sT ◇ (kT ◇ (sT ◇ (kT ◇ sT))))) ◇
  (sT ◇ (kT ◇ (sT ◇ (kT ◇ (sT ◇ (kT ◇ (sT ◇ (kT ◇ sT))))))) ◇ (sT ◇ (kT ◇ (sT ◇ (kT ◇ (sT ◇ (kT ◇ (sT ◇ (kT ◇ kT)))))))
  ◇ (sT ◇ (kT ◇ (sT ◇ (kT ◇ (sT ◇ (kT ◇ kT))))) ◇ (sT ◇ (kT ◇ (sT ◇ (kT ◇ kT))) ◇ (sT ◇ (kT ◇ kT) ◇ iT)))))))) ◇ (sT ◇
  (kT ◇ (sT ◇ (kT ◇ (sT ◇ (kT ◇ (sT ◇ (kT ◇ kT))))))) ◇ (sT ◇ (kT ◇ (sT ◇ (kT ◇ (sT ◇ (kT ◇ kT))))) ◇ (sT ◇ (kT ◇ (sT ◇
  (kT ◇ kT))) ◇ (sT ◇ (kT ◇ kT) ◇ iT))))))))) ◇ (kT ◇ (kT ◇ (kT ◇ (sT ◇ (kT ◇ kT) ◇ iT))))))))) ◇ (kT ◇ (kT ◇ iT))

theorem kT_rep : Rep .K kT.tm := by
  intro x y s s' h
  have h1 : Go1 (.ap kT.tm x s) (.rt (.K1 x) s) := by go1
  exact (h1.trans (h _)).tail rfl

theorem dT_run (y z u s) : Go1 (.ap (.S2 (.S2 (.K1 y) (.K1 z)) iT.tm) u s) (.ap y z (.s1 iT.tm u :: s)) := by go1
theorem dT_arg (u s) : Arg u (.s1 iT.tm u :: s) s := fun v => by go1

theorem nT_rep : Rep .S nT.tm := by
  intro x y z s s' s'' h h'
  obtain ⟨v, h1, hv⟩ : ∃ v, (∀ s, Go1 (.ap nT.tm x s) (.rt v s)) ∧ ∃ w, (∀ s, Go1 (.ap v y s) (.rt w s)) ∧
      ∀ s, ∃ s3, Go1 (.ap w z s) (.ap x z s3) ∧ Arg (.S2 (.S2 (.K1 y) (.K1 z)) iT.tm) s3 s := by
    apply Exists.intro; constructor
    · intro s; go1
    apply Exists.intro; constructor
    · intro s; go1
    intro s
    apply Exists.intro; constructor
    · go1
    · intro v; go1
  obtain ⟨w, h2, hw⟩ := hv
  obtain ⟨s3, h3, h4⟩ := hw s''
  exact ⟨_, s3, ((((h1 s).trans (h _)).trans (h2 _)).trans (h' _)).trans h3, h4, fun u t => ⟨_, dT_run y z u t, dT_arg u t⟩⟩

/-! ### Conversion of numerals -/
/-- `v` is the value of `wT wT n` -/
def Conv (n v : Tm) : Prop := ∀ s, Go1 (.ap (wT ◇ wT).tm n s) (.rt v s)
theorem conv_zero : ∃ v, Conv .X v ∧ ∀ x s, Go1 (.ap v x s) (.rt x s) := by
  apply Exists.intro; constructor
  · intro s; go1
  · intro x s; go1
theorem conv_succ (n) : ∃ v v', Conv (.num n) v ∧ Conv n v' ∧ ∀ x s, Go1 (.ap v x s) (.ap x v' s) := by
  apply Exists.intro; apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · intro s; go1
  rotate_left
  · intro x s; go1
  · intro s; go1
theorem Conv.unique {n v v'} (h : Conv n v) (h' : Conv n v') : v = v' := by
  have key : ∀ {a b c : Cfg}, Go a b → Go a c → nx b = none → nx c = none → b = c := by
    intro a b c h1 h2 h3 h4
    have e1 := mem_eval.2 ⟨h1, h3⟩
    have e2 := mem_eval.2 ⟨h2, h4⟩
    exact Part.mem_unique e1 e2
  have := key (h []).to_reflTransGen (h' []).to_reflTransGen rfl rfl
  cases this; rfl
theorem conv (j : ℕ) : ∃ v, Conv (N j) v ∧ NumRep j v := by
  induction j with
  | zero => exact conv_zero
  | succ j ih =>
    obtain ⟨n, h1, h2⟩ := ih
    obtain ⟨v, v', h3, h4, h5⟩ := conv_succ (N j)
    obtain rfl := h1.unique h4
    exact ⟨v, h3, _, h2, h5⟩

/-! ### Programs -/
/-- `\n. p (wT wT n) K K` -/
def prT (p : Tree) : Tree := sT ◇ (sT ◇ (sT ◇ (kT ◇ p) ◇ (wT ◇ wT)) ◇ (kT ◇ kT)) ◇ (kT ◇ kT)
abbrev kks (n : Tm) : List Fr := [.s1 (kT ◇ kT).tm n, .s1 (kT ◇ kT).tm n]
theorem prT_run (p : Tree) {n v} (h : Conv n v) : Go (.ap (prT p).tm n []) (.ap p.tm v (kks n)) := by
  obtain ⟨v', h1, h2⟩ : ∃ v', Go (.ap (prT p).tm n []) (.ap p.tm v' (kks n)) ∧ Conv n v' := by
    apply Exists.intro; constructor
    · go
    · intro s; go1
  rwa [h.unique h2]
theorem kk_rep (n) : StRep [.K, .K] (kks n) := by
  have a : ∀ s, Arg kT.tm (.s1 (kT ◇ kT).tm n :: s) s := fun s v => by go1
  exact ⟨kT.tm, _, kT_rep, ⟨kT.tm, _, kT_rep, rfl, a _⟩, a _⟩

/-- translation of the S/K terms -/
def tr : A3.Tm → Tree
  | .K => kT
  | .S => nT
  | .app t u => tr t ◇ tr u
  | .num _ => .X
theorem tr_rep : ∀ {t : A3.Tm}, A3.NoNum t → Rep t (tr t).tm
  | .K, _ => kT_rep
  | .S, _ => nT_rep
  | .app _ _, h => ⟨_, _, tr_rep h.1, tr_rep h.2, fun w s => ⟨_, .single rfl, arg_arg w s⟩⟩

theorem kk_halts {c} (h : Sim (.K, [.K, .K]) c) : H c := by
  obtain ⟨f, u, p, x, s, e, hf, hx, hs, rfl⟩ := h
  simp only [List.cons.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨y, s', h1, h2, h3⟩ := hs
  obtain rfl : s' = [] := h2
  exact (H_go (hf _ _ _ _ h3).to_reflTransGen).2 ⟨0, .halt rfl⟩
end A4
