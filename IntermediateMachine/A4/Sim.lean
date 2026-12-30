import IntermediateMachine.A4.Primrec
import IntermediateMachine.A4.Compiler
/-! The tree machine simulates the S/K machine of A3 (call by name). -/
namespace A4
open Relation StateTransition

/-- the micro-step, without the ticks -/
def nx : Cfg → Option Cfg
  | .ap .X f s => some (.ap f .K (.arg .S :: s))
  | .ap .K x s => some (.rt (.K1 x) s)
  | .ap (.K1 a) _ s => some (.rt a s)
  | .ap .S x s => some (.rt (.S1 x) s)
  | .ap (.S1 x) y s => some (.rt (.S2 x y) s)
  | .ap (.S2 x y) z s => some (.ap x z (.s1 y z :: s))
  | .ap (.app p q) a s => some (.ap p q (.arg a :: s))
  | .ap (.num n) x s => some (.ap x n s)
  | .rt _ [] => none
  | .rt v (.arg a :: s) => some (.ap v a s)
  | .rt v (.s1 y z :: s) => some (.ap y z (.s2 v :: s))
  | .rt w (.s2 v :: s) => some (.ap v w s)
theorem micro_nx (c) : (micro c).map Prod.snd = nx c := by unfold micro nx; split <;> rfl
abbrev Go := Reaches nx
abbrev Go1 := Reaches₁ nx

/-- The run from `c` halts. -/
def H (c : Cfg) : Prop := ∃ t, HaltsWithin c t
theorem H_nx {c c'} (h : nx c = some c') : H c ↔ H c' := by
  rw [← micro_nx, Option.map_eq_some_iff] at h
  obtain ⟨⟨d, c''⟩, h, rfl⟩ := h
  constructor
  · rintro ⟨t, ht⟩
    cases ht with
    | halt h' => rw [h] at h'; cases h'
    | more h' a => rw [h] at h'; cases h'; exact ⟨_, a⟩
  · rintro ⟨t, ht⟩; exact ⟨_, .more h ht⟩
theorem H_go {c c'} (h : Go c c') : H c ↔ H c' := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ h ih => exact ih.trans (H_nx h)
/-- A run that comes back to `P` for ever does not halt. -/
theorem not_H {P : Cfg → Prop} (h : ∀ c, P c → ∃ c', Go1 c c' ∧ P c') {c} (hc : P c) : ¬ H c := by
  have key : ∀ c, (∃ c', Go c c' ∧ P c') → ∃ c1, nx c = some c1 ∧ ∃ c', Go c1 c' ∧ P c' := by
    rintro c ⟨c', h1, h2⟩
    rcases h1.cases_head with rfl | ⟨c1, h3, h4⟩
    · obtain ⟨c'', h5, h6⟩ := h c h2
      obtain ⟨c1, h7, h8⟩ := TransGen.head'_iff.1 h5
      exact ⟨c1, h7, c'', h8, h6⟩
    · exact ⟨c1, h3, c', h4, h2⟩
  rintro ⟨t, ht⟩
  have : ∃ c', Go c c' ∧ P c' := ⟨c, .refl, hc⟩
  clear hc
  induction ht with
  | halt h0 =>
    obtain ⟨c1, h1, _⟩ := key _ this
    rw [← micro_nx, h0] at h1; cases h1
  | more h0 _ ih =>
    obtain ⟨c1, h1, h2⟩ := key _ this
    rw [← micro_nx, h0] at h1; cases h1
    exact ih h2

/-- runs as long as the configuration is explicit -/
macro "go" : tactic => `(tactic| (repeat refine ReflTransGen.head rfl ?_) <;> exact .refl)
/-- the same, with at least one step -/
macro "go1" : tactic => `(tactic| (refine TransGen.head' rfl ?_; go))

/-! ### Representation of the S/K terms -/
/-- The frames `s` give the argument `y`, and `s'` remains. -/
def Arg (y : Tm) (s s' : List Fr) : Prop := ∀ v, Go1 (.rt v s) (.ap v y s')
theorem arg_arg (y s) : Arg y (.arg y :: s) s := fun _ => .single rfl

def NumRep : ℕ → Tm → Prop
  | 0, f => ∀ x s, Go1 (.ap f x s) (.rt x s)
  | j + 1, f => ∃ n, NumRep j n ∧ ∀ x s, Go1 (.ap f x s) (.ap x n s)
def AppRep (x y f : Tm) : Prop := ∀ w s, ∃ s', Go1 (.ap f w s) (.ap x y s') ∧ Arg w s' s
/-- `f` behaves like the S/K term `t` -/
def Rep : A3.Tm → Tm → Prop
  | .K, f => ∀ x y s s', Arg y s s' → Go1 (.ap f x s) (.rt x s')
  | .S, f => ∀ x y z s s' s'', Arg y s s' → Arg z s' s'' →
      ∃ D s3, Go1 (.ap f x s) (.ap x z s3) ∧ Arg D s3 s'' ∧ AppRep y z D
  | .app t u, f => ∃ x y, Rep t x ∧ Rep u y ∧ AppRep x y f
  | .num j, f => NumRep j f
def StRep : List A3.Tm → List Fr → Prop
  | [], s => s = []
  | t :: p, s => ∃ y s', Rep t y ∧ StRep p s' ∧ Arg y s s'
def Sim (st : A3.State) (c : Cfg) : Prop :=
  ∃ f u p x s, st.2 = u :: p ∧ Rep st.1 f ∧ Rep u x ∧ StRep p s ∧ c = .ap f x s

theorem sim_step {t p t' p' q c} (hq : q ≠ []) (h : A3.nu (t, p) = some (t', p')) (hs : Sim (t, p ++ q) c) :
    ∃ c', Go1 c c' ∧ Sim (t', p' ++ q) c' := by
  obtain ⟨f, u, r, x, s, e, hf, hx, hr, rfl⟩ := hs
  simp only at e hf
  -- a value returned to a non-empty stack
  have ret : ∀ {l : List A3.Tm} {v t s}, l ≠ [] → Rep t v → StRep l s → ∃ c', Go1 (.rt v s) c' ∧ Sim (t, l) c' := by
    intro l v t s hl hv hs
    cases l with
    | nil => exact absurd rfl hl
    | cons b l =>
      obtain ⟨y, s', h1, h2, h3⟩ := hs
      exact ⟨_, h3 v, _, _, _, _, _, rfl, hv, h1, h2, rfl⟩
  cases t with
  | app a b =>
    simp only [A3.nu, A3.micro, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨x', y', h1, h2, h3⟩ := hf
    obtain ⟨s', h4, h5⟩ := h3 x s
    exact ⟨_, h4, _, _, _, _, _, rfl, h1, h2, (e ▸ ⟨x, s, hx, hr, h5⟩ : StRep (p ++ q) s'), rfl⟩
  | K =>
    rcases p with _ | ⟨x1, _ | ⟨y1, p⟩⟩ <;> simp only [A3.nu, A3.micro, Option.map_some, Option.map_none, Option.some.injEq,
      Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨y, s', h1, h2, h3⟩ := hr
    obtain ⟨c', h4, h5⟩ := ret (by simp [hq]) hx h2
    exact ⟨c', (hf _ _ _ _ h3).trans h4, h5⟩
  | S =>
    rcases p with _ | ⟨x1, _ | ⟨y1, _ | ⟨z1, p⟩⟩⟩ <;> simp only [A3.nu, A3.micro, Option.map_some, Option.map_none,
      Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨y, s', h1, ⟨z, s'', h2, h3, h4⟩, h5⟩ := hr
    obtain ⟨D, s3, h6, h7, h8⟩ := hf _ _ _ _ _ _ h5 h4
    exact ⟨_, h6, _, _, _, _, _, rfl, hx, h2, ⟨D, s'', ⟨y, z, h1, h2, h8⟩, h3, h7⟩, rfl⟩
  | num j =>
    rcases p with _ | ⟨x1, p⟩
    · rcases j with _ | j <;> simp [A3.nu, A3.micro] at h
    · simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rcases j with _ | j <;> simp only [A3.nu, A3.micro, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h <;>
        obtain ⟨rfl, rfl⟩ := h
      · obtain ⟨c', h4, h5⟩ := ret (by simp [hq]) hx hr
        exact ⟨c', (hf _ _).trans h4, h5⟩
      · obtain ⟨n, h1, h2⟩ := hf
        exact ⟨_, h2 _ _, _, _, _, _, _, rfl, hx, h1, hr, rfl⟩

/-- Simulation of a complete run, with at least one more argument on the stack: it halts iff the S/K run ends. -/
theorem sim_run {st q c} (hq : q ≠ []) (hs : Sim (st.1, st.2 ++ q) c)
    (hend : (eval A3.nu st).Dom → A3.R st (.K, [])) (hK : ∀ c, Sim (.K, q) c → H c) :
    H c ↔ (eval A3.nu st).Dom := by
  constructor
  · intro h
    by_contra hd
    refine not_H (P := fun c => ∃ st, Sim (st.1, st.2 ++ q) c ∧ ¬ (eval A3.nu st).Dom) ?_ ⟨st, hs, hd⟩ h
    rintro c ⟨st, hs, hd⟩
    rcases h : A3.nu st with _ | st'
    · exact absurd (Part.dom_iff_mem.2 ⟨st, mem_eval.2 ⟨.refl, h⟩⟩) hd
    · obtain ⟨c', h1, h2⟩ := sim_step hq h hs
      exact ⟨c', h1, st', h2, by rwa [← reaches_eval (.single h)]⟩
  · intro hd
    have key : ∀ st', A3.R st st' → ∃ c', Go c c' ∧ Sim (st'.1, st'.2 ++ q) c' := by
      intro st' h
      induction h with
      | refl => exact ⟨c, .refl, hs⟩
      | tail _ h ih =>
        obtain ⟨c', h1, h2⟩ := ih
        obtain ⟨c'', h3, h4⟩ := sim_step hq h h2
        exact ⟨c'', h1.trans h3.to_reflTransGen, h4⟩
    obtain ⟨c', h1, h2⟩ := key _ (hend hd)
    exact (H_go h1).2 (hK _ h2)
end A4
