import IntermediateMachine.A4.Term.Pieces
/-! Closures that represent values and stacks of the tree machine, and one tick of the coded computation. -/
namespace A4.Term
open A3.Term

/-! ### Behaviour of the closures -/
def RK1 (a V : Cl) : Prop := ∀ y Q s, Fut (V, y :: Q :: s) (· = (Q, a :: s))
def RK (V : Cl) : Prop := ∀ x Q s, ∃ k, Fut (V, x :: Q :: s) (· = (Q, k :: s)) ∧ RK1 x k
/-- `Q'` is the stack `Q` with an argument that satisfies `P` on it -/
def RArg (P : Cl → Prop) (Q Q' : Cl) : Prop := ∀ v s, ∃ a, P a ∧ Fut (Q', v :: s) (· = (v, a :: Q :: s))
/-- `Q'` receives `w`, then makes a tick, then applies `v` to `w` with the stack `Q` -/
def RTick (v Q Q' : Cl) : Prop := ∀ w k s, ∃ u, Fut (Q', w :: k :: s) (· = (k, u :: s)) ∧ ∀ s, Fut (u, s) (· = (v, w :: Q :: s))
def RS1f (b z Q Q' : Cl) : Prop := ∀ v s, ∃ Q1, Fut (Q', v :: s) (· = (b, z :: Q1 :: s)) ∧ RTick v Q Q1
def RS2 (a b V : Cl) : Prop := ∀ z Q s, ∃ Q', Fut (V, z :: Q :: s) (· = (a, z :: Q' :: s)) ∧ RS1f b z Q Q'
def RS1 (a V : Cl) : Prop := ∀ y Q s, ∃ V', Fut (V, y :: Q :: s) (· = (Q, V' :: s)) ∧ RS2 a y V'
def RS (V : Cl) : Prop := ∀ x Q s, ∃ V', Fut (V, x :: Q :: s) (· = (Q, V' :: s)) ∧ RS1 x V'
def RX (V : Cl) : Prop := ∀ f Q s, ∃ k Q', Fut (V, f :: Q :: s) (· = (f, k :: Q' :: s)) ∧ RK k ∧ RArg RS Q Q'
def RApp (p q V : Cl) : Prop := ∀ a Q s, ∃ Q', Fut (V, a :: Q :: s) (· = (p, q :: Q' :: s)) ∧ RArg (· = a) Q Q'
def RNum (n V : Cl) : Prop := ∀ x s, Fut (V, x :: s) (· = (x, n :: s))

/-- `V` represents the value `t` -/
def VRep : Tm → Cl → Prop
  | .X, V => RX V
  | .S, V => RS V
  | .K, V => RK V
  | .K1 a, V => ∃ a', VRep a a' ∧ RK1 a' V
  | .S1 a, V => ∃ a', VRep a a' ∧ RS1 a' V
  | .S2 a b, V => ∃ a' b', VRep a a' ∧ VRep b b' ∧ RS2 a' b' V
  | .app p q, V => ∃ p' q', VRep p p' ∧ VRep q q' ∧ RApp p' q' V
  | .num n, V => ∃ n', VRep n n' ∧ RNum n' V
/-- `Q` represents the stack, with the closure `b` at the bottom -/
def FRep (b : Cl) : List Fr → Cl → Prop
  | [], Q => ∀ s, Fut (Q, s) (· = (b, s))
  | .arg a :: st, Q => ∃ Q0, FRep b st Q0 ∧ RArg (VRep a) Q0 Q
  | .s1 y z :: st, Q => ∃ y' z' Q0, VRep y y' ∧ VRep z z' ∧ FRep b st Q0 ∧ RS1f y' z' Q0 Q
  | .s2 v :: st, Q => ∃ v' Q0, VRep v v' ∧ FRep b st Q0 ∧ RTick v' Q0 Q
/-- the state `B` represents the configuration, above the stack `s` of the Krivine machine -/
def CR (b : Cl) (s : List Cl) : Cfg → St → Prop
  | .ap f x st, B => ∃ F X Q, VRep f F ∧ VRep x X ∧ FRep b st Q ∧ B = (F, X :: Q :: s)
  | .rt v st, B => ∃ V Q, VRep v V ∧ FRep b st Q ∧ B = (Q, V :: s)
/-- `l`, applied to `pre`, is the computation started from `c`. -/
def Sm (b : Cl) (c : Cfg) (l : Cl) (pre : List Cl) : Prop := ∀ s, Fut (l, pre ++ s) (CR b s c)

theorem fut_eq {A B : St} {G} (h : Fut A (· = B)) (g : G B) : Fut A G := h.andThen fun _ e => fut_now (e ▸ g)

/-- a micro-step without tick -/
theorem cr_free {b s c c' B} (h : micro c = some (0, c')) (hB : CR b s c B) : Fut B (CR b s c') := by
  rcases c with ⟨f, x, st⟩ | ⟨v, st⟩
  · obtain ⟨F, X, Q, hF, hX, hQ, rfl⟩ := hB
    cases f <;> simp only [micro, Option.some.injEq, Prod.mk.injEq, true_and] at h <;> subst h
    case X =>
      obtain ⟨k, Q', e, hk, hq⟩ := hF X Q s
      exact fut_eq e ⟨_, _, _, hX, hk, ⟨_, hQ, hq⟩, rfl⟩
    case S =>
      obtain ⟨V, e, h⟩ := hF X Q s
      exact fut_eq e ⟨_, _, ⟨_, hX, h⟩, hQ, rfl⟩
    case K =>
      obtain ⟨V, e, h⟩ := hF X Q s
      exact fut_eq e ⟨_, _, ⟨_, hX, h⟩, hQ, rfl⟩
    case K1 a =>
      obtain ⟨a', ha, h⟩ := hF
      exact fut_eq (h X Q s) ⟨_, _, ha, hQ, rfl⟩
    case S1 a =>
      obtain ⟨a', ha, h⟩ := hF
      obtain ⟨V, e, h⟩ := h X Q s
      exact fut_eq e ⟨_, _, ⟨_, _, ha, hX, h⟩, hQ, rfl⟩
    case S2 a b =>
      obtain ⟨a', b', ha, hb, h⟩ := hF
      obtain ⟨Q', e, h⟩ := h X Q s
      exact fut_eq e ⟨_, _, _, ha, hX, ⟨_, _, _, hb, hX, hQ, h⟩, rfl⟩
    case app p q =>
      obtain ⟨p', q', hp, hq, h⟩ := hF
      obtain ⟨Q', e, h⟩ := h X Q s
      exact fut_eq e ⟨_, _, _, hp, hq, ⟨_, hQ, fun v s => let ⟨a, h1, h2⟩ := h v s; ⟨a, h1 ▸ hX, h2⟩⟩, rfl⟩
    case num n =>
      obtain ⟨n', hn, h⟩ := hF
      exact fut_eq (h X (Q :: s)) ⟨_, _, _, hX, hn, hQ, rfl⟩
  · obtain ⟨V, Q, hV, hQ, rfl⟩ := hB
    rcases st with _ | ⟨_ | _ | _, st⟩ <;> simp only [micro, Option.some.injEq, Prod.mk.injEq, true_and, reduceCtorEq,
      false_and, one_ne_zero] at h <;> subst h
    · obtain ⟨Q0, h0, h⟩ := hQ
      obtain ⟨a', ha, h⟩ := h V s
      exact fut_eq h ⟨_, _, _, hV, ha, h0, rfl⟩
    · obtain ⟨y', z', Q0, hy, hz, h0, h⟩ := hQ
      obtain ⟨Q1, e, h⟩ := h V s
      exact fut_eq e ⟨_, _, _, hy, hz, ⟨_, _, hV, h0, h⟩, rfl⟩

/-- One tick: the coded computation returns a value to the closure `b`, or gives the rest `u` of the computation to its argument. -/
theorem sm_cases (b : Cl) (l : Cl) (pre : List Cl) : ∀ (m : ℕ) (c : Cfg), pot c ≤ m → Sm b c l pre →
    (HaltsWithin c 0 ∧ ∀ s, Fut (l, pre ++ s) fun B => ∃ v, B = (b, v :: s)) ∨
    (¬ HaltsWithin c 0 ∧ ∃ c', (∀ t, HaltsWithin c (t + 1) ↔ HaltsWithin c' t) ∧
      ∀ k s, Fut (l, pre ++ k :: s) fun B => ∃ u, B = (k, u :: s) ∧ Sm b c' u []) := by
  intro m
  induction m with
  | zero =>
    intro c hm h
    rcases e : micro c with _ | ⟨d, c'⟩
    · rcases c with ⟨f, x, st⟩ | ⟨v, st⟩
      · cases f <;> simp [micro] at e
      · rcases st with _ | ⟨_ | _ | _, st⟩ <;> simp [micro] at e
        exact .inl ⟨.halt rfl, fun s => (h s).andThen fun _ ⟨V, Q, _, hQ, e⟩ => e ▸ (hQ _).andThen fun _ e => fut_now ⟨V, e⟩⟩
    · rcases micro_tick e with rfl | rfl
      · have := pot_lt e; omega
      · rcases c with ⟨f, x, st⟩ | ⟨v, st⟩
        · cases f <;> simp [micro] at e
        · rcases st with _ | ⟨_ | _ | _, st⟩ <;> simp [micro] at e
          refine .inr ⟨(hw_tick rfl).1, _, (hw_tick rfl).2, fun k s => (h (k :: s)).andThen ?_⟩
          rintro _ ⟨V, Q, hV, ⟨v', Q0, hv, h0, h1⟩, rfl⟩
          obtain ⟨u, e, h2⟩ := h1 V k s
          exact fut_eq e ⟨u, rfl, fun s => fut_eq (h2 s) ⟨_, _, _, hv, hV, h0, rfl⟩⟩
  | succ m ih =>
    intro c hm h
    rcases e : micro c with _ | ⟨d, c'⟩
    · rcases c with ⟨f, x, st⟩ | ⟨v, st⟩
      · cases f <;> simp [micro] at e
      · rcases st with _ | ⟨_ | _ | _, st⟩ <;> simp [micro] at e
        exact .inl ⟨.halt rfl, fun s => (h s).andThen fun _ ⟨V, Q, _, hQ, e⟩ => e ▸ (hQ _).andThen fun _ e => fut_now ⟨V, e⟩⟩
    · rcases micro_tick e with rfl | rfl
      · have := pot_lt e
        simp only [hw_free e]
        exact ih c' (by omega) fun s => (h s).andThen fun _ => cr_free e
      · rcases c with ⟨f, x, st⟩ | ⟨v, st⟩
        · cases f <;> simp [micro] at e
        · rcases st with _ | ⟨_ | _ | _, st⟩ <;> simp [micro] at e
          refine .inr ⟨(hw_tick rfl).1, _, (hw_tick rfl).2, fun k s => (h (k :: s)).andThen ?_⟩
          rintro _ ⟨V, Q, hV, ⟨v', Q0, hv, h0, h1⟩, rfl⟩
          obtain ⟨u, e, h2⟩ := h1 V k s
          exact fut_eq e ⟨u, rfl, fun s => fut_eq (h2 s) ⟨_, _, _, hv, hV, h0, rfl⟩⟩

/-! ### The codes -/
theorem rk_code (e) : RK (.mk tK e) := fun x Q s =>
  ⟨_, by adv; exact fut_now rfl, fun y Q s => by adv; exact fut_now rfl⟩
theorem rs_code (e) : RS (.mk tS e) := fun x Q s => by
  refine ⟨_, by adv; exact fut_now rfl, fun y Q s => ⟨_, by adv; exact fut_now rfl, fun z Q s => ⟨_, by adv; exact fut_now rfl,
    fun v s => ⟨_, by adv; exact fut_now rfl, fun w k s => ⟨_, by adv; exact fut_now rfl, fun s => by adv; exact fut_now rfl⟩⟩⟩⟩⟩
theorem rx_code (e) : VRep .X (.mk tX e) := fun f Q s =>
  ⟨_, _, by adv; exact fut_now rfl, rk_code _, fun v s => ⟨_, rs_code _, by adv; exact fut_now rfl⟩⟩
theorem rapp_code (y x a b e) : RApp x y (.mk tApp (y :: x :: a :: b :: e)) := fun a Q s =>
  ⟨_, by adv; exact fut_now rfl, fun v s => ⟨_, rfl, by adv; exact fut_now rfl⟩⟩
end A4.Term
