import IntermediateMachine.H0.Combinators
import Mathlib.Computability.TuringMachine.Config
/-! Numbers and lists as S/K terms; runs without counting ticks.
Arguments are never evaluated in advance: `Le X Y` says that `X` reduces to `Y` in head position. -/
namespace H0
open StateTransition Relation

/-- the micro-step, without the bits; a state that reads a bit is blocked -/
def nu (s : State) : Option State :=
  match micro s with
  | .free s' | .tick s' => some s'
  | _ => none
abbrev Rn := Reaches nu
abbrev R1 := Reaches₁ nu
/-- the run from `A` reaches a state satisfying `P`; `Fut1`: after at least one micro-step -/
def Fut (A : State) (P : State → Prop) : Prop := ∃ B, Rn A B ∧ P B
def Fut1 (A : State) (P : State → Prop) : Prop := ∃ B, R1 A B ∧ P B

theorem r_refl {A} : Rn A A := .refl
theorem r_trans {A B C} (h : Rn A B) (k : Rn B C) : Rn A C := .trans h k
theorem r_app {t u p x} (h : Rn (t, u :: p) x) : Rn (t ⬝ u, p) x := .head rfl h
theorem r_K {a b p x} (h : Rn (a, p) x) : Rn (.K, a :: b :: p) x := .head rfl h
theorem r_S {a b c p x} (h : Rn (a, c :: (b ⬝ c) :: p) x) : Rn (.S, a :: b :: c :: p) x := .head rfl h
theorem r_I {a p x} (h : Rn (a, p) x) : Rn (I, a :: p) x := r_app (r_app (r_S (r_K h)))
theorem Fut.trans {A B P} (h : Rn A B) : Fut B P → Fut A P := fun ⟨C, h1, h2⟩ => ⟨C, h.trans h1, h2⟩
theorem f_app {t u p P} : Fut (t, u :: p) P → Fut (t ⬝ u, p) P := .trans (r_app .refl)
theorem f_K {a b p P} : Fut (a, p) P → Fut (.K, a :: b :: p) P := .trans (r_K .refl)
theorem f_S {a b c p P} : Fut (a, c :: (b ⬝ c) :: p) P → Fut (.S, a :: b :: c :: p) P := .trans (r_S .refl)
theorem f_I {a p P} : Fut (a, p) P → Fut (I, a :: p) P := .trans (r_I .refl)
theorem f1_app {t u p P} : Fut (t, u :: p) P → Fut1 (t ⬝ u, p) P := fun ⟨C, h1, h2⟩ => ⟨C, .head' rfl h1, h2⟩
theorem Fut1.trans {A B P} (h : Rn A B) : Fut1 B P → Fut1 A P := fun ⟨C, h1, h2⟩ => ⟨C, .trans_right h h1, h2⟩
theorem Fut1.andThen {A P Q} (h : Fut1 A P) (k : ∀ B, P B → Fut B Q) : Fut1 A Q :=
  let ⟨B, h1, h2⟩ := h
  let ⟨C, h3, h4⟩ := k B h2
  ⟨C, .trans_left h1 h3, h4⟩
theorem Fut1.fut {A P} : Fut1 A P → Fut A P := fun ⟨B, h1, h2⟩ => ⟨B, h1.to_reflTransGen, h2⟩
theorem halt {A P} (h : P A) : Fut A P := ⟨A, .refl, h⟩

/-- runs as long as the head is S, K, I or an application, then concludes if possible -/
macro "skh" : tactic => `(tactic| (
  repeat
    with_reducible
      first
      | apply r_app | apply r_K | apply r_S | apply r_I
      | apply f1_app | apply f_app | apply f_K | apply f_S | apply f_I
  try (with_reducible exact r_refl)))

/-- `X` behaves like `Y` in head position -/
def Le (X Y : Tm) : Prop := ∀ s, Rn (X, s) (Y, s)

def RepN : ℕ → Tm → Prop
  | 0, X => ∀ a b s, Rn (X, a :: b :: s) (a, s)
  | n + 1, X => ∀ a b s, Fut (X, a :: b :: s) fun B => ∃ p, RepN n p ∧ B = (b, p :: s)
def RepL : List ℕ → Tm → Prop
  | [], X => ∀ a b s, Rn (X, a :: b :: s) (a, s)
  | h :: t, X => ∀ a b s, Fut (X, a :: b :: s) fun B => ∃ H T, RepN h H ∧ RepL t T ∧ B = (b, H :: T :: s)

theorem RepN.le {n X Y} (h : Le X Y) (hY : RepN n Y) : RepN n X := by
  cases n with
  | zero => exact fun a b s => (h _).trans (hY a b s)
  | succ n => exact fun a b s => .trans (h _) (hY a b s)
theorem RepL.le {v X Y} (h : Le X Y) (hY : RepL v Y) : RepL v X := by
  cases v with
  | nil => exact fun a b s => (h _).trans (hY a b s)
  | cons n v => exact fun a b s => .trans (h _) (hY a b s)
/-- using a nonzero number (a nonempty list, a numeral) in head position -/
theorem RepN.use {n N a b s P} (h : RepN (n + 1) N) (k : ∀ p, RepN n p → Fut (b, p :: s) P) :
    Fut (N, a :: b :: s) P := by
  obtain ⟨_, h1, p, hp, rfl⟩ := h a b s
  exact .trans h1 (k p hp)
theorem RepL.use {n v N a b s P} (h : RepL (n :: v) N) (k : ∀ H T, RepN n H → RepL v T → Fut (b, H :: T :: s) P) :
    Fut (N, a :: b :: s) P := by
  obtain ⟨_, h1, p, q, hp, hq, rfl⟩ := h a b s
  exact .trans h1 (k p q hp hq)
theorem repN_zero : RepN 0 .K := fun a b s => by skh
theorem repL_nil : RepL [] .K := fun a b s => by skh
theorem repN_succ {n X N} (h : ∀ s, Rn (X, s) (SC, N :: s)) (hN : RepN n N) : RepN (n + 1) X := fun a b s => by
  refine .trans (h _) ?_
  unfold SC; skh
  refine halt ⟨_, ?_, rfl⟩
  exact hN.le fun s => by skh
theorem repL_cons {n v X N V} (h : ∀ s, Rn (X, s) (CN, N :: V :: s)) (hN : RepN n N) (hV : RepL v V) :
    RepL (n :: v) X := fun a b s => by
  refine .trans (h _) ?_
  unfold CN; skh
  refine halt ⟨_, _, ?_, ?_, rfl⟩
  · exact hN.le fun s => by skh
  · exact hV.le fun s => by skh

/-- head and tail -/
theorem rep_head {v V X a b} (hV : RepL v V) (ha : Le a .K) (hb : Le b .K) (h : ∀ s, Rn (X, s) (V, a :: b :: s)) :
    RepN v.headI X := by
  cases v with
  | nil => exact repN_zero.le fun s => (h s).trans ((hV _ _ _).trans (ha s))
  | cons n v =>
    cases n with
    | zero =>
      intro c d s
      obtain ⟨_, h1, H, T, h2, h3, rfl⟩ := hV a b (c :: d :: s)
      exact (h _).trans (h1.trans ((hb _).trans (r_K (h2 c d s))))
    | succ n =>
      intro c d s
      exact .trans (h _) (hV.use fun H T h1 _ => .trans (hb _) (f_K (h1 c d s)))
theorem rep_tail {v V X a b} (hV : RepL v V) (ha : Le a .K) (hb : ∀ h t s, Rn (b, h :: t :: s) (t, s))
    (h : ∀ s, Rn (X, s) (V, a :: b :: s)) : RepL v.tail X := by
  cases v with
  | nil => exact repL_nil.le fun s => (h s).trans ((hV _ _ _).trans (ha s))
  | cons n v =>
    cases v with
    | nil =>
      intro c d s
      obtain ⟨_, h1, H, T, h2, h3, rfl⟩ := hV a b (c :: d :: s)
      exact (h _).trans (h1.trans ((hb _ _ _).trans (h3 c d s)))
    | cons m v =>
      intro c d s
      exact .trans (h _) (hV.use fun H T _ h1 => .trans (hb _ _ _) (h1 c d s))

/-- double -/
theorem rep_double : ∀ n {X N x}, RepN n N → Le x DL → (∀ s, Rn (X, s) (DL, x :: N :: s)) → RepN (2 * n) X := by
  intro n
  induction n with
  | zero =>
    intro X N x hN hx h a b s
    refine r_trans (h _) ?_
    unfold DL; skh
    refine r_trans (hN _ _ _) ?_
    skh
  | succ n ih =>
    intro X N x hN hx h
    show RepN (2 * n + 1 + 1) X
    intro a b s
    refine .trans (h _) ?_
    unfold DL; skh
    refine hN.use fun p hp => ?_
    skh
    refine halt ⟨_, ?_, rfl⟩
    refine repN_succ (N := ?N0) ?h ?r
    case h => intro s; skh
    refine ih (N := ?NN) (x := ?xx) ?h1 ?h2 ?h3
    case h3 => intro s; skh; exact hx _
    · exact hp.le fun s => by skh
    · exact fun s => r_trans (by skh) (hx s)

end H0
