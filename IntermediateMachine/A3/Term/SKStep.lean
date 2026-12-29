import IntermediateMachine.A3.Term.Behaviour
/-! One tick of the coded S/K computation, and the codes of S, K, application and numerals. -/
namespace A3.Term
open A3 (Tm State micro HaltsWithin)

theorem AppRep.mono {Hx Hy Hx' Hy' : Cl → Prop} {X} (h : AppRep Hx Hy X) (h1 : ∀ x, Hx x → Hx' x) (h2 : ∀ x, Hy x → Hy' x) :
    AppRep Hx' Hy' X := fun P Q s hP => (h P Q s hP).andThen fun _ ⟨x, Q', a, b, c⟩ =>
  fut_now ⟨x, Q', h1 _ a, b.mono h2 fun _ h => h, c⟩

/-- The computation has halted (`Stops`), or makes one tick (`Ticks`). -/
def Stops (l : Cl) (pre : List Cl) : Prop := ∀ s, Fut (l, pre ++ s) fun B => HaltedFalse B s
def Ticks (st' : State) (l : Cl) (pre : List Cl) : Prop :=
  ∀ k s, Fut (l, pre ++ k :: s) fun B => ∃ k' u, B = (k, k' :: u :: s) ∧ Simulates st' u []

theorem haltsWithin_zero {st} (h : micro st = none) : HaltsWithin st 0 := .halt h
theorem haltsWithin_tick {st st'} (h : micro st = some (1, st')) :
    ¬ HaltsWithin st 0 ∧ ∀ t, HaltsWithin st (t + 1) ↔ HaltsWithin st' t := by
  have key : ∀ t, HaltsWithin st t → ∃ u, t = u + 1 ∧ HaltsWithin st' u := by
    intro t ht
    cases ht with
    | halt h' => rw [h] at h'; cases h'
    | more h' a => rw [h] at h'; cases h'; exact ⟨_, Nat.add_comm _ _, a⟩
  refine ⟨fun h0 => ?_, fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · obtain ⟨u, hu, _⟩ := key _ h0; omega
  · obtain ⟨u, hu, a⟩ := key _ ht
    obtain rfl : t = u := by omega
    exact a
  · rw [Nat.add_comm]; exact .more h ht
theorem haltsWithin_free {st st'} (h : micro st = some (0, st')) (t) : HaltsWithin st t ↔ HaltsWithin st' t := by
  constructor
  · intro ht
    cases ht with
    | halt h' => rw [h] at h'; cases h'
    | more h' a => rw [h] at h'; cases h'; rwa [Nat.zero_add]
  · intro ht; have := HaltsWithin.more h ht; rwa [Nat.zero_add] at this

/-- One tick: the coded computation follows the S/K machine. -/
theorem simulates_cases (l : Cl) (pre : List Cl) : ∀ (m : ℕ) (st : State), A3.size st ≤ m → Simulates st l pre →
    (HaltsWithin st 0 ∧ Stops l pre) ∨
    (¬ HaltsWithin st 0 ∧ ∃ st', (∀ t, HaltsWithin st (t + 1) ↔ HaltsWithin st' t) ∧ Ticks st' l pre) := by
  intro m
  induction m with
  | zero =>
    intro st h
    have := st.1.size_pos
    unfold A3.size at h; omega
  | succ m ih =>
    intro st hm h
    -- a micro-step without tick
    have zero : ∀ st', micro st = some (0, st') → Simulates st' l pre → (HaltsWithin st 0 ∧ Stops l pre) ∨
        (¬ HaltsWithin st 0 ∧ ∃ st', (∀ t, HaltsWithin st (t + 1) ↔ HaltsWithin st' t) ∧ Ticks st' l pre) := by
      intro st' hp hc
      have ht := A3.size_pas hp
      simp only [haltsWithin_free hp]
      exact ih st' (by omega) hc
    have stop : micro st = none → (∀ X Q s, TmRep st.1 X → StRep st.2 Q → Fut (X, Q :: s) fun B => HaltedFalse B s) →
        (HaltsWithin st 0 ∧ Stops l pre) ∨
        (¬ HaltsWithin st 0 ∧ ∃ st', (∀ t, HaltsWithin st (t + 1) ↔ HaltsWithin st' t) ∧ Ticks st' l pre) := by
      intro hp k
      exact .inl ⟨.halt hp, fun s => (h s).andThen fun _ ⟨X, Q, a, b, c⟩ => c ▸ k X Q s a b⟩
    obtain ⟨t, p⟩ := st
    cases t with
    | app t u =>
      refine zero (t, u :: p) rfl fun s => (h s).andThen ?_
      rintro _ ⟨X, Q, a, b, rfl⟩
      exact (a _ Q s b).andThen fun _ ⟨x, Q', c, d, e⟩ => fut_now ⟨x, Q', c, d, e⟩
    | num j =>
      cases p with
      | nil =>
        refine stop (by cases j <;> rfl) fun X Q s a b => ?_
        cases j with
        | zero => exact a.2 Q s b
        | succ j => exact a.2 Q s b
      | cons x p =>
        cases j with
        | zero =>
          refine zero (x, p) rfl fun s => (h s).andThen ?_
          rintro _ ⟨X, Q, a, b, rfl⟩
          exact (a.1 _ _ Q s b).andThen fun _ ⟨x, Q', c, d, e⟩ => fut_now ⟨x, Q', c, d, e⟩
        | succ j =>
          refine zero (x, .num j :: p) rfl fun s => (h s).andThen ?_
          rintro _ ⟨X, Q, a, b, rfl⟩
          exact (a.1 _ _ Q s b).andThen fun _ ⟨x, Q', c, d, e⟩ => fut_now ⟨x, Q', c, d, e⟩
    | K =>
      match p with
      | [] => exact stop rfl fun X Q s a b => a.2.1 Q s b
      | [x] => exact stop rfl fun X Q s a b => a.2.2 _ Q s b
      | x :: y :: p =>
        refine zero (x, p) rfl fun s => (h s).andThen ?_
        rintro _ ⟨X, Q, a, b, rfl⟩
        exact (a.1 _ _ _ Q s b).andThen fun _ ⟨x, Q', c, d, e⟩ => fut_now ⟨x, Q', c, d, e⟩
    | S =>
      match p with
      | [] => exact stop rfl fun X Q s a b => a.2.1 Q s b
      | [x] => exact stop rfl fun X Q s a b => a.2.2.1 _ Q s b
      | [x, y] => exact stop rfl fun X Q s a b => a.2.2.2 _ _ Q s b
      | x :: y :: z :: p =>
        have hp : micro (.S, x :: y :: z :: p) = some (1, x, z :: .app y z :: p) := rfl
        refine .inr ⟨(haltsWithin_tick hp).1, _, (haltsWithin_tick hp).2, fun k s => (h (k :: s)).andThen ?_⟩
        rintro _ ⟨X, Q, a, b, rfl⟩
        refine (a.1 _ _ _ _ Q k s b).andThen ?_
        rintro _ ⟨k', u, rfl, x', Q', c, d, e⟩
        exact fut_now ⟨k', u, rfl, fun s => (e s).andThen fun _ e => fut_now ⟨x', Q', c, d, e⟩⟩

/-! ### The codes -/
/-- The closure of `cons`, the same during the whole computation. -/
abbrev consC : Cl := .mk cCons [.mk cY []]

theorem krep_code (e) : KRep (.mk cK e) := by
  refine ⟨fun Hx Hy P Q s h => ?_, fun Q s h => ?_, fun H Q s h => ?_⟩
  · adv; refine h.use fun x T hx hT => ?_
    adv; refine hT.use fun y T' hy hT' => ?_
    adv; exact fut_now ⟨_, _, hx, hT', rfl⟩
  · adv; refine h.use fun e => ?_
    exact fut_now ⟨_, rfl⟩
  · adv; refine h.use fun x T hx hT => ?_
    adv; refine hT.use fun e => ?_
    exact fut_now ⟨_, rfl⟩

theorem srep_code (a0 a1 a2 a3 a4 a5 e) : SRep (.mk cS (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: consC :: e)) := by
  refine ⟨fun Hx Hy Hz P Q k s h => ?_, fun Q s h => ?_, fun H Q s h => ?_, fun H H' Q s h => ?_⟩
  · adv; refine h.use fun x T hx hT => ?_
    adv; refine hT.use fun y T' hy hT' => ?_
    adv; refine hT'.use fun z T'' hz hT'' => ?_
    adv; refine fut_now ⟨_, _, rfl, x,
      .mk p49 (k :: T'' :: z :: T' :: y :: T :: x :: Q :: a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: consC :: e), hx, ?hc, fun s => ?hr⟩
    case hr => adv; exact fut_now rfl
    case hc =>
      intro k' s'
      adv; refine fut_now ⟨_, _, hz, ?_, rfl⟩
      intro k' s'
      adv; refine fut_now ⟨_, _, ?_, hT'', rfl⟩
      intro P' Q' s'' hQ
      adv; refine fut_now ⟨_, _, hy, ?_, rfl⟩
      intro k' s'
      adv; exact fut_now ⟨_, _, hz, hQ, rfl⟩
  · adv; refine h.use fun e => ?_
    exact fut_now ⟨_, rfl⟩
  · adv; refine h.use fun x T hx hT => ?_
    adv; refine hT.use fun e => ?_
    exact fut_now ⟨_, rfl⟩
  · adv; refine h.use fun x T hx hT => ?_
    adv; refine hT.use fun x T hx hT => ?_
    adv; refine hT.use fun e => ?_
    exact fut_now ⟨_, rfl⟩

theorem apprep_code {Hx Hy : Cl → Prop} {x y} (hx : Hx x) (hy : Hy y) (a0 a1 a2 a3 a4 e) :
    AppRep Hx Hy (.mk p62 (y :: x :: a0 :: a1 :: a2 :: a3 :: a4 :: consC :: e)) := by
  intro P Q s h
  adv; refine fut_now ⟨_, _, hx, ?_, rfl⟩
  intro k s
  adv; exact fut_now ⟨_, _, hy, h, rfl⟩

def Red (X Y : Cl) : Prop := ∀ s, Fut (X, s) (· = (Y, s))
theorem SRep.red {X Y} (r : Red X Y) (h : SRep Y) : SRep X :=
  ⟨fun _ _ _ _ _ _ _ a => use_eq (r _) (h.1 _ _ _ _ _ _ _ a), fun _ _ a => use_eq (r _) (h.2.1 _ _ a),
   fun _ _ _ a => use_eq (r _) (h.2.2.1 _ _ _ a), fun _ _ _ _ a => use_eq (r _) (h.2.2.2 _ _ _ _ a)⟩
theorem KRep.red {X Y} (r : Red X Y) (h : KRep Y) : KRep X :=
  ⟨fun _ _ _ _ _ a => use_eq (r _) (h.1 _ _ _ _ _ a), fun _ _ a => use_eq (r _) (h.2.1 _ _ a),
   fun _ _ _ a => use_eq (r _) (h.2.2 _ _ _ a)⟩

/-- `a T` is the stack `s_j :: T`. -/
def NumStack (j : ℕ) (a : Cl) : Prop :=
  ∀ T k s, Fut (a, T :: k :: s) fun B => ∃ h, NumRep j h ∧ B = (k, h :: T :: s)
theorem numStack_zero (e) : NumStack 0 (.mk cZero e) := by
  intro T k s
  adv; refine fut_now ⟨_, ⟨fun Hx P Q s h => ?_, fun Q s h => ?_⟩, rfl⟩
  · adv; refine h.use fun x T hx hT => ?_
    adv; exact fut_now ⟨_, _, hx, hT, rfl⟩
  · adv; exact h.use fun e => fut_now ⟨_, rfl⟩
theorem numStack_succ {j a} (ha : NumStack j a) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 e) :
    NumStack (j + 1) (.mk p5 (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a :: e)) := by
  intro T k s
  adv; refine fut_now ⟨_, ⟨fun Hx P Q s h => ?_, fun Q s h => ?_⟩, rfl⟩
  · adv; refine h.use fun x T hx hT => ?_
    adv; refine fut_now ⟨_, _, hx, ?_, rfl⟩
    intro k s
    adv; refine (ha _ _ _).andThen ?_
    rintro _ ⟨h, h1, rfl⟩
    exact fut_now ⟨_, _, h1, hT, rfl⟩
  · adv; exact h.use fun e => fut_now ⟨_, rfl⟩
end A3.Term
