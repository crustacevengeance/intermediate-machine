import IntermediateMachine.H0.Term.Pieces
import IntermediateMachine.H0.Basic
/-! The closure of the piece `cE` decides `H0.E` on every coded word: it reads the program, then runs it. -/
namespace H0.Term
open A3.Term
open scoped Classical

/-- the machine of `H0` stops on a word -/
abbrev MHalts := H0.Halts

def BitIs (b : Bool) (c : Cl) : Prop := ∀ x y s, Fut (c, x :: y :: s) (· = (cond b y x, s))
/-- `W` is a coded word. -/
def WRep : List Bool → Cl → Prop
  | [], W => ∀ k a b s, Fut (W, k :: a :: b :: s) (· = (b, s))
  | b :: l, W => ∀ k s, Fut (W, k :: s) fun B => ∃ c T, BitIs b c ∧ WRep l T ∧ B = (k, c :: T :: s)
/-- the empty stack of terms -/
def NilS (Q : Cl) : Prop := ∀ k w a b s, Fut (Q, k :: w :: a :: b :: s) (· = (a, s))
theorem NilS.use {Q k w a b s G} (h : NilS Q) (g : Fut (a, s) G) : Fut (Q, k :: w :: a :: b :: s) G := use_eq (h _ _ _ _ _) g

def AppR (Hx Hy : Cl → Prop) (X : Cl) : Prop :=
  ∀ P Q s, P Q → Fut (X, Q :: s) fun B => ∃ x Q', Hx x ∧ Cons Hy P Q' ∧ B = (x, Q' :: s)
def KR (X : Cl) : Prop :=
  (∀ Hx Hy P Q s, Cons Hx (Cons Hy P) Q → Fut (X, Q :: s) fun B => ∃ x Q', Hx x ∧ P Q' ∧ B = (x, Q' :: s)) ∧
  (∀ Q w a b s, NilS Q → Fut (X, Q :: w :: a :: b :: s) (· = (a, s))) ∧
  (∀ H Q w a b s, Cons H NilS Q → Fut (X, Q :: w :: a :: b :: s) (· = (a, s)))
def SR (X : Cl) : Prop :=
  (∀ Hx Hy Hz P Q w s, Cons Hx (Cons Hy (Cons Hz P)) Q → Fut (X, Q :: w :: s) fun B => ∃ k, B = (w, k :: s) ∧
    ∀ c T s, Fut (k, c :: T :: s) fun B => ∃ x Q', Hx x ∧ Cons Hz (Cons (AppR Hy Hz) P) Q' ∧ B = (x, Q' :: T :: s)) ∧
  (∀ Q w a b s, NilS Q → Fut (X, Q :: w :: a :: b :: s) (· = (a, s))) ∧
  (∀ H Q w a b s, Cons H NilS Q → Fut (X, Q :: w :: a :: b :: s) (· = (a, s))) ∧
  (∀ H H' Q w a b s, Cons H (Cons H' NilS) Q → Fut (X, Q :: w :: a :: b :: s) (· = (a, s)))
def RR (X : Cl) : Prop :=
  (∀ Hx Hy P Q w s, Cons Hx (Cons Hy P) Q → Fut (X, Q :: w :: s) fun B => ∃ k, B = (w, k :: s) ∧
    ∃ x y Q', Hx x ∧ Hy y ∧ P Q' ∧ ∀ d c T s, BitIs d c → Fut (k, c :: T :: s) (· = (cond d y x, Q' :: T :: s))) ∧
  (∀ Q w a b s, NilS Q → Fut (X, Q :: w :: a :: b :: s) (· = (a, s))) ∧
  (∀ H Q w a b s, Cons H NilS Q → Fut (X, Q :: w :: a :: b :: s) (· = (a, s)))
def TmR : H0.Tm → Cl → Prop
  | .S => SR
  | .K => KR
  | .R => RR
  | .app t u => AppR (TmR t) (TmR u)
def StR : List H0.Tm → Cl → Prop
  | [] => NilS
  | t :: p => Cons (TmR t) (StR p)

notation "consC" => Cl.mk cCons

theorem kr_code (e) : KR (.mk cK e) := by
  refine ⟨fun Hx Hy P Q s h => ?_, fun Q w a b s h => ?_, fun H Q w a b s h => ?_⟩
  · adv; refine h.use fun x T hx hT => ?_
    adv; refine hT.use fun y T' hy hT' => ?_
    adv; exact fut_now ⟨_, _, hx, hT', rfl⟩
  · adv; exact h.use (fut_now rfl)
  · adv; refine h.use fun x T hx hT => ?_
    adv; exact hT.use (fut_now rfl)
theorem sr_code (a0 a1 a2 a3 a4 a5 ec e) : SR (.mk cS (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: consC ec :: e)) := by
  refine ⟨fun Hx Hy Hz P Q w s h => ?_, fun Q w a b s h => ?_, fun H Q w a b s h => ?_, fun H H' Q w a b s h => ?_⟩
  · adv; refine h.use fun x T hx hT => ?_
    adv; refine hT.use fun y T' hy hT' => ?_
    adv; refine hT'.use fun z T'' hz hT'' => ?_
    adv; refine fut_now ⟨_, rfl, fun c T s => ?_⟩
    adv; refine fut_now ⟨_, _, hx, ?hc, rfl⟩
    intro k' s'
    adv; refine fut_now ⟨_, _, hz, ?_, rfl⟩
    intro k' s'
    adv; refine fut_now ⟨_, _, ?_, hT'', rfl⟩
    intro P' Q' s'' hQ
    adv; refine fut_now ⟨_, _, hy, ?_, rfl⟩
    intro k' s'
    adv; exact fut_now ⟨_, _, hz, hQ, rfl⟩
  · adv; exact h.use (fut_now rfl)
  · adv; refine h.use fun x T hx hT => ?_
    adv; exact hT.use (fut_now rfl)
  · adv; refine h.use fun x T hx hT => ?_
    adv; refine hT.use fun x T hx hT => ?_
    adv; exact hT.use (fut_now rfl)
theorem rr_code (e) : RR (.mk cR e) := by
  refine ⟨fun Hx Hy P Q w s h => ?_, fun Q w a b s h => ?_, fun H Q w a b s h => ?_⟩
  · adv; refine h.use fun x T hx hT => ?_
    adv; refine hT.use fun y T' hy hT' => ?_
    adv; refine fut_now ⟨_, rfl, x, y, T', hx, hy, hT', fun d c T s hc => ?_⟩
    adv; exact use_eq (hc _ _ _) (fut_now rfl)
  · adv; exact h.use (fut_now rfl)
  · adv; refine h.use fun x T hx hT => ?_
    adv; exact hT.use (fut_now rfl)
theorem nilS_code (e) : NilS (.mk cNil4 e) := fun k w a b s => by adv; exact fut_now rfl

def Red (X Y : Cl) : Prop := ∀ s, Fut (X, s) (· = (Y, s))
theorem KR.red {X Y} (r : Red X Y) (h : KR Y) : KR X :=
  ⟨fun _ _ _ _ _ a => use_eq (r _) (h.1 _ _ _ _ _ a), fun _ _ _ _ _ a => use_eq (r _) (h.2.1 _ _ _ _ _ a),
   fun _ _ _ _ _ _ a => use_eq (r _) (h.2.2 _ _ _ _ _ _ a)⟩
theorem SR.red {X Y} (r : Red X Y) (h : SR Y) : SR X :=
  ⟨fun _ _ _ _ _ _ _ a => use_eq (r _) (h.1 _ _ _ _ _ _ _ a), fun _ _ _ _ _ a => use_eq (r _) (h.2.1 _ _ _ _ _ a),
   fun _ _ _ _ _ _ a => use_eq (r _) (h.2.2.1 _ _ _ _ _ _ a), fun _ _ _ _ _ _ _ a => use_eq (r _) (h.2.2.2 _ _ _ _ _ _ _ a)⟩

/-! ### The run -/
def tsz : H0.Tm → ℕ
  | .app t u => tsz t + tsz u + 1
  | _ => 1
def ssz (st : H0.State) : ℕ := tsz st.1 + (st.2.map tsz).sum

theorem not_mhalts_nil_tick {s s'} (h : H0.micro s = .tick s') : ¬ MHalts s [] := by unfold MHalts; rw [H0.halts_tick h]; simp
theorem not_mhalts_nil_read {s a b} (h : H0.micro s = .read a b) : ¬ MHalts s [] := by unfold MHalts; rw [H0.halts_read h]; simp

/-- `RunOK l`: on the word `l`, the coded run of any state gives the right answer. -/
def RunOK (l : List Bool) : Prop := ∀ (t : H0.Tm) (p : List H0.Tm) X Q W a b s,
    TmR t X → StR p Q → WRep l W → Fut (X, Q :: W :: a :: b :: s) (· = (if MHalts (t, p) l then a else b, s))

theorem run_step (l : List Bool) (next : ∀ c l', l = c :: l' → RunOK l') : ∀ (m : ℕ) (t : H0.Tm) (p : List H0.Tm),
    ssz (t, p) ≤ m → ∀ X Q W a b s, TmR t X → StR p Q → WRep l W →
      Fut (X, Q :: W :: a :: b :: s) (· = (if MHalts (t, p) l then a else b, s)) := by
  intro m
  induction m with
  | zero => intro t p h; exfalso; unfold ssz at h; cases t <;> simp [tsz] at h
  | succ m ih =>
    intro t p hm X Q W a b s hX hQ hW
    have stop : H0.micro (t, p) = .stop → Fut (X, Q :: W :: a :: b :: s) (· = (a, s)) →
        Fut (X, Q :: W :: a :: b :: s) (· = (if MHalts (t, p) l then a else b, s)) := by
      intro h1 h2; rwa [ite_eq_left (show MHalts (t, p) l from .stop h1)]
    match t, p, hX, hQ with
    | .app t u, p, hX, hQ =>
      refine (hX _ Q _ hQ).andThen ?_
      rintro _ ⟨x, Q', h1, h2, rfl⟩
      rw [show MHalts (.app t u, p) l ↔ MHalts (t, u :: p) l from H0.halts_free rfl]
      exact ih t (u :: p) (by simp [ssz, tsz] at hm ⊢; omega) _ _ _ _ _ _ h1 h2 hW
    | .K, [], hX, hQ => exact stop rfl (hX.2.1 _ _ _ _ _ hQ)
    | .K, [x], hX, hQ => exact stop rfl (hX.2.2 _ _ _ _ _ _ hQ)
    | .K, x :: y :: p, hX, hQ =>
      refine (hX.1 _ _ _ Q _ hQ).andThen ?_
      rintro _ ⟨x', Q', h1, h2, rfl⟩
      rw [show MHalts (.K, x :: y :: p) l ↔ MHalts (x, p) l from H0.halts_free rfl]
      exact ih x p (by simp [ssz, tsz] at hm ⊢; omega) _ _ _ _ _ _ h1 h2 hW
    | .R, [], hX, hQ => exact stop rfl (hX.2.1 _ _ _ _ _ hQ)
    | .R, [x], hX, hQ => exact stop rfl (hX.2.2 _ _ _ _ _ _ hQ)
    | .R, x :: y :: p, hX, hQ =>
      refine (hX.1 _ _ _ Q _ _ hQ).andThen ?_
      rintro _ ⟨k, rfl, x', y', Q', h1, h2, h3, h4⟩
      match l, next, hW with
      | [], _, hW =>
        rw [ite_eq_right (not_mhalts_nil_read (s := (.R, x :: y :: p)) (a := (x, p)) (b := (y, p)) rfl)]
        exact hW _ _ _ _
      | c :: l, next, hW =>
        refine (hW _ _).andThen ?_
        rintro _ ⟨c', T, h5, h6, rfl⟩
        refine use_eq (h4 c _ _ _ h5) ?_
        have e : MHalts (.R, x :: y :: p) (c :: l) ↔ MHalts (cond c y x, p) l := by
          rw [show MHalts (.R, x :: y :: p) (c :: l) ↔ _ from H0.halts_read rfl]
          simp only [List.cons.injEq]
          constructor
          · rintro ⟨_, _, ⟨rfl, rfl⟩, h⟩; cases c <;> exact h
          · intro h; exact ⟨_, _, ⟨rfl, rfl⟩, by cases c <;> exact h⟩
        rw [e]
        refine next c l rfl _ p _ _ _ _ _ _ ?_ h3 h6
        cases c <;> assumption
    | .S, [], hX, hQ => exact stop rfl (hX.2.1 _ _ _ _ _ hQ)
    | .S, [x], hX, hQ => exact stop rfl (hX.2.2.1 _ _ _ _ _ _ hQ)
    | .S, [x, y], hX, hQ => exact stop rfl (hX.2.2.2 _ _ _ _ _ _ _ hQ)
    | .S, x :: y :: z :: p, hX, hQ =>
      refine (hX.1 _ _ _ _ Q _ _ hQ).andThen ?_
      rintro _ ⟨k, rfl, h3⟩
      match l, next, hW with
      | [], _, hW =>
        rw [ite_eq_right (not_mhalts_nil_tick (s := (.S, x :: y :: z :: p)) (s' := (x, z :: .app y z :: p)) rfl)]
        exact hW _ _ _ _
      | c :: l, next, hW =>
        refine (hW _ _).andThen ?_
        rintro _ ⟨c', T, h5, h6, rfl⟩
        refine (h3 _ _ _).andThen ?_
        rintro _ ⟨x', Q', h7, h8, rfl⟩
        have e : MHalts (.S, x :: y :: z :: p) (c :: l) ↔ MHalts (x, z :: .app y z :: p) l := by
          rw [show MHalts (.S, x :: y :: z :: p) (c :: l) ↔ _ from H0.halts_tick rfl]
          simp
        rw [e]
        exact next c l rfl _ _ _ _ _ _ _ _ h7 h8 h6
theorem run_code : ∀ l, RunOK l
  | [] => fun t p => run_step [] (fun _ _ h => by cases h) _ t p le_rfl
  | c :: l => fun t p => run_step (c :: l) (fun _ _ h => by cases h; exact run_code l) _ t p le_rfl

/-! ### The reader -/

theorem reader (ec e) : ∀ (f : ℕ) (l : List Bool), l.length ≤ f → ∀ W, WRep l W →
    (∀ a, H0.readF f l = some a → ∀ k s, Fut (Cl.mk cRd (consC ec :: e), Cl.mk cRd (consC ec :: e) :: k :: W :: s) fun B => ∃ X W', TmR a.1 X ∧ WRep a.2 W' ∧
      a.2.length < l.length ∧ B = (k, X :: W' :: s)) ∧
    (H0.readF f l = none → ∀ k y n s, Fut (Cl.mk cRd (consC ec :: e), Cl.mk cRd (consC ec :: e) :: k :: W :: y :: n :: s) (· = (n, s))) := by
  intro f
  induction f with
  | zero =>
    intro l hl W hW
    obtain rfl : l = [] := List.length_eq_zero_iff.1 (by omega)
    exact ⟨fun a h => by simp [H0.readF] at h, fun _ k y n s => by adv; exact hW _ _ _ _⟩
  | succ f ih =>
    intro l hl W hW
    match l, hl, hW with
    | [], _, hW => exact ⟨fun a h => by simp [H0.readF] at h, fun _ k y n s => by adv; exact hW _ _ _ _⟩
    | [false], _, hW =>
      refine ⟨fun a h => by simp [H0.readF] at h, fun _ k y n s => ?_⟩
      adv; refine (hW _ _).andThen ?_
      rintro _ ⟨c, T, h1, h2, rfl⟩
      adv; refine use_eq (h1 _ _ _) ?_
      adv; exact h2 _ _ _ _
    | false :: b :: l, hl, hW =>
        refine ⟨fun a h k s => ?_, fun h => by simp [H0.readF] at h⟩
        simp only [H0.readF, Option.some.injEq] at h
        subst h
        adv; refine (hW _ _).andThen ?_
        rintro _ ⟨c, T, h1, h2, rfl⟩
        adv; refine use_eq (h1 _ _ _) ?_
        adv; refine (h2 _ _).andThen ?_
        rintro _ ⟨c, T, h1, h2, rfl⟩
        adv; refine fut_now ⟨_, _, ?_, h2, by simp, rfl⟩
        cases b
        · exact SR.red (fun s => by adv; exact h1 _ _ _) (sr_code _ _ _ _ _ _ _ _)
        · exact KR.red (fun s => by adv; exact h1 _ _ _) (kr_code _)
    | true :: l, hl, hW =>
        have ex : H0.readF (f + 1) (true :: l) = (H0.readF f l).bind fun a => (H0.readF f a.2).map fun b => (.app a.1 b.1, b.2) := rfl
        have hl' : l.length ≤ f := by simpa using hl
        rw [ex]
        refine ⟨fun a h k s => ?_, fun h k y n s => ?_⟩
        · obtain ⟨a1, e1, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨b1, e2, rfl⟩ := Option.map_eq_some_iff.1 h
          adv; refine (hW _ _).andThen ?_
          rintro _ ⟨c, T, h1, h2, rfl⟩
          adv; refine use_eq (h1 _ _ _) ?_
          adv until cRd
          refine ((ih l hl' T h2).1 _ e1 _ _).andThen ?_
          rintro _ ⟨X, W1, h3, h4, h5, rfl⟩
          adv until cRd
          refine ((ih _ (by omega) W1 h4).1 _ e2 _ _).andThen ?_
          rintro _ ⟨Y, W2, h6, h7, h8, rfl⟩
          adv; refine fut_now ⟨_, _, ?_, h7, by simp; omega, rfl⟩
          intro P Q s hP
          adv; refine fut_now ⟨_, _, h3, ?_, rfl⟩
          intro k s
          adv; exact fut_now ⟨_, _, h6, hP, rfl⟩
        · adv; refine (hW _ _).andThen ?_
          rintro _ ⟨c, T, h1, h2, rfl⟩
          adv; refine use_eq (h1 _ _ _) ?_
          adv until cRd
          rcases e1 : H0.readF f l with _ | a1
          · exact (ih l hl' T h2).2 e1 _ _ _ _
          · rw [e1, Option.bind_some, Option.map_eq_none_iff] at h
            refine ((ih l hl' T h2).1 _ e1 _ _).andThen ?_
            rintro _ ⟨X, W1, h3, h4, h5, rfl⟩
            adv until cRd
            exact (ih _ (by omega) W1 h4).2 h _ _ _ _

/-- `X` decides `A` on the coded words. -/
def Dec (A : List Bool → Prop) (q : Cl) : Prop :=
  ∀ l W, WRep l W → ∀ y n s, Fut (q, W :: y :: n :: s) (· = (if A l then y else n, s))

theorem dec_E (ec e) : Dec H0.E (.mk cE (consC ec :: e)) := by
  intro l W hW y n s
  adv until cRd
  rcases h : H0.readF l.length l with _ | a
  · rw [ite_eq_right (by rintro ⟨a, h', _⟩; rw [H0.readTm, h] at h'; cases h')]
    exact (reader ec e _ l le_rfl W hW).2 h _ _ _ _
  · refine ((reader ec e _ l le_rfl W hW).1 _ h _ _).andThen ?_
    rintro _ ⟨X, W', h1, h2, _, rfl⟩
    have e : H0.E l ↔ MHalts (a.1, [.R]) a.2 := by
      constructor
      · rintro ⟨b, h', k⟩; rw [H0.readTm, h] at h'; cases h'; exact k
      · exact fun k => ⟨a, h, k⟩
    rw [e]
    adv
    refine run_code a.2 _ _ _ _ _ _ _ _ h1 ?_ h2
    intro k s
    adv; exact fut_now ⟨_, _, rr_code _, nilS_code _, rfl⟩
end H0.Term
