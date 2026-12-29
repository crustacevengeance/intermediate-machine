import IntermediateMachine.Machine.Programs
import Mathlib.Logic.Relation
/-! Register machine. A register may be ABSENT (`none`): touching it blocks the machine
(on the tape: it looks for a mark that does not exist and runs away). -/
namespace Mach
open Function Relation
set_option linter.all false

inductive Instr (I S : Type) where
  | halt | inc (i : I) (s : S) | dec (i : I) (nz z : S)

variable {I S : Type} [DecidableEq I]

abbrev RC (I S : Type) := S × (I → Option ℕ)

inductive RS (δ : S → Instr I S) : RC I S → RC I S → Prop
  | inc {s r i s' v} : δ s = .inc i s' → r i = some v → RS δ (s, r) (s', update r i (some (v + 1)))
  | decS {s r i a b v} : δ s = .dec i a b → r i = some (v + 1) → RS δ (s, r) (a, update r i (some v))
  | decZ {s r i a b} : δ s = .dec i a b → r i = some 0 → RS δ (s, r) (b, r)

/-- the machine wants to touch an absent register -/
def Stuck (δ : S → Instr I S) (c : RC I S) : Prop :=
  ∃ i, c.2 i = none ∧ ((∃ s, δ c.1 = .inc i s) ∨ ∃ a b, δ c.1 = .dec i a b)

def Pos : Prog I → Type
  | .inc _ => Unit
  | .clr _ => Unit
  | .tch _ => Bool
  | .seq p q => Pos p ⊕ Pos q
  | .loop _ p => Option (Pos p)

def entry : (p : Prog I) → Pos p
  | .inc _ => ()
  | .clr _ => ()
  | .tch _ => false
  | .seq p _ => .inl (entry p)
  | .loop _ _ => none

def code : (p : Prog I) → (Pos p → S) → S → Pos p → Instr I S
  | .inc i, _, nx, _ => .inc i nx
  | .clr i, em, nx, a => .dec i (em a) nx
  | .tch i, em, _, false => .inc i (em true)
  | .tch i, _, nx, true => .dec i nx nx
  | .seq p q, em, _, .inl a => code p (fun x => em (.inl x)) (em (.inr (entry q))) a
  | .seq _ q, em, nx, .inr a => code q (fun x => em (.inr x)) nx a
  | .loop i p, em, nx, none => .dec i (em (some (entry p))) nx
  | .loop _ p, em, _, some a => code p (fun x => em (some x)) (em none) a

def tot (r : I → ℕ) : I → Option ℕ := fun i => some (r i)
theorem tot_update (r : I → ℕ) (i : I) (v : ℕ) : update (tot r) i (some v) = tot (update r i v) := by
  funext j; by_cases h : j = i
  · subst h; simp [tot]
  · simp [tot, h]

variable {δ : S → Instr I S}

/-- normal execution: the program computes `eval`. -/
theorem run_ok (p : Prog I) (hp : p.WF) (em : Pos p → S) (nx : S) (h : ∀ a, δ (em a) = code p em nx a) (r : I → ℕ) :
    TransGen (RS δ) (em (entry p), tot r) (nx, tot (p.eval r)) := by
  induction p generalizing nx r with
  | inc i =>
    have := RS.inc (δ := δ) (r := tot r) (v := r i) (h ()) rfl
    rw [tot_update] at this
    exact .single this
  | clr i =>
    have : ∀ v (r : I → ℕ), r i = v → TransGen (RS δ) (em (), tot r) (nx, tot (update r i 0)) := by
      intro v
      induction v with
      | zero =>
        intro r hr
        have e : update r i 0 = r := by rw [← hr, update_eq_self]
        rw [e]
        exact .single (.decZ (h ()) (by simp [tot, hr]))
      | succ v ih =>
        intro r hr
        have := RS.decS (δ := δ) (r := tot r) (v := v) (h ()) (by simp [tot, hr])
        rw [tot_update] at this
        have k := ih (update r i v) (update_self ..)
        rw [update_idem] at k
        exact .head this k
    exact this _ r rfl
  | tch i =>
    have a := RS.inc (δ := δ) (r := tot r) (v := r i) (h false) rfl
    rw [tot_update] at a
    have b := RS.decS (δ := δ) (r := tot (update r i (r i + 1))) (v := r i) (h true) (by simp [tot])
    rw [tot_update, update_idem, update_eq_self] at b
    exact .head a (.single b)
  | seq p q ihp ihq =>
    exact (ihp hp.1 _ _ (fun a => h (.inl a)) r).trans (ihq hp.2 _ _ (fun a => h (.inr a)) _)
  | loop i p ih =>
    have : ∀ v (r : I → ℕ), r i = v → TransGen (RS δ) (em none, tot r) (nx, tot (loopE i p.eval v r)) := by
      intro v
      induction v with
      | zero =>
        intro r hr
        exact .single (.decZ (h none) (by simp [tot, hr]))
      | succ v ihv =>
        intro r hr
        have a := RS.decS (δ := δ) (r := tot r) (v := v) (h none) (by simp [tot, hr])
        rw [tot_update] at a
        have b := ih hp.2 (fun x => em (some x)) (em none) (fun a => h (some a)) (update r i v)
        have c := ihv (p.eval (update r i v)) (by rw [Prog.frame p i hp.1, update_self])
        exact .head a (b.trans c)
    exact this _ r rfl

def Dom (r r' : I → Option ℕ) : Prop := ∀ j, r j ≠ none → r' j ≠ none
theorem Dom.trans {a b c : I → Option ℕ} (h : Dom a b) (k : Dom b c) : Dom a c := fun j x => k j (h j x)
theorem Dom.upd (r : I → Option ℕ) (i : I) (v : ℕ) : Dom r (update r i (some v)) := by
  intro j hj; by_cases e : j = i
  · subst e; simp
  · simpa [e] using hj

/-- Outcome of a piece of program started anywhere: stuck, or exited. -/
def Fin' (δ : S → Instr I S) (p : Prog I) (nx : S) (c : RC I S) : Prop :=
  ∃ d, ReflTransGen (RS δ) c d ∧
    (Stuck δ d ∨ (d.1 = nx ∧ (∀ j, ¬ p.W j → d.2 j = c.2 j) ∧ Dom c.2 d.2))

/-- From ANY position and ANY registers, the program exits or gets stuck. -/
theorem term (p : Prog I) (hp : p.WF) (em : Pos p → S) (nx : S) (h : ∀ a, δ (em a) = code p em nx a)
    (a : Pos p) (r : I → Option ℕ) : Fin' δ p nx (em a, r) := by
  induction p generalizing nx r with
  | inc i =>
    cases hr : r i with
    | none => exact ⟨_, .refl, .inl ⟨i, hr, .inl ⟨_, h a⟩⟩⟩
    | some v => exact ⟨_, .single (.inc (h a) hr), .inr ⟨rfl, fun j hj => update_of_ne hj _ _, Dom.upd _ _ _⟩⟩
  | clr i =>
    cases hr : r i with
    | none => exact ⟨_, .refl, .inl ⟨i, hr, .inr ⟨_, _, h a⟩⟩⟩
    | some v =>
      induction v generalizing r with
      | zero => exact ⟨_, .single (.decZ (h a) hr), .inr ⟨rfl, fun _ _ => rfl, fun _ x => x⟩⟩
      | succ v ih =>
        obtain ⟨d, h1, h2⟩ := ih (update r i (some v)) (update_self ..)
        refine ⟨d, .head (.decS (h a) hr) h1, h2.imp_right fun ⟨x, y, z⟩ => ⟨x, fun j hj => ?_, (Dom.upd _ _ _).trans z⟩⟩
        rw [y j hj]; exact update_of_ne hj _ _
  | tch i =>
    have two : ∀ r : I → Option ℕ, Fin' δ (.tch i) nx (em true, r) := by
      intro r
      cases hr : r i with
      | none => exact ⟨_, .refl, .inl ⟨i, hr, .inr ⟨_, _, h true⟩⟩⟩
      | some v =>
        cases v with
        | zero => exact ⟨_, .single (.decZ (h true) hr), .inr ⟨rfl, fun _ _ => rfl, fun _ x => x⟩⟩
        | succ v => exact ⟨_, .single (.decS (h true) hr), .inr ⟨rfl, fun j hj => update_of_ne hj _ _, Dom.upd _ _ _⟩⟩
    cases a with
    | true => exact two r
    | false =>
      cases hr : r i with
      | none => exact ⟨_, .refl, .inl ⟨i, hr, .inl ⟨_, h false⟩⟩⟩
      | some v =>
        obtain ⟨d, h1, h2⟩ := two (update r i (some (v + 1)))
        refine ⟨d, .head (.inc (h false) hr) h1, h2.imp_right fun ⟨x, y, z⟩ => ⟨x, fun j hj => ?_, (Dom.upd _ _ _).trans z⟩⟩
        rw [y j hj]; exact update_of_ne hj _ _
  | seq p q ihp ihq =>
    have two : ∀ b r, Fin' δ (.seq p q) nx (em (.inr b), r) := by
      intro b r
      obtain ⟨d, h1, h2⟩ := ihq hp.2 _ _ (fun a => h (.inr a)) b r
      exact ⟨d, h1, h2.imp_right fun ⟨x, y, z⟩ => ⟨x, fun j hj => y j fun k => hj (.inr k), z⟩⟩
    cases a with
    | inr b => exact two b r
    | inl a =>
      obtain ⟨⟨s, r'⟩, h1, h2⟩ := ihp hp.1 _ _ (fun a => h (.inl a)) a r
      rcases h2 with h2 | ⟨x, y, z⟩
      · exact ⟨_, h1, .inl h2⟩
      · cases x
        obtain ⟨d, k1, k2⟩ := two (entry q) r'
        exact ⟨d, h1.trans k1, k2.imp_right fun ⟨x', y', z'⟩ =>
          ⟨x', fun j hj => (y' j hj).trans (y j fun k => hj (.inl k)), z.trans z'⟩⟩
  | loop i p ih =>
    have top : ∀ r : I → Option ℕ, Fin' δ (.loop i p) nx (em none, r) := by
      intro r
      cases hr : r i with
      | none => exact ⟨_, .refl, .inl ⟨i, hr, .inr ⟨_, _, h none⟩⟩⟩
      | some v =>
        induction v generalizing r with
        | zero => exact ⟨_, .single (.decZ (h none) hr), .inr ⟨rfl, fun _ _ => rfl, fun _ x => x⟩⟩
        | succ v ihv =>
          obtain ⟨⟨s, r'⟩, h1, h2⟩ := ih hp.2 (fun x => em (some x)) (em none) (fun a => h (some a)) (entry p)
            (update r i (some v))
          have h0 := RS.decS (δ := δ) (h none) hr
          rcases h2 with h2 | ⟨x, y, z⟩
          · exact ⟨_, .head h0 h1, .inl h2⟩
          · cases x
            obtain ⟨d, k1, k2⟩ := ihv r' ((y i hp.1).trans (update_self ..))
            refine ⟨d, .head h0 (h1.trans k1), k2.imp_right fun ⟨x', y', z'⟩ =>
              ⟨x', fun j hj => ?_, ((Dom.upd _ _ _).trans z).trans z'⟩⟩
            have hj' : j ≠ i ∧ ¬ p.W j := not_or.1 hj
            rw [y' j hj, y j hj'.2]; exact update_of_ne hj'.1 _ _
    cases a with
    | none => exact top r
    | some a =>
      obtain ⟨⟨s, r'⟩, h1, h2⟩ := ih hp.2 (fun x => em (some x)) (em none) (fun a => h (some a)) a r
      rcases h2 with h2 | ⟨x, y, z⟩
      · exact ⟨_, h1, .inl h2⟩
      · cases x
        obtain ⟨d, k1, k2⟩ := top r'
        exact ⟨d, h1.trans k1, k2.imp_right fun ⟨x', y', z'⟩ =>
          ⟨x', fun j hj => (y' j hj).trans (y j fun k => hj (.inr k)), z.trans z'⟩⟩

/-- touch all the registers of a list -/
def tchs : List I → I → Prog I
  | [], i => .tch i
  | j :: l, i => .seq (.tch j) (tchs l i)
theorem tchs_WF (l : List I) (i : I) : (tchs l i).WF := by
  induction l with
  | nil => trivial
  | cons j l ih => exact ⟨trivial, ih⟩
theorem tchs_eval (l : List I) (i : I) (r : I → ℕ) : (tchs l i).eval r = r := by
  induction l with
  | nil => rfl
  | cons j l ih => exact ih

/-- after `tchs l`, all the registers of `l` are present (or the machine is stuck). -/
theorem tchs_run (l : List I) (i : I) (em : Pos (tchs l i) → S) (nx : S)
    (h : ∀ a, δ (em a) = code (tchs l i) em nx a) (r : I → Option ℕ) :
    ∃ d, ReflTransGen (RS δ) (em (entry _), r) d ∧
      (Stuck δ d ∨ (d.1 = nx ∧ (∀ j ∈ l, d.2 j ≠ none) ∧ Dom r d.2)) := by
  induction l generalizing r with
  | nil =>
    obtain ⟨d, h1, h2⟩ := term (tchs [] i) trivial em nx h (entry _) r
    exact ⟨d, h1, h2.imp_right fun ⟨x, _, z⟩ => ⟨x, by simp, z⟩⟩
  | cons j l ih =>
    cases hr : r j with
    | none => exact ⟨_, .refl, .inl ⟨j, hr, .inl ⟨_, h (.inl false)⟩⟩⟩
    | some v =>
      have a := RS.inc (δ := δ) (h (.inl false)) hr
      have b := RS.decS (δ := δ) (r := update r j (some (v + 1))) (v := v) (h (.inl true)) (update_self ..)
      rw [update_idem, ← hr, update_eq_self] at b
      obtain ⟨d, h1, h2⟩ := ih (fun x => em (.inr x)) (fun a => h (.inr a)) r
      refine ⟨d, .head a (.head b h1), h2.imp_right fun ⟨x, y, z⟩ => ⟨x, fun j' hj' => ?_, z⟩⟩
      rcases List.mem_cons.1 hj' with e | e
      · subst e; exact z _ (by simp [hr])
      · exact y _ e

/-! ### The whole machine. One ROUND = touch everything; compute; t := t+1; test. -/
section main
variable {k : ℕ} (n t o : Fin k) (q : Prog (Fin k))

def body : Prog (Fin k) := .seq (tchs (List.finRange k) n) (.seq q (.inc t))
abbrev MS := Pos (body n t q) ⊕ Bool
def prog : MS n t q → Instr (Fin k) (MS n t q)
  | .inl a => code (body n t q) .inl (.inr false) a
  | .inr false => .dec o (.inl (entry _)) (.inr true)
  | .inr true => .halt

variable {n t o q}
theorem body_WF (hq : q.WF) : (body n t q).WF := ⟨tchs_WF _ _, hq, trivial⟩

theorem tot_of {r : Fin k → Option ℕ} (h : ∀ j, r j ≠ none) : ∃ r', r = tot r' :=
  ⟨fun j => (r j).get (Option.isSome_iff_ne_none.2 (h j)), by funext j; simp [tot]⟩

/-- a normal round -/
theorem tour (hq : q.WF) (r : Fin k → ℕ) (hto : o ≠ t) :
    let r1 := update (q.eval r) t (q.eval r t + 1)
    (r1 o = 0 → ReflTransGen (RS (prog n t o q)) (.inl (entry _), tot r) (.inr true, tot r1)) ∧
    (∀ v, r1 o = v + 1 → TransGen (RS (prog n t o q)) (.inl (entry _), tot r) (.inl (entry _), tot (update r1 o v))) := by
  intro r1
  have a := run_ok (δ := prog n t o q) (body n t q) (body_WF hq) .inl (.inr false) (fun _ => rfl) r
  have e : (body n t q).eval r = r1 := by simp only [body, Prog.eval, tchs_eval, r1]
  rw [e] at a
  refine ⟨fun h => a.to_reflTransGen.tail (.decZ (i := o) rfl (by simp [tot, h])), fun v h => ?_⟩
  have b := RS.decS (δ := prog n t o q) (s := .inr false) (r := tot r1) (i := o) (v := v) rfl (by simp [tot, h])
  rw [tot_update] at b
  exact a.tail b

/-- From anything: stuck, halted, or at the start of a round with all registers present. -/
theorem settle (hq : q.WF) (c : RC (Fin k) (MS n t q)) :
    ∃ d, ReflTransGen (RS (prog n t o q)) c d ∧
      (Stuck (prog n t o q) d ∨ d.1 = .inr true ∨ ∃ r', d = (.inl (entry _), tot r')) := by
  -- from the test
  have test : ∀ r : Fin k → Option ℕ, ∃ d, ReflTransGen (RS (prog n t o q)) (.inr false, r) d ∧
      (Stuck (prog n t o q) d ∨ d.1 = .inr true ∨ (d.1 = .inl (entry _) ∧ Dom r d.2)) := by
    intro r
    cases hr : r o with
    | none => exact ⟨_, .refl, .inl ⟨o, hr, .inr ⟨_, _, rfl⟩⟩⟩
    | some v =>
      cases v with
      | zero => exact ⟨_, .single (.decZ (i := o) rfl hr), .inr (.inl rfl)⟩
      | succ v => exact ⟨_, .single (.decS (i := o) rfl hr), .inr (.inr ⟨rfl, Dom.upd _ _ _⟩)⟩
  -- from the start of a round
  have start : ∀ r : Fin k → Option ℕ, ∃ d, ReflTransGen (RS (prog n t o q)) (.inl (entry _), r) d ∧
      (Stuck (prog n t o q) d ∨ d.1 = .inr true ∨ ∃ r', d = (.inl (entry _), tot r')) := by
    intro r
    obtain ⟨⟨s, r1⟩, h1, h2⟩ := tchs_run (δ := prog n t o q) (List.finRange k) n (fun x => .inl (.inl x))
      (.inl (.inr (entry _))) (fun _ => rfl) r
    rcases h2 with h2 | ⟨x, y, z⟩
    · exact ⟨_, h1, .inl h2⟩
    cases x
    obtain ⟨⟨s, r2⟩, k1, k2⟩ := term (δ := prog n t o q) (.seq q (.inc t)) ⟨hq, trivial⟩ (fun x => .inl (.inr x))
      (.inr false) (fun _ => rfl) (entry _) r1
    rcases k2 with k2 | ⟨x, _, z2⟩
    · exact ⟨_, h1.trans k1, .inl k2⟩
    cases x
    obtain ⟨⟨s, r3⟩, l1, l2⟩ := test r2
    rcases l2 with l2 | l2 | ⟨x, z3⟩
    · exact ⟨_, (h1.trans k1).trans l1, .inl l2⟩
    · exact ⟨_, (h1.trans k1).trans l1, .inr (.inl l2)⟩
    cases x
    obtain ⟨r', e⟩ := tot_of (r := r3) fun j => z3 j (z2 j (y j (List.mem_finRange j)))
    exact ⟨_, (h1.trans k1).trans l1, .inr (.inr ⟨r', by rw [e]⟩)⟩
  have test' : ∀ r : Fin k → Option ℕ, ∃ d, ReflTransGen (RS (prog n t o q)) (.inr false, r) d ∧
      (Stuck (prog n t o q) d ∨ d.1 = .inr true ∨ ∃ r', d = (.inl (entry _), tot r')) := by
    intro r
    obtain ⟨⟨s, r1⟩, h1, h2⟩ := test r
    rcases h2 with h2 | h2 | ⟨x, _⟩
    · exact ⟨_, h1, .inl h2⟩
    · exact ⟨_, h1, .inr (.inl h2)⟩
    cases x
    obtain ⟨d, k1, k2⟩ := start r1
    exact ⟨d, h1.trans k1, k2⟩
  obtain ⟨s, r⟩ := c
  match s with
  | .inr true => exact ⟨_, .refl, .inr (.inl rfl)⟩
  | .inr false => exact test' r
  | .inl a =>
    obtain ⟨⟨s, r1⟩, h1, h2⟩ := term (δ := prog n t o q) (body n t q) (body_WF hq) .inl (.inr false) (fun _ => rfl) a r
    rcases h2 with h2 | ⟨x, _, _⟩
    · exact ⟨_, h1, .inl h2⟩
    cases x
    obtain ⟨d, k1, k2⟩ := test' r1
    exact ⟨d, h1.trans k1, k2⟩
end main
end Mach
