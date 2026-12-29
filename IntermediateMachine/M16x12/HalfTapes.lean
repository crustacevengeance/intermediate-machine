import IntermediateMachine.M16x12.Table
import Mathlib.Logic.Relation
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Cases
/-! The 16 x 12 table on normalised half tapes, with the head between two cells. -/

namespace M16x12Half
open IntermediateMachine Relation
open M16x12 (M)

def push (s : Fin 12) (L : List (Fin 12)) : List (Fin 12) :=
  match s, L with
  | 0, [] => []
  | s, L => s :: L

def hd : List (Fin 12) → Fin 12 | [] => 0 | s :: _ => s

inductive D | Rt (q : Fin 16) (L R : List (Fin 12)) | Lt (q : Fin 16) (L R : List (Fin 12))
open D

def ds : D → Option D
  | Rt q L R => match M q (hd R) with
    | none => none
    | some (y, true, q') => some (Rt q' (push y L) R.tail)
    | some (y, false, q') => some (Lt q' L (push y R.tail))
  | Lt q L R => match M q (hd L) with
    | none => none
    | some (y, true, q') => some (Rt q' (push y L.tail) R)
    | some (y, false, q') => some (Lt q' L.tail (push y R))

abbrev Rd := ReflTransGen fun a b => ds a = some b
infix:50 " ⟶* " => Rd
abbrev H (d : D) : Prop := ∃ n, HaltsIn ds n d

theorem one {a b c : D} (h : ds a = some b) (h' : b ⟶* c) : a ⟶* c := .head h h'

theorem H_step {a b : D} (h : ds a = some b) : H a ↔ H b := by
  constructor
  · rintro ⟨n, hn⟩
    cases hn with
    | stop e => rw [h] at e; cases e
    | next e h' => rw [h] at e; cases e; exact ⟨_, h'⟩
  · rintro ⟨n, hn⟩; exact ⟨n + 1, .next h hn⟩
theorem H_red {a b : D} (h : a ⟶* b) : H a ↔ H b := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (H_step h)
theorem H_stop {a : D} (h : ds a = none) : H a := ⟨0, .stop h⟩

theorem never (S : D → Prop) (h : ∀ a, S a → ¬ H a ∨ ∃ b c, ds a = some b ∧ b ⟶* c ∧ S c) : ∀ a, S a → ¬ H a := by
  have key : ∀ n a, S a → ∀ k ≤ n, ¬ HaltsIn ds k a := by
    intro n
    induction n with
    | zero =>
      intro a ha k hk hh
      obtain rfl : k = 0 := by omega
      rcases h a ha with h1 | ⟨b, c, h1, _⟩
      · exact h1 ⟨_, hh⟩
      · cases hh with | stop e => rw [h1] at e; cases e
    | succ n ih =>
      intro a ha k hk hh
      rcases h a ha with h1 | ⟨b, c, h1, h2, h3⟩
      · exact h1 ⟨_, hh⟩
      · cases hh with
        | stop e => rw [h1] at e; cases e
        | @next k _ _ e hh =>
          rw [h1] at e; cases e
          have : ∀ b, b ⟶* c → ∀ k ≤ n, ¬ HaltsIn ds k b := by
            intro b hb
            induction hb using ReflTransGen.head_induction_on with
            | refl => exact ih c h3
            | head e _ ih' =>
              intro k hk hh
              cases hh with
              | stop e' => rw [e] at e'; cases e'
              | @next k _ _ e' hh => rw [e] at e'; cases e'; exact ih' k (by omega) hh
          exact this b h2 k (by omega) hh
  rintro a ha ⟨n, hn⟩
  exact key n a ha n le_rfl hn

def strip : List (Fin 12) → List (Fin 12)
  | [] => []
  | y :: L => push y (strip L)

@[simp] theorem hd_cons (s : Fin 12) (L) : hd (s :: L) = s := rfl
@[simp] theorem hd_nil : hd [] = 0 := rfl
theorem hd_eq (L : List (Fin 12)) : L.headD 0 = hd L := by cases L <;> rfl
theorem push_ne {s : Fin 12} (h : s ≠ 0) (L) : push s L = s :: L := by
  unfold push; split
  · exact absurd rfl h
  · rfl
@[simp] theorem push_head (s L) : (hd (push s L)) = s := by unfold push; split <;> rfl
@[simp] theorem push_tail (s L) : (push s L).tail = L := by unfold push; split <;> rfl
@[simp] theorem strip_head (L) : (hd (strip L)) = hd L := by
  cases L with
  | nil => rfl
  | cons a L => exact push_head _ _
@[simp] theorem strip_tail (L) : (strip L).tail = strip L.tail := by cases L <;> simp [strip]
@[simp] theorem strip_eta (L : List (Fin 12)) : push (hd L) (strip L.tail) = strip L := by cases L <;> rfl

def nf : D → D
  | Rt q L R => Rt q L R
  | Lt q L R => Rt q L.tail (push (hd L) R)
def view (c : Cfg 16 11) : D := Rt c.1 (strip c.2.1) (strip (c.2.2.1 :: c.2.2.2))

theorem ds_nf (d : D) : ds (nf d) = ds d := by
  cases d with
  | Rt => rfl
  | Lt q L R => simp [nf, ds]

theorem view_step (c : Cfg 16 11) : (step M c).map view = (ds (view c)).map nf := by
  obtain ⟨q, L, s, R⟩ := c
  simp only [step, view, ds, strip, push_head, push_tail]
  rcases M q s with _ | ⟨y, _ | _, q'⟩
  · rfl
  · cases L <;> simp [nf, view, strip] <;> rfl
  · cases R <;> simp [view, nf, strip] <;> rfl

theorem view_halts (c : Cfg 16 11) : Halts M c ↔ H (view c) := by
  constructor
  · rintro ⟨n, h⟩
    induction h with
    | @stop c e =>
      apply H_stop
      have := view_step c
      rw [e] at this
      cases h : ds (view c) with
      | none => rfl
      | some => rw [h] at this; cases this
    | @next n c d e _ ih =>
      have := view_step c
      rw [e] at this
      cases h : ds (view c) with
      | none => rw [h] at this; cases this
      | some d' =>
        rw [h] at this
        rw [H_step h]
        have e2 : view d = nf d' := Option.some.inj this
        rw [e2] at ih
        obtain ⟨k, hk⟩ := ih
        cases hk with
        | stop e => exact H_stop (by rwa [ds_nf] at e)
        | next e h => rw [ds_nf] at e; exact ⟨_, .next e h⟩
  · rintro ⟨n, h⟩
    have : ∀ n d, HaltsIn ds n d → ∀ c, view c = nf d → Halts M c := by
      intro n d h
      induction h with
      | @stop d e =>
        intro c hc
        have := view_step c
        rw [hc, ds_nf, e] at this
        refine ⟨0, .stop ?_⟩
        cases h : step M c with
        | none => rfl
        | some => rw [h] at this; cases this
      | @next n d d' e _ ih =>
        intro c hc
        have := view_step c
        rw [hc, ds_nf, e] at this
        cases h : step M c with
        | none => rw [h] at this; cases this
        | some c' =>
          rw [h] at this
          obtain ⟨k, hk⟩ := ih c' (Option.some.inj this)
          exact ⟨k + 1, .next h hk⟩
    exact this n _ h c rfl

def idR (q : Fin 16) (s : Fin 12) : Prop := M q s = some (s, true, q) ∧ s ≠ 0
def idL (q : Fin 16) (s : Fin 12) : Prop := M q s = some (s, false, q) ∧ s ≠ 0
instance (q s) : Decidable (idR q s) := inferInstanceAs (Decidable (_ ∧ _))
instance (q s) : Decidable (idL q s) := inferInstanceAs (Decidable (_ ∧ _))

theorem swR (q : Fin 16) (f : Fin 12 → Fin 12) (w : List (Fin 12)) (h : ∀ s ∈ w, M q s = some (f s, true, q) ∧ f s ≠ 0) (L R) :
    Rt q L (w ++ R) ⟶* Rt q ((w.map f).reverse ++ L) R := by
  induction w generalizing L with
  | nil => exact .refl
  | cons s w ih =>
    obtain ⟨h1, h2⟩ := h s (by simp)
    refine one (b := Rt q (f s :: L) (w ++ R)) ?_ ?_
    · simp [ds, hd, h1, push_ne h2]
    · simpa using ih (fun s hs => h s (by simp [hs])) (f s :: L)
theorem swL (q : Fin 16) (f : Fin 12 → Fin 12) (w : List (Fin 12)) (h : ∀ s ∈ w, M q s = some (f s, false, q) ∧ f s ≠ 0) (L R) :
    Lt q (w ++ L) R ⟶* Lt q L ((w.map f).reverse ++ R) := by
  induction w generalizing R with
  | nil => exact .refl
  | cons s w ih =>
    obtain ⟨h1, h2⟩ := h s (by simp)
    refine one (b := Lt q (w ++ L) (f s :: R)) ?_ ?_
    · simp [ds, hd, h1, push_ne h2]
    · simpa using ih (fun s hs => h s (by simp [hs])) (f s :: R)
theorem iR (q : Fin 16) (w : List (Fin 12)) (h : ∀ s ∈ w, idR q s) (L R) : Rt q L (w ++ R) ⟶* Rt q (w.reverse ++ L) R := by
  simpa using swR q id w h L R
theorem iL (q : Fin 16) (w : List (Fin 12)) (h : ∀ s ∈ w, idL q s) (L R) : Lt q (w ++ L) R ⟶* Lt q L (w.reverse ++ R) := by
  simpa using swL q id w h L R

syntax "un" : tactic
macro_rules | `(tactic| un) => `(tactic| refine M16x12Half.one rfl ?_)
end M16x12Half
