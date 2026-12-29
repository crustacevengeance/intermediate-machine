import IntermediateMachine.Machine.TapeTable
import IntermediateMachine.Statement
/-! Halting from the start of a round. -/
namespace Mach
open Function Relation IntermediateMachine
set_option linter.all false

section gen
variable {α : Type} {σ : α → Option α}
abbrev Red (σ : α → Option α) : α → α → Prop := ReflTransGen fun x y => σ x = some y
def Hal (σ : α → Option α) (c : α) : Prop := ∃ n, HaltsIn σ n c

theorem _root_.IntermediateMachine.HaltsIn.red {c d : α} {n} (h : HaltsIn σ n c) (r : Red σ c d) : ∃ m ≤ n, HaltsIn σ m d := by
  induction r with
  | refl => exact ⟨n, le_rfl, h⟩
  | tail _ s ih =>
    obtain ⟨m, hm, h⟩ := ih
    cases h with
    | stop h => rw [h] at s; cases s
    | next h' h => rw [h'] at s; cases s; exact ⟨_, by omega, h⟩

theorem Hal.iff_red {c d : α} (r : Red σ c d) : Hal σ c ↔ Hal σ d := by
  constructor
  · rintro ⟨n, h⟩; obtain ⟨m, _, h⟩ := h.red r; exact ⟨m, h⟩
  · intro h
    induction r with
    | refl => exact h
    | tail _ s ih => obtain ⟨n, h⟩ := h; exact ih ⟨n + 1, .next s h⟩

/-- a set that is never left, with progress at each step: no halt -/
theorem not_hal {P : α → Prop} (hP : ∀ c, P c → ∃ d, TransGen (fun x y => σ x = some y) c d ∧ P d) {c} (hc : P c) :
    ¬ Hal σ c := by
  rintro ⟨n, h⟩
  induction n using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    obtain ⟨d, r, hd⟩ := hP c hc
    obtain ⟨e, s, r⟩ := TransGen.head'_iff.1 r
    cases h with
    | stop h => rw [h] at s; cases s
    | next h' h =>
      rw [h'] at s; cases s
      obtain ⟨m, hm, h⟩ := h.red r
      exact ih m (by omega) hd h
end gen

theorem not_hal_dead {S : Type} {k : ℕ} (δ : S → Instr (Fin k) S) {f} (h : Dead f) : ¬ Hal (fstep (table δ)) f :=
  not_hal (P := Dead) (fun c hc => by obtain ⟨g, a, b⟩ := dead_step δ c hc; exact ⟨g, .single a, b⟩) h

section main
variable {k : ℕ} {n t o : Fin k} {q : Prog (Fin k)} {f0 : ℕ → ℕ → ℕ}

/-- `q` computes `f0 n t` in `o` without changing `n` and `t` -/
structure Good (n t o : Fin k) (q : Prog (Fin k)) (f0 : ℕ → ℕ → ℕ) : Prop where
  wf : q.WF
  nt : n ≠ t
  no : n ≠ o
  ot : o ≠ t
  out : ∀ r, q.eval r o = f0 (r n) (r t)
  kn : ∀ r, q.eval r n = r n
  kt : ∀ r, q.eval r t = r t
  mono : ∀ x s, f0 x s = 0 → f0 x (s + 1) = 0

abbrev start (n t : Fin k) (q : Prog (Fin k)) : MS n t q := .inl (entry _)
abbrev nxt (n t o : Fin k) (q : Prog (Fin k)) := fstep (table (prog n t o q))

theorem hal_iff (G : Good n t o q f0) (r : Fin k → ℕ) {f} (h : F (start n t q, tot r) f) :
    Hal (nxt n t o q) f ↔ ∃ s, f0 (r n) s = 0 := by
  have ro : ∀ r : Fin k → ℕ, update (q.eval r) t (q.eval r t + 1) o = f0 (r n) (r t) := fun r => by
    rw [update_of_ne G.ot, G.out]
  constructor
  · intro H
    by_contra hs
    refine not_hal (P := fun f => ∃ r : Fin k → ℕ, F (start n t q, tot r) f ∧ ¬ ∃ s, f0 (r n) s = 0) ?_ ⟨r, h, hs⟩ H
    rintro f ⟨r, h, hs⟩
    obtain ⟨v, hv⟩ : ∃ v, f0 (r n) (r t) = v + 1 := Nat.exists_eq_succ_of_ne_zero fun e => hs ⟨_, e⟩
    obtain ⟨g, a, b⟩ := simt _ ((tour (n := n) G.wf r G.ot).2 v ((ro r).trans hv)) h
    refine ⟨g, a, _, b, ?_⟩
    rw [update_of_ne G.no, update_of_ne G.nt, G.kn]; exact hs
  · rintro ⟨s, hs⟩
    have m1 : ∀ m, f0 (r n) (s + m) = 0 := fun m => by
      induction m with
      | zero => exact hs
      | succ m ih => exact G.mono _ _ ih
    have key : ∀ m (r : Fin k → ℕ) f, F (start n t q, tot r) f → f0 (r n) (r t + m) = 0 → Hal (nxt n t o q) f := by
      intro m
      induction m with
      | zero =>
        intro r f h h0
        obtain ⟨g, a, b⟩ := sims _ ((tour (n := n) G.wf r G.ot).1 ((ro r).trans h0)) h
        refine (Hal.iff_red a).2 ⟨0, .stop ?_⟩
        have b1 := b.q
        have b2 := b.o
        obtain ⟨q', p, T⟩ := g
        dsimp only at b1 b2
        subst b1
        simp only [nxt, fstep, table, b2]
        rfl
      | succ m ih =>
        intro r f h h0
        by_cases e : f0 (r n) (r t) = 0
        · obtain ⟨g, a, b⟩ := sims _ ((tour (n := n) G.wf r G.ot).1 ((ro r).trans e)) h
          refine (Hal.iff_red a).2 ⟨0, .stop ?_⟩
          have b1 := b.q
          have b2 := b.o
          obtain ⟨q', p, T⟩ := g
          dsimp only at b1 b2
          subst b1
          simp only [nxt, fstep, table, b2]
          rfl
        · obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero e
          obtain ⟨g, a, b⟩ := simt _ ((tour (n := n) G.wf r G.ot).2 v ((ro r).trans hv)) h
          refine (Hal.iff_red a.to_reflTransGen).2 (ih _ g b ?_)
          rw [update_of_ne G.no, update_of_ne G.nt, G.kn, update_of_ne G.ot.symm, update_self, G.kt]
          rw [show r t + 1 + m = r t + (m + 1) by omega]; exact h0
    exact key s r f h (by rw [add_comm]; exact m1 _)

/-- ANY configuration ends up halted, dead, or at the start of a round. -/
theorem settle' (G : Good n t o q f0) (f : FC (Q (MS n t q) k) (Sym k)) :
    ∃ g, Red (nxt n t o q) f g ∧ (nxt n t o q g = none ∨ Dead g ∨ ∃ r, F (start n t q, tot r) g) := by
  obtain ⟨g, a, b⟩ := clean (prog n t o q) f
  rcases b with b | ⟨c, b⟩
  · exact ⟨g, a, .inr (.inl b)⟩
  obtain ⟨d, h1, h2⟩ := settle (n := n) (t := t) (o := o) G.wf c
  obtain ⟨g', a', b'⟩ := sims _ h1 b
  rcases h2 with h2 | h2 | ⟨r, rfl⟩
  · obtain ⟨g2, x, y⟩ := stuck_dead _ h2 b'
    exact ⟨g2, (a.trans a').tail x, .inr (.inl y)⟩
  · refine ⟨g', a.trans a', .inl ?_⟩
    have b1 := b'.q
    have b2 := b'.o
    obtain ⟨q', p, T⟩ := g'
    dsimp only at b1 b2
    subst b1
    simp only [nxt, fstep, table, b2, h2]
    rfl
  · exact ⟨g', a.trans a', .inr (.inr ⟨r, b'⟩)⟩
end main

/-! ### Existence of the program for a c.e. set -/
section map
variable {k : ℕ}
def Prog.map {I J : Type} (φ : I → J) : Prog I → Prog J
  | .inc i => .inc (φ i) | .clr i => .clr (φ i) | .tch i => .tch (φ i)
  | .seq p q => .seq (p.map φ) (q.map φ) | .loop i p => .loop (φ i) (p.map φ)

theorem Prog.map_W {I J : Type} (φ : I → J) (p : Prog I) (j : J) : (p.map φ).W j ↔ ∃ i, p.W i ∧ φ i = j := by
  induction p with
  | inc i => simp [map, W, eq_comm]
  | clr i => simp [map, W, eq_comm]
  | tch i => simp [map, W, eq_comm]
  | seq p q hp hq => simp only [map, W, hp, hq, or_and_right, exists_or]
  | loop i p hp =>
    simp only [map, W, hp, or_and_right, exists_or, exists_eq_left]
    rw [eq_comm]

theorem Prog.bounded (p : Prog ℕ) : ∃ k, ∀ j, p.W j → j < k := by
  induction p with
  | inc i => exact ⟨i + 1, fun j h => by have : j = i := h; omega⟩
  | clr i => exact ⟨i + 1, fun j h => by have : j = i := h; omega⟩
  | tch i => exact ⟨i + 1, fun j h => by have : j = i := h; omega⟩
  | seq p q hp hq =>
    obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, fun j h => by rcases h with h | h <;> [(have := ha j h; omega); (have := hb j h; omega)]⟩
  | loop i p hp =>
    obtain ⟨a, ha⟩ := hp
    exact ⟨a + i + 1, fun j h => by rcases h with h | h <;> [omega; (have := ha j h; omega)]⟩

variable {φ : ℕ → Fin k} (hφ : ∀ j < k, (φ j).1 = j)
include hφ
theorem phi_ne {i j : ℕ} (hi : i < k) (hj : j < k) (h : i ≠ j) : φ i ≠ φ j := fun e =>
  h (by rw [← hφ i hi, ← hφ j hj, e])

theorem Prog.map_WF (p : Prog ℕ) (hb : ∀ j, p.W j → j < k) (h : p.WF) : (p.map φ).WF := by
  induction p with
  | inc i => trivial
  | clr i => trivial
  | tch i => trivial
  | seq p q hp hq => exact ⟨hp (fun j x => hb j (.inl x)) h.1, hq (fun j x => hb j (.inr x)) h.2⟩
  | loop i p hp =>
    refine ⟨fun x => ?_, hp (fun j x => hb j (.inr x)) h.2⟩
    obtain ⟨j, hj, e⟩ := (Prog.map_W φ p _).1 x
    have : j = i := by rw [← hφ j (hb j (.inr hj)), ← hφ i (hb i (.inl rfl)), e]
    exact h.1 (this ▸ hj)

theorem Prog.map_eval (p : Prog ℕ) (hb : ∀ j, p.W j → j < k) :
    ∀ (R : ℕ → ℕ) (r : Fin k → ℕ), (∀ j < k, R j = r (φ j)) → ∀ j < k, p.eval R j = (p.map φ).eval r (φ j) := by
  have up : ∀ (R : ℕ → ℕ) (r : Fin k → ℕ), (∀ j < k, R j = r (φ j)) → ∀ i < k, ∀ v, ∀ j < k,
      update R i v j = update r (φ i) v (φ j) := by
    intro R r h i hi v j hj
    by_cases e : j = i
    · subst e; simp
    · rw [update_of_ne e, update_of_ne (phi_ne hφ hj hi e), h j hj]
  induction p with
  | inc i =>
    intro R r h j hj
    have hi := hb i rfl
    simp only [eval, map, h i hi]; exact up R r h i hi _ j hj
  | clr i => intro R r h j hj; exact up R r h i (hb i rfl) _ j hj
  | tch i => intro R r h j hj; exact h j hj
  | seq p q hp hq =>
    intro R r h
    exact hq (fun j x => hb j (.inr x)) _ _ (hp (fun j x => hb j (.inl x)) R r h)
  | loop i p hp =>
    have hi := hb i (.inl rfl)
    have : ∀ v (R : ℕ → ℕ) (r : Fin k → ℕ), (∀ j < k, R j = r (φ j)) → ∀ j < k,
        loopE i p.eval v R j = loopE (φ i) (p.map φ).eval v r (φ j) := by
      intro v
      induction v with
      | zero => intro R r h; exact h
      | succ v ih => intro R r h; exact ih _ _ (hp (fun j x => hb j (.inr x)) _ _ (up R r h i hi v))
    intro R r h
    simp only [eval, map, ← h i hi]
    exact this _ R r h
end map

theorem exists_good {f0 : ℕ → ℕ → ℕ} (hf : Primrec₂ f0) (mono : ∀ x s, f0 x s = 0 → f0 x (s + 1) = 0) :
    ∃ (k : ℕ) (n t o : Fin k) (q : Prog (Fin k)), Good n t o q f0 := by
  obtain ⟨p, hp⟩ := compile (Nat.Primrec'.prim_iff₂.2 hf) (fun i => i.1) 2 3 (fun i => by omega) (by omega) (fun i => by omega)
  obtain ⟨k0, hk0⟩ := p.bounded
  let k := k0 + 3
  have hb : ∀ j, p.W j → j < k := fun j h => by have := hk0 j h; omega
  let φ : ℕ → Fin k := fun j => if h : j < k then ⟨j, h⟩ else ⟨0, by omega⟩
  have hφ : ∀ j < k, (φ j).1 = j := fun j h => by simp only [φ]; rw [dite_eq_left h]
  have ev : ∀ (r : Fin k → ℕ), ∀ j < k, (p.map φ).eval r (φ j) = p.eval (fun j => r (φ j)) j := fun r j hj =>
    (Prog.map_eval hφ p hb _ r (fun _ _ => rfl) j hj).symm
  refine ⟨k, φ 0, φ 1, φ 2, p.map φ, Prog.map_WF hφ p hb hp.wf, phi_ne hφ (by omega) (by omega) (by omega),
    phi_ne hφ (by omega) (by omega) (by omega), phi_ne hφ (by omega) (by omega) (by omega), fun r => ?_, fun r => ?_, fun r => ?_, mono⟩
  · rw [ev r 2 (by omega), hp.out]; rfl
  · rw [ev r 0 (by omega), hp.keep _ _ (by omega) (by omega)]
  · rw [ev r 1 (by omega), hp.keep _ _ (by omega) (by omega)]
end Mach
