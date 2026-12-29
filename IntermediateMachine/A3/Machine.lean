import IntermediateMachine.A3.Degree
/-! # The S/K machine and the set `A₃`
With `Rows.lean`, this file contains every definition used by the theorem of `Main.lean`. The end of the file only relates
the halting predicate to an iterated function. -/
namespace A3
open Rows PoC

/-- Terms: `S`, `K`, application, and native numerals `s_j`. -/
inductive Tm
  | S | K
  | app (t u : Tm)
  | num (j : ℕ)
  deriving Repr, DecidableEq

/-- State: the head term and the stack of its arguments (first argument first). -/
abbrev State := Tm × List Tm

/-- One micro-step, with the number of ticks it costs (1 for `S`, 0 otherwise).
`none`: the head lacks arguments, the run has halted. -/
def micro : State → Option (ℕ × State)
  | (.app t u, p) => some (0, t, u :: p)
  | (.K, x :: _ :: p) => some (0, x, p)
  | (.S, x :: y :: z :: p) => some (1, x, z :: .app y z :: p)
  | (.num 0, x :: p) => some (0, x, p)
  | (.num (j + 1), x :: p) => some (0, x, .num j :: p)
  | _ => none

/-- `HaltsWithin s t`: the run from `s` halts within `t` ticks. -/
inductive HaltsWithin : State → ℕ → Prop
  | halt {s t} : micro s = none → HaltsWithin s t
  | more {s d s' t} : micro s = some (d, s') → HaltsWithin s' t → HaltsWithin s (d + t)

/-- Reads a term in the last `n` binary digits of `x`, followed by infinitely many zeros:
`1 t u` = application, `00` = S, `01` = K. Returns the term and the number of digits left (the first argument is fuel). -/
def readF (x : ℕ) : ℕ → ℕ → Tm × ℕ
  | f + 1, n + 1 =>
    if x.testBit n then
      let a := readF x f n
      let b := readF x f a.2
      (.app a.1 b.1, b.2)
    else (if 0 < n ∧ x.testBit (n - 1) then .K else .S, n - 1)
  | _, _ => (.S, 0)

/-- The text of the program number `x ≥ 1` is the binary expansion of `x` without its leading 1. -/
def read (x : ℕ) : Tm := (readF x (lg x) (lg x)).1

open Classical in
/-- The S/K machine, as an abstract machine of `Rows.lean`. -/
noncomputable def mach : Mach where
  hx x t := decide (HaltsWithin (read x, []) t)
  hf n j t := decide (HaltsWithin (read n, [.num j]) t)

/-- The set `A₃`: `Nat.pair n m ∈ A₃` iff row `n` acts at a moment when its price is `≤ m`. -/
noncomputable def A₃ : Set ℕ := ASet mach

theorem HaltsWithin.mono {s t} (h : HaltsWithin s t) : ∀ {t'}, t ≤ t' → HaltsWithin s t' := by
  induction h with
  | halt h => exact fun _ => .halt h
  | @more s d s' t h _ ih =>
    intro t' ht
    obtain ⟨u, rfl⟩ : ∃ u, t' = d + u := ⟨t' - d, by omega⟩
    exact .more h (ih (by omega))

theorem monox (x t t' : ℕ) (h : t ≤ t') : mach.hx x t = true → mach.hx x t' = true := by
  simp only [mach, decide_eq_true_eq]; exact fun a => a.mono h
theorem monof (n j t t' : ℕ) (h : t ≤ t') : mach.hf n j t = true → mach.hf n j t' = true := by
  simp only [mach, decide_eq_true_eq]; exact fun a => a.mono h

/-! ### A computable version, by iteration -/
/-- one micro-step, with a counter of ticks; a halted state does not move any more -/
def iterStep (q : State × ℕ) : State × ℕ :=
  match micro q.1 with
  | none => q
  | some (d, s) => (s, q.2 + d)

def Tm.size : Tm → ℕ
  | .S | .K => 1
  | .app t u => t.size + u.size + 1
  | .num j => j + 1
def sizes (p : List Tm) : ℕ := (p.map Tm.size).sum
def size (s : State) : ℕ := s.1.size + sizes s.2

theorem Tm.size_pos (t : Tm) : 1 ≤ t.size := by cases t <;> simp [Tm.size]

/-- A micro-step without tick decreases the size; a tick at most doubles it (minus 1). -/
theorem size_pas {s d s'} (h : micro s = some (d, s')) :
    (d = 0 ∧ size s' + 1 ≤ size s) ∨ (d = 1 ∧ size s' + 1 ≤ 2 * size s) := by
  obtain ⟨t, p⟩ := s
  unfold micro at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> rename_i heq <;> cases heq <;>
    simp only [size, sizes, List.map_cons, List.sum_cons, Tm.size, true_and, false_and, or_false, false_or,
      one_ne_zero, zero_ne_one] <;> omega

theorem iterStep_fix {q : State × ℕ} (h : micro q.1 = none) (F : ℕ) : iterStep^[F] q = q :=
  Function.iterate_fixed (by simp [iterStep, h]) F

/-- `size * 2^t` micro-steps are enough to know whether the run halts within `t` ticks. -/
theorem haltsWithin_iff (F : ℕ) : ∀ (s : State) (t k : ℕ), size s * 2 ^ t ≤ F →
    (HaltsWithin s t ↔ micro (iterStep^[F] (s, k)).1 = none ∧ (iterStep^[F] (s, k)).2 ≤ k + t) := by
  induction F with
  | zero =>
    intro s t k h
    have := s.1.size_pos
    have : 0 < size s * 2 ^ t := Nat.mul_pos (by unfold size; omega) (by positivity)
    omega
  | succ F ih =>
    intro s t k h
    rcases hp : micro s with _ | ⟨d, s'⟩
    · rw [iterStep_fix hp]; exact ⟨fun _ => ⟨hp, Nat.le_add_right _ _⟩, fun _ => .halt hp⟩
    · have e : iterStep (s, k) = (s', k + d) := by simp [iterStep, hp]
      rw [Function.iterate_succ_apply, e]
      have key : ∀ t', t = d + t' → (HaltsWithin s' t' ↔
          micro (iterStep^[F] (s', k + d)).1 = none ∧ (iterStep^[F] (s', k + d)).2 ≤ k + t) := by
        intro t' ht
        have := ih s' t' (k + d) (by
          subst ht
          have p1 : 1 ≤ 2 ^ t' := Nat.one_le_two_pow
          rcases size_pas hp with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
          · rw [zero_add] at h; nlinarith
          · rw [pow_add, pow_one] at h; nlinarith)
        rw [this, ht, add_assoc]
      constructor
      · intro ha
        cases ha with
        | halt h' => rw [hp] at h'; cases h'
        | @more _ d' s'' t' h' ha' =>
          rw [hp] at h'; cases h'
          exact (key t' rfl).1 ha'
      · rintro ⟨h1, h2⟩
        have mono : ∀ (F : ℕ) (q : State × ℕ), q.2 ≤ (iterStep^[F] q).2 := by
          intro F
          induction F with
          | zero => intro q; exact le_rfl
          | succ F ih =>
            intro q
            rw [Function.iterate_succ_apply]
            refine le_trans ?_ (ih _)
            unfold iterStep; split <;> simp
        have := mono F (s', k + d)
        simp only at this
        obtain ⟨t', rfl⟩ : ∃ t', t = d + t' := ⟨t - d, by omega⟩
        exact .more hp ((key t' rfl).2 ⟨h1, h2⟩)
end A3
