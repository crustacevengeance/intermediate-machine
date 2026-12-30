import IntermediateMachine.A4.Degree
/-! # The machine of the 650-bit term, and the set `A₄`
With `Rows.lean`, this file contains every definition used by the theorem about the set. Programs are trees over one combinator `X`,
evaluated by a call-by-value stack machine. -/
namespace A4
open Rows PoC

/-- Programs: binary trees. -/
inductive Tree
  | X
  | app (t u : Tree)
  deriving DecidableEq, Repr

/-- Values. `X`, `S`, `K`, their partial applications, delayed applications, and `num n = \x. x n`. -/
inductive Tm
  | X | S | K
  | K1 (a : Tm)
  | S1 (a : Tm)
  | S2 (a b : Tm)
  | app (p q : Tm)
  | num (n : Tm)
  deriving DecidableEq, Repr
/-- Frames of the stack: `arg a` = apply the result to `a`; `s1 y z` = then evaluate `y z`; `s2 v` = apply `v` to the result. -/
inductive Fr
  | arg (a : Tm)
  | s1 (y z : Tm)
  | s2 (v : Tm)
/-- `ap f x s`: evaluate `f x`. `rt v s`: return the value `v`. -/
inductive Cfg
  | ap (f x : Tm) (s : List Fr)
  | rt (v : Tm) (s : List Fr)

def Tree.tm : Tree → Tm
  | .X => .X
  | .app t u => .app t.tm u.tm
/-- The numerals: `N 0 = X`, `N (j+1) = \x. x (N j)`. -/
def N : ℕ → Tm
  | 0 => .X
  | j + 1 => .num (N j)

/-- One micro-step, with the number of ticks it costs: 1 when `S x y z` has computed `x z` and `y z`, 0 otherwise.
`none`: a value is returned to the empty stack, the run has halted. -/
def micro : Cfg → Option (ℕ × Cfg)
  | .ap .X f s => some (0, .ap f .K (.arg .S :: s))
  | .ap .K x s => some (0, .rt (.K1 x) s)
  | .ap (.K1 a) _ s => some (0, .rt a s)
  | .ap .S x s => some (0, .rt (.S1 x) s)
  | .ap (.S1 x) y s => some (0, .rt (.S2 x y) s)
  | .ap (.S2 x y) z s => some (0, .ap x z (.s1 y z :: s))
  | .ap (.app p q) a s => some (0, .ap p q (.arg a :: s))
  | .ap (.num n) x s => some (0, .ap x n s)
  | .rt _ [] => none
  | .rt v (.arg a :: s) => some (0, .ap v a s)
  | .rt v (.s1 y z :: s) => some (0, .ap y z (.s2 v :: s))
  | .rt w (.s2 v :: s) => some (1, .ap v w s)

/-- `HaltsWithin c t`: the run from `c` halts within `t` ticks. -/
inductive HaltsWithin : Cfg → ℕ → Prop
  | halt {c t} : micro c = none → HaltsWithin c t
  | more {c d c' t} : micro c = some (d, c') → HaltsWithin c' t → HaltsWithin c (d + t)

/-- Reads a tree in the last `n` binary digits of `x`: `0` = X, `1 t u` = application. Returns the tree and `r + 1`, where `r` is the
number of digits left; `0` instead of `r + 1` if the digits end inside the tree (the first argument is fuel). -/
def readF (x : ℕ) : ℕ → ℕ → Tree × ℕ
  | f + 1, n + 1 =>
    if x.testBit n then
      let a := readF x f n
      let b := readF x f (a.2 - 1)
      (.app a.1 b.1, b.2)
    else (.X, n + 1)
  | _, _ => (.X, 0)
/-- The text of the program number `x` is the binary expansion of `x` without its leading 1; it must be the text of one tree. -/
def read (x : ℕ) : Option Tree := if (readF x (lg x) (lg x)).2 = 1 then some (readF x (lg x) (lg x)).1 else none

def Tree.depth : Tree → ℕ
  | .X => 1
  | .app t u => max t.depth u.depth + 1

open Classical in
/-- The machine, as an abstract machine of `Rows.lean`. Row `n` watches the trees whose depth is at most the length of the text of `n`. -/
noncomputable def mach : Mach where
  h x j t := decide (∃ τ, read x = some τ ∧ HaltsWithin (.ap τ.tm (N j) []) t)
  w n x := decide (∃ τ, read x = some τ ∧ τ.depth ≤ lg n)
  b n := 2 ^ 2 ^ lg n

/-- The set `A₄`: `Nat.pair n m ∈ A₄` iff row `n` acts at a tick at which its last change is `< m`. -/
noncomputable def A₄ : Set ℕ := ASet mach

/-! ### Between two ticks there are finitely many micro-steps -/
def Tm.size : Tm → ℕ
  | .X => 4
  | .S | .K => 1
  | .K1 a | .S1 a | .num a => a.size + 1
  | .S2 a b | .app a b => a.size + b.size + 1
theorem Tm.size_pos (t : Tm) : 1 ≤ t.size := by cases t <;> simp [Tm.size]

/-- Bound on the number of micro-steps before a tick, when a value of size `≤ n` is returned to the stack. -/
def pk : ℕ → List Fr → ℕ
  | _, [] => 0
  | n, .arg a :: s => 3 ^ (n + a.size) + pk (n + a.size) s + 1
  | _, .s1 y z :: _ => 3 ^ (y.size + z.size) + 1
  | _, .s2 _ :: _ => 0
def pot : Cfg → ℕ
  | .ap f x s => 3 ^ (f.size + x.size) + pk (f.size + x.size) s
  | .rt v s => pk v.size s

theorem pk_mono : ∀ (s : List Fr) {n m : ℕ}, n ≤ m → pk n s ≤ pk m s
  | [], _, _, _ => le_rfl
  | .arg a :: s, n, m, h => by
    have h1 : 3 ^ (n + a.size) ≤ 3 ^ (m + a.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := pk_mono s (show n + a.size ≤ m + a.size by omega)
    simp only [pk]; omega
  | .s1 _ _ :: _, _, _, _ => le_rfl
  | .s2 _ :: _, _, _, _ => le_rfl

theorem pow_step {a b : ℕ} (h : a + 1 ≤ b) : 3 * 3 ^ a ≤ 3 ^ b := by
  rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) h
theorem pow_pos3 (a : ℕ) : 1 ≤ 3 ^ a := Nat.one_le_pow _ _ (by norm_num)

/-- Lemma 1: a micro-step without tick decreases the potential. -/
theorem pot_lt {c c'} (h : micro c = some (0, c')) : pot c' + 1 ≤ pot c := by
  rcases c with ⟨f, x, s⟩ | ⟨v, s⟩
  · cases f with
    | X =>
      simp only [micro, Option.some.injEq, Prod.mk.injEq, true_and] at h; subst h
      simp only [pot, pk, Tm.size]
      have h1 := pow_step (show x.size + 1 + 1 ≤ 4 + x.size by omega)
      have h2 := pow_step (show x.size + 1 + 1 + 1 ≤ 4 + x.size by omega)
      have := pk_mono s (show x.size + 1 + 1 ≤ 4 + x.size by omega)
      have := pow_pos3 x.size
      have e1 : 3 ^ (x.size + 1) = 3 * 3 ^ x.size := by ring
      have e2 : 3 ^ (x.size + 1 + 1) = 9 * 3 ^ x.size := by ring
      have e4 : 3 ^ (4 + x.size) = 81 * 3 ^ x.size := by ring
      omega
    | K | S | K1 a | S1 a =>
      simp only [micro, Option.some.injEq, Prod.mk.injEq, true_and] at h; subst h
      simp only [pot, Tm.size]
      first
      | have := pk_mono s (show x.size + 1 ≤ 1 + x.size by omega); have := pow_pos3 (1 + x.size); omega
      | have := pk_mono s (show a.size ≤ a.size + 1 + x.size by omega); have := pow_pos3 (a.size + 1 + x.size); omega
      | have := pk_mono s (show a.size + x.size + 1 ≤ a.size + 1 + x.size by omega); have := pow_pos3 (a.size + 1 + x.size); omega
    | S2 a b =>
      simp only [micro, Option.some.injEq, Prod.mk.injEq, true_and] at h; subst h
      simp only [pot, pk, Tm.size]
      have := a.size_pos; have := b.size_pos
      have h1 := pow_step (show a.size + x.size + 1 ≤ a.size + b.size + 1 + x.size by omega)
      have h2 := pow_step (show b.size + x.size + 1 ≤ a.size + b.size + 1 + x.size by omega)
      have h3 := pow_step (show a.size + x.size + 1 ≤ a.size + b.size + x.size by omega)
      have h4 := pow_step (show a.size + b.size + x.size + 1 ≤ a.size + b.size + 1 + x.size by omega)
      have := pow_pos3 (a.size + x.size); have := pow_pos3 (b.size + x.size)
      omega
    | app p q =>
      simp only [micro, Option.some.injEq, Prod.mk.injEq, true_and] at h; subst h
      simp only [pot, pk, Tm.size]
      have := x.size_pos
      have h1 := pow_step (show p.size + q.size + 1 ≤ p.size + q.size + 1 + x.size by omega)
      have h2 := pow_step (show p.size + q.size + x.size + 1 ≤ p.size + q.size + 1 + x.size by omega)
      have := pk_mono s (show p.size + q.size + x.size ≤ p.size + q.size + 1 + x.size by omega)
      have := pow_step (show p.size + q.size + 1 ≤ p.size + q.size + x.size by omega)
      have := pow_pos3 (p.size + q.size)
      omega
    | num n =>
      simp only [micro, Option.some.injEq, Prod.mk.injEq, true_and] at h; subst h
      simp only [pot, Tm.size]
      have h1 := pow_step (show x.size + n.size + 1 ≤ n.size + 1 + x.size by omega)
      have := pk_mono s (show x.size + n.size ≤ n.size + 1 + x.size by omega)
      have := pow_pos3 (x.size + n.size)
      omega
  · rcases s with _ | ⟨_ | _ | _, s⟩
    · simp [micro] at h
    · simp only [micro, Option.some.injEq, Prod.mk.injEq, true_and] at h; subst h
      simp only [pot, pk]; omega
    · simp only [micro, Option.some.injEq, Prod.mk.injEq, true_and] at h; subst h
      simp only [pot, pk]; omega
    · simp [micro] at h

theorem micro_tick {c d c'} (h : micro c = some (d, c')) : d = 0 ∨ d = 1 := by
  unfold micro at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;> omega

/-! ### Halting within `t` ticks -/
theorem HaltsWithin.mono {c t} (h : HaltsWithin c t) : ∀ {t'}, t ≤ t' → HaltsWithin c t' := by
  induction h with
  | halt h => exact fun _ => .halt h
  | @more c d c' t h _ ih =>
    intro t' ht
    obtain ⟨u, rfl⟩ : ∃ u, t' = d + u := ⟨t' - d, by omega⟩
    exact .more h (ih (by omega))
theorem hw_free {c c'} (h : micro c = some (0, c')) (t) : HaltsWithin c t ↔ HaltsWithin c' t := by
  constructor
  · intro ht
    cases ht with
    | halt h' => rw [h] at h'; cases h'
    | more h' a => rw [h] at h'; cases h'; rwa [Nat.zero_add]
  · intro ht; have := HaltsWithin.more h ht; rwa [Nat.zero_add] at this
theorem hw_tick {c c'} (h : micro c = some (1, c')) :
    ¬ HaltsWithin c 0 ∧ ∀ t, HaltsWithin c (t + 1) ↔ HaltsWithin c' t := by
  have key : ∀ t, HaltsWithin c t → ∃ u, t = u + 1 ∧ HaltsWithin c' u := by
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

/-- a micro-step if it costs no tick -/
def free (c : Cfg) : Cfg := match micro c with
  | some (0, c') => c'
  | _ => c
/-- goes to the next tick and does it -/
def next (F : Cfg → ℕ) (c : Cfg) : Cfg := match micro (free^[F c] c) with
  | some (_, c') => c'
  | none => free^[F c] c

theorem free_cases (c) : (∃ c', micro c = some (0, c') ∧ free c = c') ∨
    ((micro c = none ∨ ∃ c', micro c = some (1, c')) ∧ free c = c) := by
  rcases h : micro c with _ | ⟨d, c'⟩
  · exact .inr ⟨.inl rfl, by simp [free, h]⟩
  · rcases micro_tick h with rfl | rfl
    · exact .inl ⟨c', rfl, by simp [free, h]⟩
    · exact .inr ⟨.inr ⟨c', rfl⟩, by simp [free, h]⟩
theorem free_hw (c t) : HaltsWithin (free c) t ↔ HaltsWithin c t := by
  rcases free_cases c with ⟨c', h, e⟩ | ⟨_, e⟩
  · rw [e, hw_free h]
  · rw [e]
theorem free_iter (F : ℕ) : ∀ c, pot c ≤ F → (∀ t, HaltsWithin (free^[F] c) t ↔ HaltsWithin c t) ∧
    (micro (free^[F] c) = none ∨ ∃ c', micro (free^[F] c) = some (1, c')) := by
  induction F with
  | zero =>
    intro c h
    refine ⟨fun _ => Iff.rfl, ?_⟩
    rcases free_cases c with ⟨c', h', _⟩ | ⟨h', _⟩
    · have := pot_lt h'; omega
    · exact h'
  | succ F ih =>
    intro c h
    rw [Function.iterate_succ_apply]
    rcases free_cases c with ⟨c', h', e⟩ | ⟨h', e⟩
    · have := pot_lt h'
      obtain ⟨a, b⟩ := ih (free c) (by rw [e]; omega)
      exact ⟨fun t => (a t).trans (free_hw c t), b⟩
    · rw [e, Function.iterate_fixed e]
      exact ⟨fun _ => Iff.rfl, h'⟩

theorem hw_zero {F : Cfg → ℕ} (hF : ∀ c, pot c ≤ F c) (c) : HaltsWithin c 0 ↔ micro (free^[F c] c) = none := by
  obtain ⟨a, b⟩ := free_iter _ c (hF c)
  rw [← a]
  constructor
  · intro h
    rcases b with b | ⟨c', b⟩
    · exact b
    · exact absurd h (hw_tick b).1
  · exact .halt
theorem hw_succ {F : Cfg → ℕ} (hF : ∀ c, pot c ≤ F c) (c t) : HaltsWithin c (t + 1) ↔ HaltsWithin (next F c) t := by
  obtain ⟨a, b⟩ := free_iter _ c (hF c)
  rw [← a]
  rcases b with b | ⟨c', b⟩
  · simp only [next, b]; exact ⟨fun _ => .halt b, fun _ => .halt b⟩
  · simp only [next, b]; exact (hw_tick b).2 t
theorem hw_iff {F : Cfg → ℕ} (hF : ∀ c, pot c ≤ F c) (t : ℕ) : ∀ c, HaltsWithin c t ↔
    micro (free^[F ((next F)^[t] c)] ((next F)^[t] c)) = none := by
  induction t with
  | zero => exact hw_zero hF
  | succ t ih => intro c; rw [hw_succ hF, ih, Function.iterate_succ_apply]
end A4
