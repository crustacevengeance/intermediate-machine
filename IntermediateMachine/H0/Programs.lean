import IntermediateMachine.H0.Compiler
import IntermediateMachine.H0.Basic
/-! Programs that read their input: runs with an exact count of the bits eaten by `S`. The combinators below are produced
by a program (bracket abstraction). Their wrappers cost no bit, so that the loops have a constant period. -/
namespace H0
open StateTransition Relation

/-- The run from `s` to `s'` reads no bit and eats exactly `k` bits. -/
inductive RT : State → ℕ → State → Prop
  | refl (s) : RT s 0 s
  | free {s s' s'' k} : micro s = .free s' → RT s' k s'' → RT s k s''
  | tick {s s' s'' k} : micro s = .tick s' → RT s' k s'' → RT s (k + 1) s''

theorem RT.trans {a b c k l} (h : RT a k b) (h' : RT b l c) : RT a (k + l) c := by
  induction h with
  | refl => rwa [Nat.zero_add]
  | free h _ ih => exact .free h (ih h')
  | tick h _ ih => rw [Nat.add_right_comm]; exact .tick h (ih h')
theorem RT.zero {a b c k} (h : RT a 0 b) (h' : RT b k c) : RT a k c := by
  have := h.trans h'; rwa [Nat.zero_add] at this
theorem t_app {t u p k x} (h : RT (t, u :: p) k x) : RT (t ⬝ u, p) k x := .free rfl h
theorem t_K {a b p k x} (h : RT (a, p) k x) : RT (.K, a :: b :: p) k x := .free rfl h
theorem t_S {a b c p k x} (h : RT (a, c :: (b ⬝ c) :: p) k x) : RT (.S, a :: b :: c :: p) (k + 1) x := .tick rfl h
/-- runs as long as the head is S, K or an application -/
macro "tk" : tactic => `(tactic| repeat with_reducible first | apply t_app | apply t_K | apply t_S)

theorem RT.halts {s k s'} (h : RT s k s') (w : List Bool) : Halts s w ↔ k ≤ w.length ∧ Halts s' (w.drop k) := by
  induction h generalizing w with
  | refl => simp
  | free h _ ih => rw [halts_free h]; exact ih w
  | tick h _ ih =>
    rw [halts_tick h]
    cases w with
    | nil => simp
    | cons b v => simp only [List.cons.injEq, List.length_cons, List.drop_succ_cons, Nat.add_le_add_iff_right, ← ih v]
                  exact ⟨fun ⟨_, _, ⟨_, h⟩, k⟩ => h ▸ k, fun k => ⟨_, _, ⟨rfl, rfl⟩, k⟩⟩
theorem RT.halts_append {s k s'} (h : RT s k s') {u v : List Bool} (hu : u.length = k) : Halts s (u ++ v) ↔ Halts s' v := by
  rw [h.halts, ← hu]; simp

/-- A run without reading takes some number of ticks. -/
theorem rt_of_reaches {s s'} (h : Rn s s') : ∃ k, RT s k s' := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .refl _⟩
  | head h _ ih =>
    obtain ⟨k, hk⟩ := ih
    simp only [nu, Option.mem_def] at h
    split at h
    · rename_i h1; cases h; exact ⟨k, .free h1 hk⟩
    · rename_i h1; cases h; exact ⟨k + 1, .tick h1 hk⟩
    · cases h
/-- A run that stops reaches a blocked state without reading. -/
theorem dom_of_halts {s w} (h : Halts s w) : (eval nu s).Dom := by
  induction h with
  | @stop s w h => exact Part.dom_iff_mem.2 ⟨s, mem_eval.2 ⟨.refl, by simp [nu, h]⟩⟩
  | @free s s' w h _ ih => rwa [reaches_eval (show Reaches nu s s' from .single (by simp [nu, h]))]
  | @tick s s' b w h _ ih => rwa [reaches_eval (show Reaches nu s s' from .single (by simp [nu, h]))]
  | @read s s0 s1 b w h _ ih => exact Part.dom_iff_mem.2 ⟨s, mem_eval.2 ⟨.refl, by simp [nu, h]⟩⟩
theorem halts_K (w) : Halts (.K, []) w := .stop rfl

/-! ### The cost of a run -/
/-- The run from `s` eats exactly the word `w`, stops, and reads `r` bits. -/
inductive Path : State → List Bool → ℕ → Prop
  | stop {s} : micro s = .stop → Path s [] 0
  | free {s s' w r} : micro s = .free s' → Path s' w r → Path s w r
  | tick {s s' b w r} : micro s = .tick s' → Path s' w r → Path s (b :: w) r
  | read {s s0 s1 b w r} : micro s = .read s0 s1 → Path (cond b s1 s0) w r → Path s (b :: w) (r + 1)

theorem Path.halts {s w r} (h : Path s w r) : Halts s w := by
  induction h with
  | stop h => exact .stop h
  | free h _ ih => exact .free h ih
  | tick h _ ih => exact .tick h ih
  | read h _ ih => exact .read h ih
theorem Path.not_nil {s w r} (h : Path s w r) (hw : w ≠ []) : ¬ Halts s [] := by
  induction h with
  | stop h => exact absurd rfl hw
  | free h _ ih => rw [halts_free h]; exact ih hw
  | tick h _ ih => rw [halts_tick h]; simp
  | read h _ ih => rw [halts_read h]; simp
/-- Before its end, the run has not stopped. -/
theorem Path.exact {s w r} (h : Path s w r) : ∀ m < w.length, ¬ Halts s (w.take m) := by
  induction h with
  | stop h => intro m hm; simp at hm
  | free h _ ih => intro m hm; rw [halts_free h]; exact ih m hm
  | tick h _ ih =>
    intro m hm; rw [halts_tick h]
    cases m with
    | zero => simp
    | succ m => simp only [List.take_succ_cons]; rintro ⟨_, _, e, k⟩; cases e; exact ih m (by simpa using hm) k
  | read h _ ih =>
    intro m hm; rw [halts_read h]
    cases m with
    | zero => simp
    | succ m => simp only [List.take_succ_cons]; rintro ⟨_, _, e, k⟩; cases e; exact ih m (by simpa using hm) k
theorem RT.path {s k s' w r} (h : RT s k s') (hw : Path s' w r) : ∀ u : List Bool, u.length = k → Path s (u ++ w) r := by
  induction h with
  | refl => intro u hu; rw [List.length_eq_zero_iff.1 hu]; exact hw
  | free h _ ih => intro u hu; exact .free h (ih hw u hu)
  | tick h _ ih =>
    intro u hu
    cases u with
    | nil => simp at hu
    | cons b u => exact .tick h (ih hw u (by simpa using hu))

theorem Path.cnt_all {s w r} (h : Path s w r) : ∀ t, w.length ≤ t → 2 ^ t ≤ 2 ^ r * cnt t (Halts s) := by
  induction h with
  | stop h => intro t _; rw [cnt_true fun _ _ => .stop h]; simp
  | free h _ ih => intro t ht; rw [cnt_congr fun v _ => halts_free h]; exact ih t ht
  | @tick s s' b w r h _ ih =>
    intro t ht
    obtain ⟨t, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by simp at ht; omega⟩
    have := ih t (by simpa using ht)
    have e : ∀ b, cnt t (fun v => Halts s (b :: v)) = cnt t (Halts s') := fun b => cnt_congr fun v _ => by
      rw [halts_tick h]; simp
    rw [cnt, e, e, pow_succ]; nlinarith
  | @read s s0 s1 b w r h _ ih =>
    intro t ht
    obtain ⟨t, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by simp at ht; omega⟩
    have := ih t (by simpa using ht)
    have e : ∀ b, cnt t (fun v => Halts s (b :: v)) = cnt t (Halts (cond b s1 s0)) := fun b => cnt_congr fun v _ => by
      rw [halts_read h]; simp
    rw [cnt, e, e, pow_succ 2 t, pow_succ 2 r]
    cases b <;> simp only [cond] at * <;> nlinarith [Nat.zero_le (2 ^ r * cnt t (Halts s0)), Nat.zero_le (2 ^ r * cnt t (Halts s1))]
/-- A run that stops after `m` bits and within `t` bits, and that reads `r` bits, has a measure at least `2^-r`. -/
theorem Path.cnt_late {s w r} (h : Path s w r) : ∀ m t, m < w.length → w.length ≤ t →
    2 ^ t ≤ 2 ^ r * cnt t (fun v => Halts s v ∧ ¬ Halts s (v.take m)) := by
  have zero : ∀ {s w r}, Path s w r → ∀ t, 0 < w.length → w.length ≤ t →
      2 ^ t ≤ 2 ^ r * cnt t (fun v => Halts s v ∧ ¬ Halts s (v.take 0)) := by
    intro s w r h t hw ht
    refine (h.cnt_all t ht).trans (Nat.mul_le_mul_left _ (cnt_mono fun v _ hv => ⟨hv, ?_⟩))
    rw [List.take_zero]; exact h.not_nil (by intro e; simp [e] at hw)
  induction h with
  | stop h => intro m t hm; simp at hm
  | free h _ ih => intro m t hm ht; rw [cnt_congr fun v _ => by rw [halts_free h, halts_free h]]; exact ih m t hm ht
  | @tick s s' b w r h k ih =>
    intro m t hm ht
    cases m with
    | zero => exact zero (.tick h k) t hm ht
    | succ m =>
      obtain ⟨t, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by simp at ht; omega⟩
      have := ih m t (by simpa using hm) (by simpa using ht)
      have e : ∀ b, cnt t (fun v => Halts s (b :: v) ∧ ¬ Halts s ((b :: v).take (m + 1))) =
          cnt t (fun v => Halts s' v ∧ ¬ Halts s' (v.take m)) := fun b => cnt_congr fun v _ => by
        rw [halts_tick h, halts_tick h]; simp
      rw [cnt, e, e, pow_succ]; nlinarith
  | @read s s0 s1 b w r h k ih =>
    intro m t hm ht
    cases m with
    | zero => exact zero (.read h k) t hm ht
    | succ m =>
      obtain ⟨t, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by simp at ht; omega⟩
      have := ih m t (by simpa using hm) (by simpa using ht)
      have e : ∀ b, cnt t (fun v => Halts s (b :: v) ∧ ¬ Halts s ((b :: v).take (m + 1))) =
          cnt t (fun v => Halts (cond b s1 s0) v ∧ ¬ Halts (cond b s1 s0) (v.take m)) := fun b => cnt_congr fun v _ => by
        rw [halts_read h, halts_read h]; simp
      rw [cnt, e, e, pow_succ 2 t, pow_succ 2 r]
      cases b <;> simp only [cond] at * <;> nlinarith [Nat.zero_le (2 ^ r * cnt t (fun v => Halts s0 v ∧ ¬ Halts s0 (v.take m))),
        Nat.zero_le (2 ^ r * cnt t (fun v => Halts s1 v ∧ ¬ Halts s1 (v.take m)))]

/-! ### Texts -/
def text : Tm → List Bool
  | .S => [false, false]
  | .K => [false, true]
  | .R => []
  | .app a b => true :: (text a ++ text b)
/-- term without `R` -/
def NoR : Tm → Prop
  | .S | .K => True
  | .R => False
  | .app a b => NoR a ∧ NoR b
theorem readTm_text (t : Tm) (h : NoR t) : ∀ w, readTm (text t ++ w) = some (t, w) := by
  induction t with
  | S | K => intro w; rfl
  | R => exact h.elim
  | app a b ha hb =>
    intro w
    have ex : ∀ w, readTm (true :: w) = (readTm w).bind fun a => (readF w.length a.2).map fun b => (.app a.1 b.1, b.2) :=
      fun w => rfl
    rw [text, List.cons_append, ex, List.append_assoc, ha h.1, Option.bind_some,
      readF_mono _ _ _ (show readF (text b ++ w).length (text b ++ w) = _ from hb h.2 w) _ (by simp)]
    rfl
theorem E_text (t : Tm) (h : NoR t) (w) : E (text t ++ w) ↔ Halts (t, [.R]) w := by
  unfold E; rw [readTm_text t h]; simp

/-! ### The combinators -/
/-- `n ↦ 2 n` and `n ↦ 2 n + 1` -/
def Do : Tm := DL ⬝ DL
def Du : Tm := .S ⬝ (.K ⬝ SC) ⬝ (DL ⬝ DL)
/-- `\l r n. r (C (K K) (CN n K)) (r (r (l (Do (Do n))) (l (Du (Do n)))) (r (l (Do (Du n))) (l (Du (Du n)))))` -/
def wG (C : Tm) : Tm := .S ⬝ (.K ⬝ (.S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ (.S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ .K) ⬝ (.K ⬝ (.S ⬝ (.K ⬝ (C ⬝ (.K ⬝ .K))) ⬝ (.S ⬝ CN ⬝ (.K ⬝ .K)))))))) ⬝ (.S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ .S))) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ .K))) ⬝ (.S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ .S))) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ .K))) ⬝ (.S ⬝ (.K ⬝ .K) ⬝ (.S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ .K) ⬝ (.K ⬝ (.S ⬝ (.K ⬝ Do) ⬝ Do))))))) ⬝ (.S ⬝ (.K ⬝ .K) ⬝ (.S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ .K) ⬝ (.K ⬝ (.S ⬝ (.K ⬝ Du) ⬝ Do)))))))) ⬝ (.S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ .S))) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ .K))) ⬝ (.S ⬝ (.K ⬝ .K) ⬝ (.S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ .K) ⬝ (.K ⬝ (.S ⬝ (.K ⬝ Do) ⬝ Du))))))) ⬝ (.S ⬝ (.K ⬝ .K) ⬝ (.S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ .K) ⬝ (.K ⬝ (.S ⬝ (.K ⬝ Du) ⬝ Du))))))
/-- `\r x n. (wG C) (S S K x r) r n` -/
def wA (C : Tm) : Tm := .S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ (wG C)))) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.S ⬝ .S ⬝ .K))) ⬝ .K))) ⬝ .K
/-- `\r. (wA C) r (wA C) (SC K)` -/
def wU (C : Tm) : Tm := .S ⬝ (.S ⬝ (wA C) ⬝ (.K ⬝ (wA C))) ⬝ (.K ⬝ (SC ⬝ .K))
/-- `\l r y n. r (l y (SC n)) (C (K K) (CN n (CN y K)))` -/
def nG (C : Tm) : Tm := .S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ .S))) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ .S))))) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ (.S ⬝ (.K ⬝ .K) ⬝ (.S ⬝ (.K ⬝ .S) ⬝ .K))))) ⬝ (.S ⬝ (.K ⬝ .K) ⬝ (.S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ .S))) ⬝ (.S ⬝ (.K ⬝ .K)))) ⬝ (.K ⬝ (.K ⬝ SC)))))))) ⬝ (.K ⬝ (.K ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ (C ⬝ (.K ⬝ .K))))) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ CN)) ⬝ (.S ⬝ (.K ⬝ .K) ⬝ (.S ⬝ CN ⬝ (.K ⬝ .K)))))))
/-- `\r x. (nG C) (S S K x r) r` -/
def nA (C : Tm) : Tm := .S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ (nG C)))) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.S ⬝ .S ⬝ .K))) ⬝ .K))) ⬝ .K
/-- `\y r. (nA C) r (nA C) y K` -/
def nV (C : Tm) : Tm := .S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.S ⬝ (nA C) ⬝ (.K ⬝ (nA C))))) ⬝ .K)) ⬝ (.K ⬝ (.K ⬝ .K))

theorem rep_Do {n N} (h : RepN n N) : RepN (2 * n) (Do ⬝ N) := rep_double _ h .rfl fun s => by unfold Do; skh
theorem rep_Du {n N} (h : RepN n N) : RepN (2 * n + 1) (Du ⬝ N) := by
  refine repN_succ (N := ?N0) ?h ?r
  case h => intro s; unfold Du; skh
  exact rep_double _ h .rfl fun s => by skh
def dg (b : Bool) : Tm := cond b Du Do
theorem rep_dg {n N} (b : Bool) (h : RepN n N) : RepN (2 * n + b.toNat) (dg b ⬝ N) := by
  cases b
  · exact rep_Do h
  · exact rep_Du h

/-- `X` becomes `Y` in head position, without eating any bit. -/
def T0 (X Y : Tm) : Prop := ∀ s, RT (X, s) 0 (Y, s)
theorem T0.rfl {X} : T0 X X := fun _ => .refl _
end H0
