import IntermediateMachine.H0.KTrivial.Count
/-! The relation `G` is primitive recursive. -/
namespace H0.KT
open PoC

/-- The bit read at this step, if any. -/
def newbit (q : State × List Bool) : List Bool :=
  match micro q.1, q.2 with
  | .read _ _, b :: _ => [b]
  | _, _ => []
def rstep (q : (State × List Bool) × List Bool) : (State × List Bool) × List Bool := (iterStep q.1, q.2 ++ newbit q.1)

theorem rstep_fix {q} (h : rstep q = q) (F : ℕ) : rstep^[F] q = q := Function.iterate_fixed h F

theorem rd_stuck {s w σ} (h1 : ∀ s', micro s ≠ .free s') (h2 : micro s ≠ .stop → w = []) : Rd s w σ ↔ σ = [] := by
  constructor
  · intro h
    cases h with
    | nil => rfl
    | free h => exact absurd h (h1 _)
    | tick h => exact absurd (h2 (by simp [h])) (by simp)
    | read h => exact absurd (h2 (by simp [h])) (by simp)
  · rintro rfl; exact .nil _ _

theorem rd_iff (F : ℕ) : ∀ (s : State) (w acc σ : List Bool), size s * 2 ^ w.length ≤ F →
    (Rd s w σ ↔ acc ++ σ <+: (rstep^[F] ((s, w), acc)).2) := by
  have base : ∀ acc σ : List Bool, σ = [] ↔ acc ++ σ <+: acc := by
    intro acc σ
    constructor
    · rintro rfl; simp
    · intro h; have := h.length_le; simpa using this
  induction F with
  | zero =>
    intro s w acc σ h
    have := s.1.size_pos
    have : 0 < size s * 2 ^ w.length := Nat.mul_pos (by unfold size; omega) (by positivity)
    omega
  | succ F ih =>
    intro s w acc σ h
    have p1 : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
    rcases hp : micro s with _ | s' | s' | ⟨s0, s1⟩
    · rw [rstep_fix (by simp [rstep, newbit, iterStep, hp]), rd_stuck (by simp [hp]) (by simp [hp])]; exact base _ _
    · rw [Function.iterate_succ_apply, show rstep ((s, w), acc) = ((s', w), acc) by simp [rstep, newbit, iterStep, hp],
        ← ih s' w acc σ (by have := size_free hp; nlinarith)]
      constructor
      · intro k
        cases k with
        | nil => exact .nil _ _
        | free h' k => rw [hp] at h'; cases h'; exact k
        | tick h' k | read h' k => rw [hp] at h'; cases h'
      · exact .free hp
    · cases w with
      | nil =>
        rw [rstep_fix (by simp [rstep, newbit, iterStep, hp]), rd_stuck (by simp [hp]) (by simp)]; exact base _ _
      | cons b v =>
        rw [Function.iterate_succ_apply, show rstep ((s, b :: v), acc) = ((s', v), acc) by
          simp [rstep, newbit, iterStep, hp], ← ih s' v acc σ (by
            have := size_tick hp
            rw [List.length_cons, pow_succ] at h
            nlinarith [Nat.one_le_two_pow (n := v.length)])]
        constructor
        · intro k
          cases k with
          | nil => exact .nil _ _
          | tick h' k => rw [hp] at h'; cases h'; exact k
          | free h' k | read h' k => rw [hp] at h'; cases h'
        · exact .tick hp
    · cases w with
      | nil =>
        rw [rstep_fix (by simp [rstep, newbit, iterStep, hp]), rd_stuck (by simp [hp]) (by simp)]; exact base _ _
      | cons b v =>
        have hsz : size (cond b s1 s0) * 2 ^ v.length ≤ F := by
          have := size_read hp b
          rw [List.length_cons, pow_succ] at h
          nlinarith [Nat.one_le_two_pow (n := v.length)]
        rw [Function.iterate_succ_apply, show rstep ((s, b :: v), acc) = ((cond b s1 s0, v), acc ++ [b]) by
          simp [rstep, newbit, iterStep, hp]]
        constructor
        · intro k
          cases k with
          | nil =>
            have := (ih (cond b s1 s0) v (acc ++ [b]) [] hsz).1 (.nil _ _)
            rw [List.append_nil] at this ⊢
            exact (List.prefix_append _ _).trans this
          | read h' k =>
            rw [hp] at h'; cases h'
            have := (ih _ v (acc ++ [b]) _ hsz).1 k
            simpa using this
          | free h' k | tick h' k => rw [hp] at h'; cases h'
        · intro k
          cases σ with
          | nil => exact .nil _ _
          | cons a σ =>
            have h1 := (ih (cond b s1 s0) v (acc ++ [b]) [] hsz).1 (.nil _ _)
            rw [List.append_nil] at h1
            have h2 : acc ++ [a] <+: (rstep^[F] ((cond b s1 s0, v), acc ++ [b])).2 :=
              List.IsPrefix.trans ⟨σ, by simp⟩ k
            have h3 := (List.prefix_of_prefix_length_le h2 h1 (by simp)).eq_of_length (by simp)
            obtain rfl : a = b := by simpa using h3
            exact .read hp ((ih _ v (acc ++ [a]) σ hsz).2 (by simpa using k))

/-- The same step on codes. -/
def cbit (q : Cod) : List Bool := if q.1.1 = 2 ∧ 2 ≤ q.1.2.length ∧ 1 ≤ q.2.length then [q.2.headI] else []
def cstep (q : Cod × List Bool) : Cod × List Bool := (pc q.1, q.2 ++ cbit q.1)
theorem cbit_enc (q : State × List Bool) : cbit (encS q.1, q.2) = newbit q := by
  obtain ⟨⟨t, p⟩, w⟩ := q
  cases t with
  | S => rcases p with _ | ⟨x, _ | ⟨y, _ | ⟨z, p⟩⟩⟩ <;> rcases w with _ | ⟨b, w⟩ <;> simp [cbit, newbit, micro, encS, Tm.enc]
  | K => rcases p with _ | ⟨x, _ | ⟨y, p⟩⟩ <;> rcases w with _ | ⟨b, w⟩ <;> simp [cbit, newbit, micro, encS, Tm.enc]
  | R => rcases p with _ | ⟨x, _ | ⟨y, p⟩⟩ <;> rcases w with _ | ⟨b, w⟩ <;> simp [cbit, newbit, micro, encS, Tm.enc]
  | app a b => rcases w with _ | ⟨b, w⟩ <;> simp [cbit, newbit, micro, encS, Tm.enc]
theorem cstep_iter (F : ℕ) (q : (State × List Bool) × List Bool) :
    (cstep^[F] ((encS q.1.1, q.1.2), q.2)).2 = (rstep^[F] q).2 := by
  have := (Function.Semiconj.iterate_right (f := fun q : (State × List Bool) × List Bool => ((encS q.1.1, q.1.2), q.2))
    (ga := rstep) (gb := cstep) (fun q => by simp only [cstep, rstep, cbit_enc, pc_enc]) F) q
  rw [← this]
theorem cstep_prim : Primrec cstep := by
  have q1 : Primrec fun q : Cod × List Bool => q.1 := Primrec.fst
  have w := Primrec.snd.comp q1
  have l := Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp q1))
  refine (pc_prim.comp q1).pair (Primrec.list_append.comp Primrec.snd (Primrec.ite
    ((Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp q1)) (Primrec.const 2)).and
      ((Primrec.nat_le.comp (Primrec.const 2) l).and (Primrec.nat_le.comp (Primrec.const 1) (Primrec.list_length.comp w))))
    (Primrec.list_cons.comp (Primrec.list_headI.comp w) (Primrec.const [])) (Primrec.const [])))

theorem rd_prim (s : State) : PrimrecPred fun q : List Bool × List Bool => Rd s q.1 q.2 := by
  have F : Primrec fun q : List Bool × List Bool => size s * 2 ^ q.1.length :=
    Primrec.nat_mul.comp (Primrec.const _) ((prim_pow 2).comp (Primrec.list_length.comp Primrec.fst))
  have i : Primrec fun q : List Bool × List Bool => (((encS s, q.1), []) : Cod × List Bool) :=
    ((Primrec.const _).pair Primrec.fst).pair (Primrec.const _)
  have it := Primrec.snd.comp (Primrec.nat_iterate F i (cstep_prim.comp Primrec.snd).to₂)
  refine (Primrec.eq.comp (Primrec.list_take.comp (Primrec.list_length.comp Primrec.snd) it) Primrec.snd).of_eq fun q => ?_
  rw [rd_iff _ s q.1 [] q.2 le_rfl, List.nil_append, ← cstep_iter _ ((s, q.1), []), List.prefix_iff_eq_take]
  exact eq_comm

theorem halts_prim (c) : PrimrecPred (Halts (st c)) :=
  (E_prim.comp (Primrec.list_append.comp (Primrec.const (text (prog c))) Primrec.id)).of_eq fun w =>
    E_text _ (noR_prog c) w

theorem g_prim (c) : PrimrecPred fun q : (ℕ × List Bool) × List Bool => G (st c) q.1.1 q.1.2 q.2 := by
  refine ((halts_prim c).comp Primrec.snd).and (PrimrecPred.and ?_ ((rd_prim (st c)).comp
    (Primrec.snd.pair (Primrec.snd.comp Primrec.fst))))
  exact prim_forall_lt (P := fun (q : (ℕ × List Bool) × List Bool) m => ¬ Halts (st c) (q.2.take m)) (f := fun q => q.1.1)
    ((halts_prim c).comp (Primrec.list_take.comp Primrec.snd (Primrec.snd.comp Primrec.fst))).not
    (Primrec.fst.comp Primrec.fst)

/-- `σ` (a description of a word of length `n`) is visible at stage `t`. -/
def Vis (c : Turing.ToPartrec.Code) (t n : ℕ) (σ : List Bool) : Prop := 2 ^ t ≤ 2 ^ σ.length * cnt t (G (st c) n σ)

theorem Vis.succ {c t n σ} (h : Vis c t n σ) : Vis c (t + 1) n σ := by
  have key : ∀ t (P : List Bool → Prop), (∀ w u, P w → P (w ++ u)) → 2 * cnt t P ≤ cnt (t + 1) P := by
    intro t
    induction t with
    | zero =>
      intro P hP
      by_cases h : P []
      · rw [cnt_true (n := 0 + 1) (P := P) fun v _ => by simpa using hP [] v h]; simp [cnt, h]
      · simp [cnt, h]
    | succ t ih =>
      intro P hP
      have h0 := ih (fun v => P (false :: v)) fun w u => hP (false :: w) u
      have h1 := ih (fun v => P (true :: v)) fun w u => hP (true :: w) u
      rw [cnt, show cnt (t + 1 + 1) P = cnt (t + 1) (fun v => P (false :: v)) + cnt (t + 1) (fun v => P (true :: v)) from rfl]
      omega
  have := Nat.mul_le_mul_left (2 ^ σ.length) (key t (G (st c) n σ) fun w u g => g.append u)
  unfold Vis at *
  rw [pow_succ]; nlinarith
theorem Vis.mono {c t t' n σ} (h : Vis c t n σ) (ht : t ≤ t') : Vis c t' n σ := by
  induction ht with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem vis_prim (c) : PrimrecPred fun q : ℕ × (ℕ × List Bool) => Vis c q.1 q.2.1 q.2.2 := by
  classical
  have g : PrimrecPred fun q : (ℕ × (ℕ × List Bool)) × (ℕ × List Bool) => G (st c) q.1.2.1 q.1.2.2 q.2.2 :=
    (g_prim c).comp ((Primrec.snd.comp Primrec.fst).pair (Primrec.snd.comp Primrec.snd))
  have s : Primrec₂ fun (q : ℕ × (ℕ × List Bool)) (r : ℕ × List Bool) =>
      if G (st c) q.2.1 q.2.2 r.2 then r.1 + 1 else r.1 :=
    Primrec.ite g (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)) (Primrec.fst.comp Primrec.snd)
  have n : Primrec fun q : ℕ × (ℕ × List Bool) => cnt q.1 (G (st c) q.2.1 q.2.2) :=
    (Primrec.list_foldl (words_prim.comp Primrec.fst) (Primrec.const 0) s).of_eq fun q => by
      classical exact (cnt_eq q.1 _).symm
  exact Primrec.nat_le.comp ((prim_pow 2).comp Primrec.fst) (Primrec.nat_mul.comp
    ((prim_pow 2).comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))) n)
end H0.KT
