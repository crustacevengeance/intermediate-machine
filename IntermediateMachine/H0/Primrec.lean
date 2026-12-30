import IntermediateMachine.H0.Basic
import IntermediateMachine.Degree.Counting
/-! `E` is primitive recursive. Terms are coded by numbers. -/
namespace H0
open PoC (prim_pow)

/-! ### Running with a bound on the number of micro-steps -/
def iterStep (q : State × List Bool) : State × List Bool :=
  match micro q.1, q.2 with
  | .free s, w => (s, w)
  | .tick s, _ :: v => (s, v)
  | .read s0 s1, b :: v => (cond b s1 s0, v)
  | _, _ => q

def Tm.size : Tm → ℕ
  | .S | .K | .R => 1
  | .app t u => t.size + u.size + 1
def sizes (p : List Tm) : ℕ := (p.map Tm.size).sum
def size (s : State) : ℕ := s.1.size + sizes s.2
theorem Tm.size_pos (t : Tm) : 1 ≤ t.size := by cases t <;> simp [Tm.size]

theorem size_free {s s'} (h : micro s = .free s') : size s' + 1 ≤ size s := by
  obtain ⟨t, p⟩ := s
  unfold micro at h
  split at h <;> simp only [Act.free.injEq, reduceCtorEq] at h <;> subst h <;> rename_i heq <;> cases heq <;>
    simp only [size, sizes, List.map_cons, List.sum_cons, Tm.size] <;> omega
theorem size_tick {s s'} (h : micro s = .tick s') : size s' + 1 ≤ 2 * size s := by
  obtain ⟨t, p⟩ := s
  unfold micro at h
  split at h <;> simp only [Act.tick.injEq, reduceCtorEq] at h <;> subst h <;> rename_i heq <;> cases heq <;>
    simp only [size, sizes, List.map_cons, List.sum_cons, Tm.size] <;> omega
theorem size_read {s s0 s1} (h : micro s = .read s0 s1) (b : Bool) : size (cond b s1 s0) + 1 ≤ 2 * size s := by
  obtain ⟨t, p⟩ := s
  unfold micro at h
  split at h <;> simp only [Act.read.injEq, reduceCtorEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;> rename_i heq <;> cases heq <;>
    cases b <;> simp only [cond, size, sizes, List.map_cons, List.sum_cons, Tm.size] <;> omega

theorem iterStep_fix {q} (h : iterStep q = q) (F : ℕ) : iterStep^[F] q = q := Function.iterate_fixed h F

theorem halts_iff (F : ℕ) : ∀ (s : State) (w : List Bool), size s * 2 ^ w.length ≤ F →
    (Halts s w ↔ micro (iterStep^[F] (s, w)).1 = .stop) := by
  induction F with
  | zero =>
    intro s w h
    have := s.1.size_pos
    have : 0 < size s * 2 ^ w.length := Nat.mul_pos (by unfold size; omega) (by positivity)
    omega
  | succ F ih =>
    intro s w h
    have p1 : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
    rcases hp : micro s with _ | s' | s' | ⟨s0, s1⟩
    · rw [iterStep_fix (by simp [iterStep, hp])]; exact ⟨fun _ => hp, fun _ => .stop hp⟩
    · rw [Function.iterate_succ_apply, show iterStep (s, w) = (s', w) by simp [iterStep, hp], halts_free hp]
      exact ih _ _ (by have := size_free hp; nlinarith)
    · rw [halts_tick hp]
      cases w with
      | nil => rw [iterStep_fix (by simp [iterStep, hp])]; simp [hp]
      | cons b v =>
        rw [Function.iterate_succ_apply, show iterStep (s, b :: v) = (s', v) by simp [iterStep, hp], ← ih s' v]
        · simp
        · have := size_tick hp
          rw [List.length_cons, pow_succ] at h
          nlinarith [Nat.one_le_two_pow (n := v.length)]
    · rw [halts_read hp]
      cases w with
      | nil => rw [iterStep_fix (by simp [iterStep, hp])]; simp [hp]
      | cons b v =>
        rw [Function.iterate_succ_apply, show iterStep (s, b :: v) = (cond b s1 s0, v) by simp [iterStep, hp],
          ← ih (cond b s1 s0) v]
        · simp
        · have := size_read hp b
          rw [List.length_cons, pow_succ] at h
          nlinarith [Nat.one_le_two_pow (n := v.length)]

/-! ### Codes -/
def Tm.enc : Tm → ℕ
  | .S => 0
  | .K => 1
  | .R => 2
  | .app t u => Nat.pair t.enc u.enc + 3
theorem Tm.size_enc (t : Tm) : t.size ≤ t.enc + 1 := by
  induction t with
  | S | K | R => simp [size, enc]
  | app t u h1 h2 => have := Nat.add_le_pair t.enc u.enc; simp only [size, enc]; omega

abbrev Cod := (ℕ × List ℕ) × List Bool
def pc (q : Cod) : Cod :=
  if 3 ≤ q.1.1 then (((q.1.1 - 3).unpair.1, (q.1.1 - 3).unpair.2 :: q.1.2), q.2)
  else if q.1.1 = 1 then
    if 2 ≤ q.1.2.length then ((q.1.2.headI, q.1.2.tail.tail), q.2) else q
  else if q.1.1 = 0 then
    if 3 ≤ q.1.2.length ∧ 1 ≤ q.2.length then
      ((q.1.2.headI, q.1.2.tail.tail.headI :: (Nat.pair q.1.2.tail.headI q.1.2.tail.tail.headI + 3) ::
        q.1.2.tail.tail.tail), q.2.tail) else q
  else
    if 2 ≤ q.1.2.length ∧ 1 ≤ q.2.length then
      ((if q.2.headI = true then q.1.2.tail.headI else q.1.2.headI, q.1.2.tail.tail), q.2.tail) else q
def dead (s : ℕ × List ℕ) : Prop := (s.1 = 0 ∧ s.2.length < 3) ∨ (s.1 = 1 ∧ s.2.length < 2) ∨ (s.1 = 2 ∧ s.2.length < 2)
def encS (s : State) : ℕ × List ℕ := (s.1.enc, s.2.map Tm.enc)

theorem pc_enc (q : State × List Bool) : pc (encS q.1, q.2) = (encS (iterStep q).1, (iterStep q).2) := by
  obtain ⟨⟨t, p⟩, w⟩ := q
  cases t with
  | S => rcases p with _ | ⟨x, _ | ⟨y, _ | ⟨z, p⟩⟩⟩ <;> rcases w with _ | ⟨b, w⟩ <;> simp [pc, iterStep, micro, encS, Tm.enc]
  | K => rcases p with _ | ⟨x, _ | ⟨y, p⟩⟩ <;> simp [pc, iterStep, micro, encS, Tm.enc]
  | R => rcases p with _ | ⟨x, _ | ⟨y, p⟩⟩ <;> rcases w with _ | ⟨_ | _, w⟩ <;> simp [pc, iterStep, micro, encS, Tm.enc]
  | app t u => simp [pc, iterStep, micro, encS, Tm.enc]
theorem dead_enc (s : State) : dead (encS s) ↔ micro s = .stop := by
  obtain ⟨t, p⟩ := s
  cases t with
  | S => rcases p with _ | ⟨x, _ | ⟨y, _ | ⟨z, p⟩⟩⟩ <;> simp [dead, micro, encS, Tm.enc]
  | K => rcases p with _ | ⟨x, _ | ⟨y, p⟩⟩ <;> simp [dead, micro, encS, Tm.enc]
  | R => rcases p with _ | ⟨x, _ | ⟨y, p⟩⟩ <;> simp [dead, micro, encS, Tm.enc]
  | app t u => simp [dead, micro, encS, Tm.enc]
theorem pc_iter (F : ℕ) (q : State × List Bool) : pc^[F] (encS q.1, q.2) = (encS (iterStep^[F] q).1, (iterStep^[F] q).2) :=
  ((Function.Semiconj.iterate_right (f := fun q : State × List Bool => (encS q.1, q.2)) (ga := iterStep) (gb := pc)
    (fun q => (pc_enc q).symm) F) q).symm

theorem pc_prim : Primrec pc := by
  have h : Primrec fun q : Cod => q.1.1 := Primrec.fst.comp Primrec.fst
  have l : Primrec fun q : Cod => q.1.2 := Primrec.snd.comp Primrec.fst
  have w : Primrec fun q : Cod => q.2 := Primrec.snd
  have l1 := Primrec.list_tail.comp l
  have l2 := Primrec.list_tail.comp l1
  have l3 := Primrec.list_tail.comp l2
  have a0 := Primrec.list_headI.comp l
  have a1 := Primrec.list_headI.comp l1
  have a2 := Primrec.list_headI.comp l2
  have w1 := Primrec.list_tail.comp w
  have len := Primrec.list_length.comp l
  have wl := Primrec.nat_le.comp (Primrec.const 1) (Primrec.list_length.comp w)
  have ap : Primrec fun q : Cod => Nat.pair q.1.2.tail.headI q.1.2.tail.tail.headI + 3 :=
    Primrec.nat_add.comp (Primrec₂.natPair.comp a1 a2) (Primrec.const 3)
  have up : Primrec fun q : Cod => (q.1.1 - 3).unpair := Primrec.unpair.comp (Primrec.nat_sub.comp h (Primrec.const 3))
  unfold pc
  refine Primrec.ite (Primrec.nat_le.comp (Primrec.const 3) h)
    (((Primrec.fst.comp up).pair (Primrec.list_cons.comp (Primrec.snd.comp up) l)).pair w) ?_
  refine Primrec.ite (Primrec.eq.comp h (Primrec.const 1)) (Primrec.ite (Primrec.nat_le.comp (Primrec.const 2) len)
    ((a0.pair l2).pair w) Primrec.id) ?_
  refine Primrec.ite (Primrec.eq.comp h (Primrec.const 0)) (Primrec.ite ((Primrec.nat_le.comp (Primrec.const 3) len).and wl)
    ((a0.pair (Primrec.list_cons.comp a2 (Primrec.list_cons.comp ap l3))).pair w1) Primrec.id) ?_
  exact Primrec.ite ((Primrec.nat_le.comp (Primrec.const 2) len).and wl)
    (((Primrec.ite (Primrec.eq.comp (Primrec.list_headI.comp w) (Primrec.const true)) a1 a0).pair l2).pair w1) Primrec.id

theorem dead_prim : PrimrecPred dead := by
  have h : Primrec fun q : ℕ × List ℕ => q.1 := Primrec.fst
  have len := Primrec.list_length.comp (Primrec.snd (α := ℕ) (β := List ℕ))
  have c := fun n : ℕ => Primrec.const (α := ℕ × List ℕ) n
  exact ((Primrec.eq.comp h (c 0)).and (Primrec.nat_lt.comp len (c 3))).or
    (((Primrec.eq.comp h (c 1)).and (Primrec.nat_lt.comp len (c 2))).or
    ((Primrec.eq.comp h (c 2)).and (Primrec.nat_lt.comp len (c 2))))

/-! ### Reading -/
theorem readF_len : ∀ f w a, readF f w = some a → a.2.length < w.length := by
  intro f
  induction f with
  | zero => intro w a h; simp [readF] at h
  | succ f ih =>
    intro w a h
    match w with
    | [] => simp [readF] at h
    | [false] => simp [readF] at h
    | false :: b :: w => simp only [readF, Option.some.injEq] at h; subst h; simp
    | true :: w =>
      simp only [readF, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a1, h1, b1, h2, rfl⟩ := h
      have := ih _ _ h1; have := ih _ _ h2; simp only [List.length_cons]; omega
theorem readF_suffix : ∀ f w a, readF f w = some a → a.2 = w.drop (w.length - a.2.length) := by
  intro f
  induction f with
  | zero => intro w a h; simp [readF] at h
  | succ f ih =>
    intro w a h
    match w with
    | [] => simp [readF] at h
    | [false] => simp [readF] at h
    | false :: b :: w =>
      simp only [readF, Option.some.injEq] at h; subst h
      simp [show w.length + 1 + 1 - w.length = 2 by omega]
    | true :: w =>
      simp only [readF, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a1, h1, b1, h2, rfl⟩ := h
      have l1 := readF_len _ _ _ h1; have l2 := readF_len _ _ _ h2
      have e1 := ih _ _ h1; have e2 := ih _ _ h2
      simp only [List.length_cons]
      rw [show w.length + 1 - b1.2.length = (w.length - b1.2.length) + 1 by omega, List.drop_succ_cons]
      conv_lhs => rw [e2, e1]
      rw [List.drop_drop, List.length_drop]
      congr 1; omega
theorem readF_fuel : ∀ f w, w.length ≤ f → readF f w = readTm w := by
  intro f
  induction f using Nat.strong_induction_on with
  | _ f ih =>
    intro w hw
    unfold readTm
    cases f with
    | zero => rw [show w.length = 0 by omega]
    | succ f =>
      match w with
      | [] => simp [readF]
      | [false] => simp [readF]
      | false :: b :: w => simp [readF]
      | true :: w =>
        simp only [List.length_cons] at hw ⊢
        simp only [readF]
        rw [ih f (by omega) w (by omega), ← show readF w.length w = readTm w from rfl]
        rcases h : readF w.length w with _ | a
        · rfl
        · have := readF_len _ _ _ h
          simp only [Option.bind_some]
          rw [ih f (by omega) a.2 (by omega), ← ih w.length (by omega) a.2 (by omega)]
theorem readTm_true (w) : readTm (true :: w) = (readTm w).bind fun a => (readTm a.2).map fun b => (.app a.1 b.1, b.2) := by
  rw [show readTm (true :: w) = readF (w.length + 1) (true :: w) from rfl]
  simp only [readF]
  rw [show readF w.length w = readTm w from rfl]
  rcases h : readTm w with _ | a
  · rfl
  · have := readF_len _ _ _ h
    simp only [Option.bind_some]; rw [readF_fuel _ _ (by omega)]

/-- The result of the reading of the last `n` bits of `w`: the code of the term, and the number of bits left. -/
def ptab (w : List Bool) (n : ℕ) : Option (ℕ × ℕ) :=
  (readTm (w.drop (w.length - n))).map fun a => (a.1.enc, a.2.length)

theorem ptab_big (w n) (h : w.length ≤ n) : ptab w n = ptab w w.length := by
  unfold ptab; rw [Nat.sub_eq_zero_of_le h, Nat.sub_self]

/-- The recurrence equation for `ptab`. -/
def pg' (w : List Bool) (l : List (Option (ℕ × ℕ))) : Option (ℕ × ℕ) :=
  if l.length = 0 then none else
  if w.length < l.length then l.getD w.length none else
  if (w.drop (w.length - l.length)).headI = true then
    (l.getD (l.length - 1) none).bind fun a => (l.getD a.2 none).map fun b => (Nat.pair a.1 b.1 + 3, b.2)
  else if l.length = 1 then none
  else some (if (w.drop (w.length - l.length)).tail.headI = true then 1 else 0, l.length - 2)

theorem pg_ptab (w n) : pg' w ((List.range n).map (ptab w)) = ptab w n := by
  have g : ∀ i, i < n → ((List.range n).map (ptab w)).getD i none = ptab w i := by
    intro i hi; simp [List.getD, hi]
  unfold pg'
  simp only [List.length_map, List.length_range]
  by_cases h0 : n = 0
  · subst h0; simp [ptab, readTm, readF]
  rw [ite_eq_right h0]
  by_cases h1 : w.length < n
  · rw [ite_eq_left h1, g _ h1, ← ptab_big w n h1.le]
  rw [ite_eq_right h1]
  have hl : (w.drop (w.length - n)).length = n := by rw [List.length_drop]; omega
  have hd : ∀ k ≤ n, w.drop (w.length - k) = (w.drop (w.length - n)).drop (n - k) := by
    intro k hk; rw [List.drop_drop]; congr 1; omega
  rw [g _ (by omega)]
  conv_rhs => unfold ptab
  have e1 : ptab w (n - 1) = (readTm ((w.drop (w.length - n)).drop 1)).map fun a => (a.1.enc, a.2.length) := by
    unfold ptab; rw [hd _ (by omega), show n - (n - 1) = 1 by omega]
  rw [e1]
  have hp : ∀ k, k < n → ptab w k = (readTm ((w.drop (w.length - n)).drop (n - k))).map fun a => (a.1.enc, a.2.length) := by
    intro k hk; unfold ptab; rw [hd _ (by omega)]
  generalize w.drop (w.length - n) = v at *
  match v with
  | [] => simp at hl; omega
  | [false] => simp at hl; subst hl; simp [readTm, readF]
  | false :: b :: v =>
    simp only [List.length_cons] at hl
    subst hl
    cases b <;> simp [readTm, readF, Tm.enc]
  | true :: v =>
    simp only [List.length_cons] at hl
    subst hl
    rw [readTm_true]
    simp only [List.headI_cons, ite_true, List.drop_succ_cons, List.drop_zero]
    rcases h : readTm v with _ | a
    · rfl
    · have l1 := readF_len _ _ _ h
      have l2 := readF_suffix _ _ _ h
      simp only [Option.map_some, Option.bind_some]
      rw [g _ (by omega), hp _ (by omega), show v.length + 1 - a.2.length = (v.length - a.2.length) + 1 by omega,
        List.drop_succ_cons, ← l2]
      rcases readTm a.2 with _ | b
      · rfl
      · rfl

theorem pg_prim : Primrec₂ pg' := by
  have w : Primrec fun p : List Bool × List (Option (ℕ × ℕ)) => p.1 := Primrec.fst
  have l : Primrec fun p : List Bool × List (Option (ℕ × ℕ)) => p.2 := Primrec.snd
  have len := Primrec.list_length.comp l
  have wl := Primrec.list_length.comp w
  have gd : ∀ {α : Type} [Primcodable α] {f : α → List (Option (ℕ × ℕ))} {i : α → ℕ}, Primrec f → Primrec i →
      Primrec fun p => (f p).getD (i p) none := fun hf hi => (Primrec.list_getD none).comp hf hi
  have dr := Primrec.list_drop.comp (Primrec.nat_sub.comp wl len) w
  have hb : ∀ {f : List Bool × List (Option (ℕ × ℕ)) → List Bool}, Primrec f → PrimrecPred fun p => (f p).headI = true :=
    fun hf => Primrec.eq.comp (Primrec.list_headI.comp hf) (Primrec.const true)
  refine Primrec.ite (Primrec.eq.comp len (Primrec.const 0)) (Primrec.const none) ?_
  refine Primrec.ite (Primrec.nat_lt.comp wl len) (gd l wl) ?_
  refine Primrec.ite (hb dr) ?_ ?_
  · refine Primrec.option_bind (gd l (Primrec.nat_sub.comp len (Primrec.const 1))) ?_
    refine Primrec.option_map (gd (l.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)) ?_
    exact (Primrec.nat_add.comp (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp Primrec.snd)) (Primrec.const 3)).pair (Primrec.snd.comp Primrec.snd)
  · refine Primrec.ite (Primrec.eq.comp len (Primrec.const 1)) (Primrec.const none) ?_
    exact Primrec.option_some.comp ((Primrec.ite (hb (Primrec.list_tail.comp dr)) (Primrec.const 1) (Primrec.const 0)).pair
      (Primrec.nat_sub.comp len (Primrec.const 2)))

theorem ptab_prim : Primrec₂ ptab :=
  Primrec.nat_strong_rec ptab (g := fun w l => some (pg' w l)) (Primrec.option_some.comp pg_prim).to₂
    fun w n => congrArg some (pg_ptab w n)

/-- `E`, on codes. -/
theorem E_iff (w : List Bool) : E w ↔ ∃ a, ptab w w.length = some a ∧
    dead (pc^[(a.1 + 2) * 2 ^ a.2] ((a.1, [2]), w.drop (w.length - a.2))).1 := by
  have key : ∀ a, readTm w = some a → (Halts (a.1, [.R]) a.2 ↔
      dead (pc^[(a.1.enc + 2) * 2 ^ a.2.length] ((a.1.enc, [2]), w.drop (w.length - a.2.length))).1) := by
    intro a h
    rw [halts_iff ((a.1.enc + 2) * 2 ^ a.2.length) (a.1, [.R]) a.2 (Nat.mul_le_mul_right _ (by
      have := a.1.size_enc; simp only [size, sizes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Tm.size]; omega))]
    have := pc_iter ((a.1.enc + 2) * 2 ^ a.2.length) ((a.1, [.R]), a.2)
    rw [← readF_suffix _ _ _ h, show ((a.1.enc, [2]), a.2) = (encS (a.1, [.R]), a.2) from rfl, this, dead_enc]
  unfold E ptab
  rw [Nat.sub_self, List.drop_zero]
  constructor
  · rintro ⟨a, h1, h2⟩; exact ⟨_, by rw [h1]; rfl, (key a h1).1 h2⟩
  · rintro ⟨b, h1, h2⟩
    obtain ⟨a, h3, rfl⟩ := Option.map_eq_some_iff.1 h1
    exact ⟨a, h3, (key a h3).2 h2⟩

theorem E_prim : PrimrecPred E := by
  classical
  have w : Primrec fun p : List Bool × (ℕ × ℕ) => p.1 := Primrec.fst
  have a : Primrec fun p : List Bool × (ℕ × ℕ) => p.2.1 := Primrec.fst.comp Primrec.snd
  have r : Primrec fun p : List Bool × (ℕ × ℕ) => p.2.2 := Primrec.snd.comp Primrec.snd
  have F := Primrec.nat_mul.comp (Primrec.nat_add.comp a (Primrec.const 2)) ((prim_pow 2).comp r)
  have st := (a.pair (Primrec.const [2])).pair
    (Primrec.list_drop.comp (Primrec.nat_sub.comp (Primrec.list_length.comp w) r) w)
  have it := Primrec.nat_iterate F st (pc_prim.comp Primrec.snd).to₂
  have d := (dead_prim.comp (Primrec.fst.comp it)).decide
  have o : Primrec fun w : List Bool => Option.casesOn (motive := fun _ => Bool) (ptab w w.length) false fun a =>
      decide (dead (pc^[(a.1 + 2) * 2 ^ a.2] ((a.1, [2]), w.drop (w.length - a.2))).1) :=
    Primrec.option_casesOn (ptab_prim.comp Primrec.id Primrec.list_length) (Primrec.const false) d.to₂
  refine (Primrec.eq.comp o (Primrec.const true)).of_eq fun w => ?_
  rw [E_iff]
  rcases ptab w w.length with _ | a <;> simp
end H0
