import IntermediateMachine.A3.Machine
/-! `Mach.OK` for the S/K machine: halting within `t` ticks is primitive recursive. Terms are coded by numbers. -/
namespace A3
open Rows PoC

def Tm.enc : Tm → ℕ
  | .S => 0
  | .K => 1
  | .num j => 2 * j + 2
  | .app t u => 2 * Nat.pair t.enc u.enc + 3

theorem Tm.size_enc (t : Tm) : t.size ≤ t.enc + 1 := by
  induction t with
  | S | K | num j => simp [size, enc] <;> omega
  | app t u h1 h2 => have := Nat.add_le_pair t.enc u.enc; simp only [size, enc]; omega

/-- the micro-step on codes: (head, stack), ticks -/
def pc (q : (ℕ × List ℕ) × ℕ) : (ℕ × List ℕ) × ℕ :=
  if q.1.1 = 0 then
    if 3 ≤ q.1.2.length then
      ((q.1.2.headI, q.1.2.tail.tail.headI :: (2 * Nat.pair q.1.2.tail.headI q.1.2.tail.tail.headI + 3) ::
        q.1.2.tail.tail.tail), q.2 + 1) else q
  else if q.1.1 = 1 then
    if 2 ≤ q.1.2.length then ((q.1.2.headI, q.1.2.tail.tail), q.2) else q
  else if q.1.1 % 2 = 1 then
    ((((q.1.1 - 3) / 2).unpair.1, ((q.1.1 - 3) / 2).unpair.2 :: q.1.2), q.2)
  else if 1 ≤ q.1.2.length then
    if q.1.1 = 2 then ((q.1.2.headI, q.1.2.tail), q.2) else ((q.1.2.headI, (q.1.1 - 2) :: q.1.2.tail), q.2)
  else q

/-- the head has enough arguments, or is an application -/
def live (s : ℕ × List ℕ) : Prop :=
  (s.1 = 0 ∧ 3 ≤ s.2.length) ∨ (s.1 = 1 ∧ 2 ≤ s.2.length) ∨ (2 ≤ s.1 ∧ s.1 % 2 = 1) ∨ (2 ≤ s.1 ∧ 1 ≤ s.2.length)
instance (s) : Decidable (live s) := inferInstanceAs (Decidable (_ ∨ _))

def encS (s : State) : ℕ × List ℕ := (s.1.enc, s.2.map Tm.enc)

theorem pc_enc (q : State × ℕ) : pc (encS q.1, q.2) = (encS (iterStep q).1, (iterStep q).2) := by
  obtain ⟨⟨t, p⟩, k⟩ := q
  cases t with
  | S => rcases p with _ | ⟨x, _ | ⟨y, _ | ⟨z, p⟩⟩⟩ <;> simp [pc, iterStep, micro, encS, Tm.enc]
  | K => rcases p with _ | ⟨x, _ | ⟨y, p⟩⟩ <;> simp [pc, iterStep, micro, encS, Tm.enc]
  | app t u =>
    have h : (2 * Nat.pair t.enc u.enc + 3) % 2 = 1 := by omega
    simp [pc, iterStep, micro, encS, Tm.enc, h]
  | num j =>
    have h : ∀ j, (2 * j + 2) % 2 = 0 := fun j => by omega
    rcases p with _ | ⟨x, p⟩ <;> rcases j with _ | j <;> simp [pc, iterStep, micro, encS, Tm.enc, h] <;> rfl

theorem live_enc (s : State) : live (encS s) ↔ micro s ≠ none := by
  obtain ⟨t, p⟩ := s
  cases t with
  | S => rcases p with _ | ⟨x, _ | ⟨y, _ | ⟨z, p⟩⟩⟩ <;> simp [live, micro, encS, Tm.enc]
  | K => rcases p with _ | ⟨x, _ | ⟨y, p⟩⟩ <;> simp [live, micro, encS, Tm.enc]
  | app t u => simp [live, micro, encS, Tm.enc]
  | num j => rcases p with _ | ⟨x, p⟩ <;> rcases j with _ | j <;> simp [live, micro, encS, Tm.enc]

theorem pc_iter (F : ℕ) (q : State × ℕ) : pc^[F] (encS q.1, q.2) = (encS (iterStep^[F] q).1, (iterStep^[F] q).2) :=
  ((Function.Semiconj.iterate_right (f := fun q : State × ℕ => (encS q.1, q.2)) (ga := iterStep) (gb := pc)
    (fun q => (pc_enc q).symm) F) q).symm

section prim
variable {α : Type*} [Primcodable α]
theorem p_ite {c : α → Prop} [DecidablePred c] {f g : α → (ℕ × List ℕ) × ℕ} (hc : PrimrecPred c) (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => if c a then f a else g a := Primrec.ite hc hf hg

theorem pc_prim : Primrec pc := by
  have h : Primrec fun q : (ℕ × List ℕ) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have l : Primrec fun q : (ℕ × List ℕ) × ℕ => q.1.2 := Primrec.snd.comp Primrec.fst
  have k : Primrec fun q : (ℕ × List ℕ) × ℕ => q.2 := Primrec.snd
  have l1 := Primrec.list_tail.comp l
  have l2 := Primrec.list_tail.comp l1
  have l3 := Primrec.list_tail.comp l2
  have a0 := Primrec.list_headI.comp l
  have a1 := Primrec.list_headI.comp l1
  have a2 := Primrec.list_headI.comp l2
  have len := Primrec.list_length.comp l
  have ap : Primrec fun q : (ℕ × List ℕ) × ℕ => 2 * Nat.pair q.1.2.tail.headI q.1.2.tail.tail.headI + 3 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec₂.natPair.comp a1 a2)) (Primrec.const 3)
  have up : Primrec fun q : (ℕ × List ℕ) × ℕ => ((q.1.1 - 3) / 2).unpair :=
    Primrec.unpair.comp (Primrec.nat_div.comp (Primrec.nat_sub.comp h (Primrec.const 3)) (Primrec.const 2))
  unfold pc
  refine Primrec.ite (Primrec.eq.comp h (Primrec.const 0)) (Primrec.ite (Primrec.nat_le.comp (Primrec.const 3) len)
    ((a0.pair (Primrec.list_cons.comp a2 (Primrec.list_cons.comp ap l3))).pair (Primrec.succ.comp k)) Primrec.id) ?_
  refine Primrec.ite (Primrec.eq.comp h (Primrec.const 1)) (Primrec.ite (Primrec.nat_le.comp (Primrec.const 2) len)
    ((a0.pair l2).pair k) Primrec.id) ?_
  refine Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp h (Primrec.const 2)) (Primrec.const 1))
    (((Primrec.fst.comp up).pair (Primrec.list_cons.comp (Primrec.snd.comp up) l)).pair k) ?_
  exact Primrec.ite (Primrec.nat_le.comp (Primrec.const 1) len) (Primrec.ite (Primrec.eq.comp h (Primrec.const 2))
    ((a0.pair l1).pair k)
    ((a0.pair (Primrec.list_cons.comp (Primrec.nat_sub.comp h (Primrec.const 2)) l1)).pair k)) Primrec.id

theorem live_prim : PrimrecPred live := by
  have h : Primrec fun q : ℕ × List ℕ => q.1 := Primrec.fst
  have len := Primrec.list_length.comp (Primrec.snd (α := ℕ) (β := List ℕ))
  have c := fun n : ℕ => Primrec.const (α := ℕ × List ℕ) n
  exact ((Primrec.eq.comp h (c 0)).and (Primrec.nat_le.comp (c 3) len)).or
    (((Primrec.eq.comp h (c 1)).and (Primrec.nat_le.comp (c 2) len)).or
    (((Primrec.nat_le.comp (c 2) h).and (Primrec.eq.comp (Primrec.nat_mod.comp h (c 2)) (c 1))).or
    ((Primrec.nat_le.comp (c 2) h).and (Primrec.nat_le.comp (c 1) len))))

/-- Halting within `t` ticks is primitive recursive as soon as the initial state is. -/
theorem haltsWithin_prim {e : α → State} {T B : α → ℕ} (he : Primrec fun a => encS (e a)) (hT : Primrec T) (hB : Primrec B)
    (hb : ∀ a, size (e a) ≤ B a) : PrimrecPred fun a => HaltsWithin (e a) (T a) := by
  have hF : Primrec fun a => B a * 2 ^ T a := Primrec.nat_mul.comp hB ((prim_pow 2).comp hT)
  have hi : Primrec fun a => pc^[B a * 2 ^ T a] (encS (e a), 0) :=
    Primrec.nat_iterate hF (he.pair (Primrec.const 0)) (pc_prim.comp Primrec.snd).to₂
  refine ((live_prim.comp (Primrec.fst.comp hi)).not.and (Primrec.nat_le.comp (Primrec.snd.comp hi) hT)).of_eq ?_
  intro a
  have h1 := haltsWithin_iff _ (e a) (T a) 0 (Nat.mul_le_mul_right (2 ^ T a) (hb a))
  have h2 := pc_iter (B a * 2 ^ T a) (e a, 0)
  simp only at h2
  rw [h1, h2, live_enc, zero_add, not_not]
end prim

/-! ### Reading -/
theorem readF_le (x : ℕ) : ∀ f n, (readF x f n).2 ≤ n - 1 := by
  intro f
  induction f with
  | zero => intro n; simp [readF]
  | succ f ih =>
    intro n
    cases n with
    | zero => simp [readF]
    | succ n =>
      have h1 := ih n
      have h2 := ih (readF x f n).2
      simp only [readF]; split <;> simp only <;> omega

theorem readF_fuel (x : ℕ) : ∀ f n, n ≤ f → readF x f n = readF x n n := by
  intro f
  induction f using Nat.strong_induction_on with
  | _ f ih =>
    intro n h
    cases n with
    | zero => cases f <;> rfl
    | succ n =>
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      have e1 := ih f (by omega) n (by omega)
      have l := readF_le x n n
      have e2 := ih f (by omega) (readF x n n).2 (by omega)
      have e3 : readF x n (readF x n n).2 = readF x (readF x n n).2 (readF x n n).2 := by
        rcases Nat.lt_or_ge n (f + 1) with hn | hn
        · exact ih n hn (readF x n n).2 (by omega)
        · omega
      simp only [readF, e1, e2, e3]

/-- recurrence equation, without fuel -/
theorem readF_succ (x n : ℕ) : readF x (n + 1) (n + 1) = if x.testBit n then
      (.app (readF x n n).1 (readF x (readF x n n).2 (readF x n n).2).1, (readF x (readF x n n).2 (readF x n n).2).2)
    else (if 0 < n ∧ x.testBit (n - 1) then .K else .S, n - 1) := by
  have l := readF_le x n n
  have e := readF_fuel x n (readF x n n).2 (by omega)
  simp only [readF, e]

def ptab (x n : ℕ) : ℕ × ℕ := ((readF x n n).1.enc, (readF x n n).2)

def pg (x : ℕ) (l : List (ℕ × ℕ)) : ℕ × ℕ :=
  if l.length = 0 then (0, 0) else
  if x / 2 ^ (l.length - 1) % 2 = 1 then
    (2 * Nat.pair (l.getD (l.length - 1) (0, 0)).1 (l.getD (l.getD (l.length - 1) (0, 0)).2 (0, 0)).1 + 3,
      (l.getD (l.getD (l.length - 1) (0, 0)).2 (0, 0)).2)
  else (if 0 < l.length - 1 ∧ x / 2 ^ (l.length - 1 - 1) % 2 = 1 then 1 else 0, l.length - 1 - 1)

theorem pg_ptab (x n : ℕ) : pg x ((List.range n).map (ptab x)) = ptab x n := by
  have g : ∀ i, i < n → ((List.range n).map (ptab x)).getD i (0, 0) = ptab x i := by
    intro i hi; simp [List.getD, hi]
  have tb : ∀ i, x.testBit i = true ↔ x / 2 ^ i % 2 = 1 := by
    intro i; rw [Nat.testBit_eq_decide_div_mod_eq]; simp
  cases n with
  | zero => rfl
  | succ n =>
    have l := readF_le x n n
    have g1 := g n (by omega)
    have g2 := g (ptab x n).2 (by simp only [ptab]; omega)
    unfold pg
    rw [List.length_map, List.length_range, Nat.add_sub_cancel, g1, g2]
    rw [ptab.eq_1 x (n + 1), readF_succ]
    simp only [← tb, Nat.succ_ne_zero, ite_false, ptab]
    split
    · rfl
    · split <;> rfl

theorem pg_prim : Primrec₂ pg := by
  have x : Primrec fun p : ℕ × List (ℕ × ℕ) => p.1 := Primrec.fst
  have l : Primrec fun p : ℕ × List (ℕ × ℕ) => p.2 := Primrec.snd
  have len := Primrec.list_length.comp l
  have n := Primrec.nat_sub.comp len (Primrec.const 1)
  have m := Primrec.nat_sub.comp n (Primrec.const 1)
  have gd : ∀ {i : ℕ × List (ℕ × ℕ) → ℕ}, Primrec i →
      Primrec fun p : ℕ × List (ℕ × ℕ) => p.2.getD (i p) (0, 0) := fun hi =>
    (Primrec.list_getD (0, 0)).comp l hi
  have a := gd n
  have b := gd (Primrec.snd.comp a)
  have bit : ∀ {i : ℕ × List (ℕ × ℕ) → ℕ}, Primrec i →
      PrimrecPred fun p : ℕ × List (ℕ × ℕ) => p.1 / 2 ^ i p % 2 = 1 := fun hi =>
    Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp x ((prim_pow 2).comp hi)) (Primrec.const 2))
      (Primrec.const 1)
  refine Primrec.ite (Primrec.eq.comp len (Primrec.const 0)) (Primrec.const _) (Primrec.ite (bit n) ?_ ?_)
  · exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec₂.natPair.comp (Primrec.fst.comp a) (Primrec.fst.comp b))) (Primrec.const 3)).pair (Primrec.snd.comp b)
  · exact (Primrec.ite ((Primrec.nat_lt.comp (Primrec.const 0) n).and (bit m)) (Primrec.const 1)
      (Primrec.const 0)).pair m

theorem ptab_prim : Primrec₂ ptab :=
  Primrec.nat_strong_rec ptab (g := fun x l => some (pg x l)) (Primrec.option_some.comp pg_prim).to₂
    fun x n => congrArg some (pg_ptab x n)

theorem read_prim : Primrec fun x => (read x).enc :=
  Primrec.fst.comp (ptab_prim.comp Primrec.id lg_prim)

theorem ok : mach.OK where
  monox := monox
  monof := monof
  primx := by
    have h1 : Primrec fun p : ℕ × ℕ => (read p.1).enc := read_prim.comp Primrec.fst
    have := haltsWithin_prim (e := fun p : ℕ × ℕ => (read p.1, [])) (T := fun p => p.2) (B := fun p => (read p.1).enc + 1)
      (h1.pair (Primrec.const [])) Primrec.snd (Primrec.succ.comp h1)
      (fun p => by simpa [size, sizes] using (read p.1).size_enc)
    obtain ⟨_, h⟩ := this
    exact h.of_eq fun p => by simp [mach]
  primf := by
    have h1 : Primrec fun p : ℕ × ℕ × ℕ => (read p.1).enc := read_prim.comp Primrec.fst
    have j : Primrec fun p : ℕ × ℕ × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
    have := haltsWithin_prim (e := fun p : ℕ × ℕ × ℕ => (read p.1, [.num p.2.1])) (T := fun p => p.2.2)
      (B := fun p => (read p.1).enc + 1 + (p.2.1 + 1))
      (h1.pair (Primrec.list_cons.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) j)
        (Primrec.const 2)) (Primrec.const []))) (Primrec.snd.comp Primrec.snd)
      (Primrec.nat_add.comp (Primrec.succ.comp h1) (Primrec.succ.comp j))
      (fun p => by simpa [size, sizes, Tm.size] using (read p.1).size_enc)
    obtain ⟨_, h⟩ := this
    exact h.of_eq fun p => by simp [mach]
end A3
