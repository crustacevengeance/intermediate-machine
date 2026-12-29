import IntermediateMachine.M22x18.HalfTapes
import Mathlib.Tactic.Ring
import Mathlib.Order.Prod.Lex.Basic
/-! THE RANK: on ANY tape, except for the cut (state A on a blank), loops of period 2 and the infinite walk,
one (lexicographic) quantity decreases at each step. -/
namespace M22x18
open D

/-! ### local data -/
def fl (q : Fin 22) : ℕ := if q = 19 then 3 else if q = 20 then 2 else if q = 21 then 1 else 0
def na (q : Fin 22) : ℕ := if q = 18 then 0 else 1
def cl (q : Fin 22) : ℕ := if q = 15 then 2 else if q ∈ [9, 10, 11, 12, 16, 18, 19, 20, 21] then 0 else 1
def sb (q : Fin 22) : ℕ := if q ∈ [0, 1, 2, 3, 4, 5, 6, 7, 17] then 1 else 0
def od (q : Fin 22) : ℕ := [0, 6, 6, 5, 4, 2, 1, 7, 0, 3, 2, 1, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0].getD q.val 0
def dig (s : Fin 18) : ℕ := if s ∈ [1, 2, 3, 4, 5] then 1 else 0
def dv (s : Fin 18) : ℕ := if s = 2 ∨ s = 4 then 1 else 0
def ci (s : Fin 18) : ℕ := if s = 6 then 1 else 0
def ch (s : Fin 18) : ℕ := if s = 10 then 1 else 0
def cf (s : Fin 18) : ℕ := if s = 7 then 1 else 0
def cu (s : Fin 18) : ℕ := if s = 1 ∨ s = 2 then 1 else 0
/-- "leftward" type of the states that bounce, M and V -/
def bg (q : Fin 22) (s : Fin 18) : ℕ := if q = 4 ∧ s ∈ [1, 2, 5] ∨ q = 14 ∧ s ∈ [8, 10] then 1 else 0
def lf (q : Fin 22) (s : Fin 18) : Bool := q ∈ [6, 8, 13, 15, 18] ∨ bg q s = 1
def nz (s : Fin 18) : ℕ := if s = 0 then 0 else 1

/-- comparison of the binary number of the text: 0 = larger afterwards, 1 = equal, 2 = unknown -/
def vc (q : Fin 22) (s y : Fin 18) (r : Bool) (q' : Fin 22) : ℕ :=
  if q ≠ 15 ∧ q' ≠ 15 then (if dig y = dig s ∧ dv y = dv s then 1 else 2)
  else if q ≠ 15 then (if r = false ∧ dig y = dig s ∧ dv y = dv s then 0 else 2)
  else if q' = 15 then (if r = false ∧ dig y = dig s ∧ (if dig y = 1 then dv s = 1 ∧ dv y = 0 else dv s = 0 ∧ dv y = 0) then 1 else 2)
  else (if dig y = 1 ∧ dig s = 1 ∧ dv y = dv s + 1 then 1 else 2)

/-- what the table must satisfy, for each instruction -/
def Loc (q : Fin 22) (s y : Fin 18) (r : Bool) (q' : Fin 22) : Prop :=
  fl q' < fl q ∨ fl q' = fl q ∧ ((fl q = 0 ∧ ci y < ci s) ∨ (fl q = 0 → ci y = ci s) ∧ (na q' < na q ∨ na q' = na q ∧
  (ch y < ch s ∨ ch y = ch s ∧ (vc q s y r q' = 0 ∨ vc q s y r q' = 1 ∧ (cl q' < cl q ∨ cl q' = cl q ∧
  ((cl q = 1 ∧ cf y < cf s) ∨ (cl q = 1 → cf y = cf s) ∧ (sb q' < sb q ∨ sb q' = sb q ∧
  ((sb q = 1 ∧ cu y < cu s) ∨ (sb q = 1 → cu y = cu s) ∧ (od q' < od q ∨ od q' = od q ∧
  ((q = 4 ∧ q' = 4 ∨ q = 14 ∧ q' = 14) ∧ bg q s = (if r then 0 else 1) ∧ s ≠ 0 ∨ ¬ (q = 4 ∨ q = 14 ∨ q' = 4 ∨ q' = 14) ∧
    lf q s = !r ∧ (∀ t, lf q' t = !r) ∧ (s ≠ 0 ∨ q = 15)))))))))))
instance (q s y r q') : Decidable (Loc q s y r q') := by unfold Loc; infer_instance

theorem table_all : ∀ (q : Fin 22) (s : Fin 18), (q = 18 ∧ s = 0) ∨ (M q s).all (fun z => decide (Loc q s z.1 z.2.1 z.2.2)) = true := by
  decide +kernel
theorem table_loc {q s y r q'} (h : M q s = some (y, r, q')) (hc : ¬ (q = 18 ∧ s = 0)) : Loc q s y r q' := by
  have := (table_all q s).resolve_left hc
  rw [h] at this
  simpa using this

/-! ### configuration (state, left, cell read, right) -/
abbrev C4 := Fin 22 × List (Fin 18) × Fin 18 × List (Fin 18)
def ap (y : Fin 18) (r : Bool) (q' : Fin 22) (L R : List (Fin 18)) : C4 :=
  bif r then (q', push y L, hd R, R.tail) else (q', L.tail, hd L, push y R)

def cnt (f : Fin 18 → ℕ) : List (Fin 18) → ℕ
  | [] => 0
  | s :: L => f s + cnt f L
theorem cnt_push (f : Fin 18 → ℕ) (h : f 0 = 0) (y L) : cnt f (push y L) = f y + cnt f L := by
  unfold push; split
  · simp [cnt, h]
  · rfl
theorem cnt_pop (f : Fin 18 → ℕ) (h : f 0 = 0) (L) : f (hd L) + cnt f L.tail = cnt f L := by cases L <;> simp [cnt, hd, h]
def tot (f : Fin 18 → ℕ) (c : C4) : ℕ := cnt f c.2.1 + f c.2.2.1 + cnt f c.2.2.2
theorem tot_ap (f : Fin 18 → ℕ) (h : f 0 = 0) (y r q' L R) : tot f (ap y r q' L R) = cnt f L + f y + cnt f R := by
  have a := cnt_pop f h L
  have b := cnt_pop f h R
  cases r <;> simp only [tot, ap, Bool.cond_true, Bool.cond_false, cnt_push f h] <;> omega

/-- binary value on the right, then on the left with `k` digits on the right -/
def vr : List (Fin 18) → ℕ
  | [] => 0
  | s :: R => dv s * 2 ^ cnt dig R + vr R
def vl : List (Fin 18) → ℕ → ℕ
  | [], _ => 0
  | s :: L, k => dv s * 2 ^ k + vl L (k + dig s)
def val (L : List (Fin 18)) (s : Fin 18) (R : List (Fin 18)) : ℕ := vl L (cnt dig R + dig s) + dv s * 2 ^ cnt dig R + vr R

theorem dv_le (s) : dv s ≤ dig s := by revert s; decide
theorem dig_le (s) : dig s ≤ 1 := by revert s; decide
theorem vr_lt (R) : vr R < 2 ^ cnt dig R := by
  induction R with
  | nil => simp [vr, cnt]
  | cons s R ih =>
    have := dv_le s; have h1 := dig_le s
    simp only [vr, cnt]
    rcases Nat.lt_or_ge (dig s) 1 with h | h
    · have e : dig s = 0 := by omega
      have e' : dv s = 0 := by omega
      simpa [e, e'] using ih
    · have e : dig s = 1 := by omega
      rw [e, Nat.add_comm 1, pow_succ]
      have : dv s * 2 ^ cnt dig R ≤ 1 * 2 ^ cnt dig R := Nat.mul_le_mul_right _ (by omega)
      omega
theorem vl_le (L) : ∀ k, vl L k + 2 ^ k ≤ 2 ^ (k + cnt dig L) := by
  induction L with
  | nil => intro k; simp [vl, cnt]
  | cons s L ih =>
    intro k
    have := dv_le s; have h1 := dig_le s
    simp only [vl, cnt]
    have ih := ih (k + dig s)
    rw [Nat.add_assoc] at ih
    rcases Nat.lt_or_ge (dig s) 1 with h | h
    · have e : dig s = 0 := by omega
      have e' : dv s = 0 := by omega
      simpa [e, e'] using ih
    · have e : dig s = 1 := by omega
      rw [e] at ih ⊢
      rw [pow_succ] at ih
      have : dv s * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
      omega
theorem val_lt (L s R) : val L s R < 2 ^ (cnt dig L + dig s + cnt dig R) := by
  have h1 := vl_le L (cnt dig R + dig s)
  have h2 := vr_lt (s :: R)
  simp only [vr, cnt] at h2
  rw [show cnt dig L + dig s + cnt dig R = cnt dig R + dig s + cnt dig L by ring]
  rw [Nat.add_comm (dig s)] at h2
  unfold val; omega
theorem vl_push (y L k) : vl (push y L) k = dv y * 2 ^ k + vl L (k + dig y) := by
  unfold push; split
  · simp [vl, dv]
  · rfl
theorem vr_push (y R) : vr (push y R) = dv y * 2 ^ cnt dig R + vr R := by
  unfold push; split
  · simp [vr, dv]
  · rfl
theorem vl_pop (L k) : dv (hd L) * 2 ^ k + vl L.tail (k + dig (hd L)) = vl L k := by
  cases L with
  | nil => simp [vl, hd, dv]
  | cons a L => rfl
theorem vr_pop (R) : dv (hd R) * 2 ^ cnt dig R.tail + vr R.tail = vr R := by
  cases R with
  | nil => simp [vr, hd, dv, cnt]
  | cons a R => rfl
/-- moving does not change the value -/
theorem val_ap (y r q' L R) : val (ap y r q' L R).2.1 (ap y r q' L R).2.2.1 (ap y r q' L R).2.2.2 = val L y R := by
  cases r with
  | true =>
    have a := vr_pop R
    have b := cnt_pop dig rfl R
    simp only [ap, Bool.cond_true, val, vl_push]
    rw [show cnt dig R.tail + dig (hd R) = cnt dig R by omega]; omega
  | false =>
    have a := vl_pop L (cnt dig R + dig y)
    simp only [ap, Bool.cond_false, val, cnt_push dig rfl, vr_push]
    rw [show dig y + cnt dig R = cnt dig R + dig y by ring]; omega

/-- number of the text, plus the carry of state I -/
def V (c : C4) : ℕ := val c.2.1 c.2.2.1 c.2.2.2 + if c.1 = 15 then 2 ^ cnt dig c.2.2.2 else 0
def Wd (c : C4) : ℕ := 2 ^ (tot dig c + 1) - V c
theorem V_lt (c : C4) : V c < 2 ^ (tot dig c + 1) := by
  have h := val_lt c.2.1 c.2.2.1 c.2.2.2
  have : 2 ^ cnt dig c.2.2.2 ≤ 2 ^ (cnt dig c.2.1 + dig c.2.2.1 + cnt dig c.2.2.2) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_succ]; unfold V tot; split <;> omega

def pos (c : C4) : ℕ := 2 * (if lf c.1 c.2.2.1 then c.2.1.length else c.2.2.2.length) + nz c.2.2.1

abbrev Rg := ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ
def rg (c : C4) : Rg :=
  toLex (fl c.1, toLex (if fl c.1 = 0 then tot ci c else 0, toLex (na c.1, toLex (tot ch c, toLex (Wd c, toLex (cl c.1,
    toLex (if cl c.1 = 1 then tot cf c else 0, toLex (sb c.1, toLex (if sb c.1 = 1 then tot cu c else 0, toLex (2 * od c.1 + bg c.1 c.2.2.1, pos c))))))))))

/-- loop of period 2 -/
def Bo (c : C4) : Prop := c.1 = 4 ∧ (c.2.2.1 ∈ [1, 2, 5] ∧ hd c.2.1 ∈ [14, 15, 16] ∨ c.2.2.1 ∈ [14, 15, 16] ∧ hd c.2.2.2 ∈ [1, 2, 5]) ∨
  c.1 = 14 ∧ (c.2.2.1 ∈ [8, 10] ∧ hd c.2.1 = 9 ∨ c.2.2.1 = 9 ∧ hd c.2.2.2 ∈ [8, 10])
instance (c) : Decidable (Bo c) := by unfold Bo; infer_instance

/-- infinite walk of I to the left -/
def Ma (c : C4) : Prop := c.1 = 15 ∧ c.2.2.1 = 0 ∧ c.2.1 = []

theorem ap_fst (y r q' L R) : (ap y r q' L R).1 = q' := by cases r <;> rfl

theorem vc0 {q s y r q'} (h : vc q s y r q' = 0) : q ≠ 15 ∧ q' = 15 ∧ r = false ∧ dig y = dig s ∧ dv y = dv s := by
  unfold vc at h
  by_cases h1 : q = 15 <;> by_cases h2 : q' = 15 <;> simp only [h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, and_true, and_false, ite_true, ite_false] at h ⊢ <;>
    split_ifs at h <;> simp_all
theorem vc1 {q s y r q'} (h : vc q s y r q' = 1) : dig y = dig s ∧ (q ≠ 15 ∧ q' ≠ 15 ∧ dv y = dv s ∨
    q = 15 ∧ q' = 15 ∧ r = false ∧ (dig s = 1 ∧ dv s = 1 ∧ dv y = 0 ∨ dig s = 0 ∧ dv s = 0 ∧ dv y = 0) ∨
    q = 15 ∧ q' ≠ 15 ∧ dig s = 1 ∧ dv y = dv s + 1) := by
  have hd := dig_le y
  unfold vc at h
  by_cases h1 : q = 15 <;> by_cases h2 : q' = 15 <;> simp only [h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, and_true, and_false, ite_true, ite_false] at h ⊢ <;>
    split_ifs at h <;> simp_all <;> omega

theorem V_ap {q s y r q' L R} :
    (vc q s y r q' = 0 → V (q, L, s, R) < V (ap y r q' L R)) ∧ (vc q s y r q' = 1 → V (ap y r q' L R) = V (q, L, s, R)) := by
  have e := val_ap y r q' L R
  have k : dig y = dig s → dv y = dv s → val L y R = val L s R := fun h1 h2 => by simp only [val, h1, h2]
  have hl : r = false → cnt dig (ap y r q' L R).2.2.2 = dig y + cnt dig R := by rintro rfl; exact cnt_push dig rfl y R
  unfold V
  rw [e, ap_fst]
  constructor
  · intro h
    obtain ⟨h1, rfl, _, h4, h5⟩ := vc0 h
    have := Nat.two_pow_pos (cnt dig (ap y r 15 L R).2.2.2)
    simp only [h1, ite_true, ite_false, k h4 h5]; omega
  · intro h
    obtain ⟨h1, ⟨h2, h3, h4⟩ | ⟨rfl, rfl, h4, h5⟩ | ⟨rfl, h3, h4, h5⟩⟩ := vc1 h
    · simp only [h2, h3, ite_false, k h1 h4]
    · simp only [ite_true, hl h4]
      rcases h5 with ⟨h5, h6, h7⟩ | ⟨h5, h6, h7⟩
      · simp only [val, h1, h5, h6, h7, pow_add]; omega
      · simp only [val, h1, h5, h6, h7, Nat.zero_add]
    · simp only [h3, ite_true, ite_false, val, h1, h5, Nat.add_mul]; omega

/-- THE RANK DECREASES -/
theorem rg_lt {q s y r q'} {L R : List (Fin 18)} (hM : M q s = some (y, r, q')) (hc : ¬ (q = 18 ∧ s = 0))
    (hb : ¬ Bo (q, L, s, R)) (hm : ¬ Ma (q, L, s, R)) : rg (ap y r q' L R) < rg (q, L, s, R) := by
  have T : ∀ f : Fin 18 → ℕ, f 0 = 0 → tot f (ap y r q' L R) + f s = tot f (q, L, s, R) + f y := fun f hf => by
    rw [tot_ap f hf]; simp only [tot]; omega
  have t1 := T ci rfl
  have t2 := T ch rfl
  have t3 := T cf rfl
  have t4 := T cu rfl
  have t5 := T dig rfl
  obtain ⟨v1, v2⟩ := V_ap (q := q) (s := s) (y := y) (r := r) (q' := q') (L := L) (R := R)
  have b1 := V_lt (q, L, s, R)
  have b2 := V_lt (ap y r q' L R)
  have dg0 : vc q s y r q' ≤ 1 → dig y = dig s := by
    intro h
    rcases Nat.lt_or_ge (vc q s y r q') 1 with h | h'
    · exact (vc0 (Nat.lt_one_iff.1 h)).2.2.2.1
    · exact (vc1 (Nat.le_antisymm h h')).1
  simp only [rg, Prod.Lex.toLex_lt_toLex, ap_fst]
  rcases table_loc hM hc with h1 | ⟨h1, h⟩
  · exact .inl h1
  refine .inr ⟨h1, ?_⟩
  rcases h with ⟨h2, h3⟩ | ⟨h2, h⟩
  · left; simp only [h1, h2, ite_true]; omega
  refine .inr ⟨?_, ?_⟩
  · rw [h1]; split
    · next h0 => have := h2 h0; omega
    · rfl
  rcases h with h3 | ⟨h3, h⟩
  · exact .inl h3
  refine .inr ⟨h3, ?_⟩
  rcases h with h4 | ⟨h4, h⟩
  · left; omega
  refine .inr ⟨by omega, ?_⟩
  rcases h with h5 | ⟨h5, h⟩
  · left
    have := v1 h5
    have e : tot dig (ap y r q' L R) = tot dig (q, L, s, R) := by have := dg0 (by omega); omega
    unfold Wd; rw [e] at b2 ⊢; omega
  have e : tot dig (ap y r q' L R) = tot dig (q, L, s, R) := by have := dg0 (by omega); omega
  refine .inr ⟨by unfold Wd; rw [e, v2 h5], ?_⟩
  rcases h with h6 | ⟨h6, h⟩
  · exact .inl h6
  refine .inr ⟨h6, ?_⟩
  rcases h with ⟨h7, h8⟩ | ⟨h7, h⟩
  · left; simp only [h6, h7, ite_true]; omega
  refine .inr ⟨?_, ?_⟩
  · rw [h6]; split
    · next h0 => have := h7 h0; omega
    · rfl
  rcases h with h8 | ⟨h8, h⟩
  · exact .inl h8
  refine .inr ⟨h8, ?_⟩
  rcases h with ⟨h9, h10⟩ | ⟨h9, h⟩
  · left; simp only [h8, h9, ite_true]; omega
  refine .inr ⟨?_, ?_⟩
  · rw [h8]; split
    · next h0 => have := h9 h0; omega
    · rfl
  have bl : ∀ q s, bg q s ≤ 1 := fun q s => by unfold bg; split <;> omega
  rcases h with h10 | ⟨h10, h⟩
  · left; have := bl q' (ap y r q' L R).2.2.1; omega
  -- same state up to a group: the head moves towards the end of the half-tape
  have pr : r = true → 0 < s.val → 2 * R.tail.length + nz (hd R) < 2 * R.length + 1 := by
    intro _ _; cases R with
    | nil => simp [hd, nz]
    | cons a R => simp only [List.tail_cons, List.length_cons]; unfold nz; split <;> omega
  have pl : 2 * L.tail.length + nz (hd L) < 2 * L.length + 1 := by
    cases L with
    | nil => simp [hd, nz]
    | cons a R => simp only [List.tail_cons, List.length_cons]; unfold nz; split <;> omega
  have pl0 : L ≠ [] → 2 * L.tail.length + nz (hd L) < 2 * L.length := by
    intro hL; cases L with
    | nil => exact absurd rfl hL
    | cons a R => simp only [List.tail_cons, List.length_cons]; unfold nz; split <;> omega
  have n1 : s ≠ 0 → nz s = 1 := fun h => by simp [nz, h]
  have n0 : s ≠ 0 → 0 < s.val := fun h => Nat.pos_of_ne_zero fun e => h (Fin.ext e)
  rcases h with ⟨hq, hg, hs⟩ | ⟨hq0, h1, h2, h3⟩
  · have hqq : q' = q := by rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    subst hqq
    have lb : ∀ t, lf q' t = decide (bg q' t = 1) := by
      intro t; rcases hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [lf]
    cases r with
    | true =>
      simp only [ite_true] at hg
      have hs' : (q' = 4 → s ∈ [14, 15, 16]) ∧ (q' = 14 → s = 9) := by
        have tb : ∀ s : Fin 18, ((M 4 s).all fun z => !(z.2.1 && z.2.2 == 4) || decide (s ∈ [14, 15, 16])) ∧
            ((M 14 s).all fun z => !(z.2.1 && z.2.2 == 14) || decide (s = 9)) := by decide +kernel
        constructor
        · rintro rfl; have := (tb s).1; rw [hM] at this; simpa using this
        · rintro rfl; have := (tb s).2; rw [hM] at this; simpa using this
      have hb' : bg q' (hd R) = 0 := by
        unfold bg; rw [ite_eq_right]
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hb (.inl ⟨h1, .inr ⟨hs'.1 h1, h2⟩⟩)
        · exact hb (.inr ⟨h1, .inr ⟨hs'.2 h1, h2⟩⟩)
      refine .inr ⟨by simp only [ap, Bool.cond_true, hg, hb'], ?_⟩
      have := pr rfl (n0 hs)
      simp only [pos, ap, Bool.cond_true, lb, hg, hb', n1 hs]; simpa using this
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hg
      rcases Nat.lt_or_ge (bg q' (hd L)) 1 with hb' | hb'
      · left; simp only [ap, Bool.cond_false, hg]; omega
      · have hb' : bg q' (hd L) = 1 := by have := bl q' (hd L); omega
        refine .inr ⟨by simp only [ap, Bool.cond_false, hg, hb'], ?_⟩
        simp only [pos, ap, Bool.cond_false, lb, hg, hb', n1 hs]; simpa using pl
  · have b0 : ∀ t, bg q t = 0 ∧ bg q' t = 0 := by
      intro t; simp only [not_or] at hq0; constructor <;> simp [bg, hq0]
    refine .inr ⟨by rw [(b0 _).1, (b0 _).2, h10], ?_⟩
    cases r with
    | true =>
      have hs : s ≠ 0 := h3.resolve_right fun h => by subst h; simp [lf] at h1
      have := pr rfl (n0 hs)
      simp only [pos, ap, Bool.cond_true, h1, h2, Bool.not_true, n1 hs]; simpa using this
    | false =>
      simp only [pos, ap, Bool.cond_false, h1, h2, Bool.not_false, ite_true]
      by_cases hs : s = 0
      · have hq := h3.resolve_left (not_not.2 hs)
        have : L ≠ [] := fun e => hm ⟨hq, hs, e⟩
        have := pl0 this
        omega
      · rw [n1 hs]; exact pl
end M22x18
