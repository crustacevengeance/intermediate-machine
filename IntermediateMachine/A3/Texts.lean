import IntermediateMachine.A3.Compiler
import IntermediateMachine.A3.Primrec
/-! Writing terms in binary, reading them back (with padding), and terms `bin y` of length `O(log y)`. -/
namespace A3
open PoC StateTransition Relation

/-- appends the text of `t` to the binary digits of `x` -/
def put (x : ℕ) : Tm → ℕ
  | .S => 4 * x
  | .K => 4 * x + 1
  | .app a b => put (put (2 * x + 1) a) b
  | .num _ => x
/-- length of the text -/
def lb : Tm → ℕ
  | .S | .K => 2
  | .app a b => lb a + lb b + 1
  | .num _ => 0
/-- term without native numeral (so it can be written) -/
def NoNum : Tm → Prop
  | .S | .K => True
  | .app a b => NoNum a ∧ NoNum b
  | .num _ => False

theorem put_eq (t : Tm) : ∀ x, put x t = x * 2 ^ lb t + put 0 t ∧ put 0 t < 2 ^ lb t := by
  induction t with
  | S => intro x; simp only [put, lb]; omega
  | K => intro x; simp only [put, lb]; omega
  | num j => intro x; simp [put, lb]
  | app a b ha hb =>
    intro x
    have h1 := (ha (2 * x + 1)).1
    have h2 := ha 1
    have h3 := (hb (put (2 * x + 1) a)).1
    have h4 := hb (put 1 a)
    simp only [put, lb, mul_zero, zero_add]
    rw [h3, h1, h4.1, h2.1, pow_succ, pow_add]
    constructor
    · ring
    · nlinarith [h2.2, h4.2, Nat.one_le_two_pow (n := lb a), Nat.one_le_two_pow (n := lb b)]

theorem bit_val (a n r : ℕ) (h : r < 2 ^ n) : (a * 2 ^ n + r).testBit n = decide (a % 2 = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt h, add_zero]

theorem read_put (t : Tm) (hp : NoNum t) : ∀ z x r r', r' < 2 ^ r → z = put x t * 2 ^ r + r' →
    readF z (lb t + r) (lb t + r) = (t, r) := by
  induction t with
  | num j => exact hp.elim
  | S =>
    intro z x r r' hr hz
    have e1 : z.testBit (r + 1) = false := by
      have := bit_val (2 * x) (r + 1) r' (by rw [pow_succ]; omega)
      rw [hz, show put x .S * 2 ^ r + r' = 2 * x * 2 ^ (r + 1) + r' by simp only [put]; ring, this]; simp
    have e2 : z.testBit r = false := by
      rw [hz, bit_val _ _ _ hr, decide_eq_false_iff_not, show put x .S = 4 * x from rfl]; omega
    rw [show lb .S + r = (r + 1) + 1 by simp only [lb]; omega, readF_succ, e1]
    simp [e2]
  | K =>
    intro z x r r' hr hz
    have e1 : z.testBit (r + 1) = false := by
      have := bit_val (2 * x) (r + 1) (2 ^ r + r') (by rw [pow_succ]; omega)
      rw [hz, show put x .K * 2 ^ r + r' = 2 * x * 2 ^ (r + 1) + (2 ^ r + r') by simp only [put]; ring, this]; simp
    have e2 : z.testBit r = true := by
      rw [hz, bit_val _ _ _ hr, decide_eq_true_eq, show put x .K = 4 * x + 1 from rfl]; omega
    rw [show lb .K + r = (r + 1) + 1 by simp only [lb]; omega, readF_succ, e1]
    simp [e2]
  | app a b ha hb =>
    intro z x r r' hr hz
    have h1 := put_eq a (2 * x + 1)
    have h2 := put_eq b (put (2 * x + 1) a)
    have hr2 : put 0 b * 2 ^ r + r' < 2 ^ (lb b + r) := by
      rw [pow_add]; nlinarith [h2.2]
    have hz2 : z = put (2 * x + 1) a * 2 ^ (lb b + r) + (put 0 b * 2 ^ r + r') := by
      rw [hz]; simp only [put]; rw [h2.1, pow_add]; ring
    have hr3 : put 0 a * 2 ^ (lb b + r) + (put 0 b * 2 ^ r + r') < 2 ^ (lb a + (lb b + r)) := by
      rw [pow_add 2 (lb a)]; nlinarith [h1.2]
    have hz3 : z = (2 * x + 1) * 2 ^ (lb a + (lb b + r)) + (put 0 a * 2 ^ (lb b + r) + (put 0 b * 2 ^ r + r')) := by
      rw [hz2, h1.1, pow_add 2 (lb a)]; ring
    have e : z.testBit (lb a + (lb b + r)) = true := by
      rw [hz3, bit_val _ _ _ hr3, decide_eq_true_eq]; omega
    have ia := ha hp.1 z (2 * x + 1) (lb b + r) _ hr2 hz2
    have ib := hb hp.2 z (put (2 * x + 1) a) r r' hr hz
    rw [show lb (.app a b) + r = lb a + (lb b + r) + 1 by simp only [lb]; omega, readF_succ, e, ia, ib]
    rfl

theorem lg_eq {x k : ℕ} (h1 : 2 ^ k ≤ x) (h2 : x < 2 ^ (k + 1)) : lg x = k := by
  have h0 : 0 < x := lt_of_lt_of_le (by positivity) h1
  have a := Rows.lg_lt h0 h2
  have b := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 (h1.trans_lt (lg_spec h0).2)
  omega

theorem lg_put (t : Tm) (r r' : ℕ) (hr : r' < 2 ^ r) : lg (put 1 t * 2 ^ r + r') = lb t + r := by
  have h := put_eq t 1
  have p : 0 < 2 ^ r := by positivity
  apply lg_eq
  · rw [h.1, pow_add]; nlinarith
  · rw [h.1, pow_succ, pow_add]; nlinarith [h.2]

/-- The machine reads back the term that was written, whatever the padding. -/
theorem read_text {t : Tm} (hp : NoNum t) {r r' : ℕ} (hr : r' < 2 ^ r) : read (put 1 t * 2 ^ r + r') = t := by
  unfold read
  rw [lg_put t r r' hr, read_put t hp _ 1 r r' hr rfl]

theorem one_le_put (t : Tm) : 1 ≤ put 1 t := by
  have := (put_eq t 1).1
  have p : 0 < 2 ^ lb t := by positivity
  omega

/-! ### Numbers in binary -/
def E0 : Tm := DL ⬝ DL
def E1 : Tm := .S ⬝ (.K ⬝ SC) ⬝ (DL ⬝ DL)
def E (y : ℕ) : Tm := if y % 2 = 0 then E0 else E1
/-- `y` written with the operations `2n` and `2n + 1` -/
def bin (y : ℕ) : Tm := if y = 0 then .K else E y ⬝ bin (y / 2)
decreasing_by omega

theorem bin_zero : bin 0 = .K := by rw [bin]; simp
theorem bin_pos {y : ℕ} (h : y ≠ 0) : bin y = E y ⬝ bin (y / 2) := by rw [bin]; simp [h]

theorem rep_bin (y : ℕ) : RepN y (bin y) := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    by_cases h : y = 0
    · subst h; rw [bin_zero]; exact repN_zero
    · rw [bin_pos h]
      have hy := ih (y / 2) (by omega)
      have hd : RepN (2 * (y / 2)) (DL ⬝ DL ⬝ bin (y / 2)) := rep_double _ hy .rfl fun s => by sk
      unfold E
      split
      · rw [show 2 * (y / 2) = y by omega] at hd
        exact hd
      · have : RepN (2 * (y / 2) + 1) (E1 ⬝ bin (y / 2)) := by
          refine repN_succ (N := ?N0) ?h ?r
          case h => intro s; unfold E1; sk
          exact hd
        rwa [show 2 * (y / 2) + 1 = y by omega] at this

theorem noNum_bin (y : ℕ) : NoNum (bin y) := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    by_cases h : y = 0
    · subst h; rw [bin_zero]; trivial
    · rw [bin_pos h]
      refine ⟨?_, ih _ (by omega)⟩
      unfold E; split <;> simp [E0, E1, DL, SC, I, NoNum]

theorem lb_bin : ∀ k y, y < 2 ^ k → lb (bin y) ≤ (lb E0 + lb E1 + 1) * k + 2 := by
  intro k
  induction k with
  | zero => intro y h; obtain rfl : y = 0 := by simpa using h
            rw [bin_zero]; simp [lb]
  | succ k ih =>
    intro y h
    by_cases h0 : y = 0
    · subst h0; rw [bin_zero]; simp [lb]
    · rw [bin_pos h0]
      have := ih (y / 2) (by rw [pow_succ] at h; omega)
      have h2 : lb (E y) ≤ lb E0 + lb E1 := by unfold E; split <;> omega
      simp only [lb]; rw [mul_add]; omega

/-- (length, text) of `bin y` -/
def tb (y : ℕ) : ℕ × ℕ := (lb (bin y), put 0 (bin y))

theorem tb_prim : Primrec tb := by
  have h : Primrec₂ fun (_ : Unit) y => tb y := by
    refine Primrec.nat_strong_rec _ (g := fun _ l => some (
      if l.length = 0 then (2, 1) else
        ((if l.length % 2 = 0 then lb E0 else lb E1) + (l.getD (l.length / 2) (0, 0)).1 + 1,
         (if l.length % 2 = 0 then put 1 E0 else put 1 E1) * 2 ^ (l.getD (l.length / 2) (0, 0)).1
          + (l.getD (l.length / 2) (0, 0)).2))) ?_ ?_
    · have l : Primrec fun p : Unit × List (ℕ × ℕ) => p.2 := Primrec.snd
      have n := Primrec.list_length.comp l
      have g := (Primrec.list_getD ((0, 0) : ℕ × ℕ)).comp l (Primrec.nat_div.comp n (Primrec.const 2))
      have e : ∀ a b : ℕ, Primrec fun p : Unit × List (ℕ × ℕ) => if p.2.length % 2 = 0 then a else b := fun a b =>
        Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp n (Primrec.const 2)) (Primrec.const 0))
          (Primrec.const a) (Primrec.const b)
      exact (Primrec.option_some.comp (Primrec.ite (Primrec.eq.comp n (Primrec.const 0)) (Primrec.const _)
        ((Primrec.succ.comp (Primrec.nat_add.comp (e _ _) (Primrec.fst.comp g))).pair
          (Primrec.nat_add.comp (Primrec.nat_mul.comp (e _ _) ((prim_pow 2).comp (Primrec.fst.comp g)))
            (Primrec.snd.comp g))))).to₂
    · intro _ y
      simp only [List.length_map, List.length_range]
      by_cases h : y = 0
      · subst h; simp [tb, bin_zero, lb, put]
      · have g : ((List.range y).map tb).getD (y / 2) (0, 0) = tb (y / 2) := by
          simp [List.getD, show y / 2 < y by omega]
        rw [g, ite_eq_right h]
        simp only [tb, bin_pos h, lb, put, mul_zero, zero_add]
        rw [(put_eq (bin (y / 2)) (put 1 (E y))).1]
        unfold E; split <;> rfl
  exact h.comp (Primrec.const ()) Primrec.id

theorem put_bin_prim {f : ℕ → ℕ} (hf : Primrec f) : Primrec fun y => put (f y) (bin y) := by
  refine (Primrec.nat_add.comp (Primrec.nat_mul.comp hf ((prim_pow 2).comp (Primrec.fst.comp tb_prim)))
    (Primrec.snd.comp tb_prim)).of_eq fun y => ?_
  exact ((put_eq (bin y) (f y)).1).symm
theorem put_const_prim (t : Tm) {f : ℕ → ℕ} (hf : Primrec f) : Primrec fun y => put (f y) t := by
  refine (Primrec.nat_add.comp (Primrec.nat_mul.comp hf (Primrec.const (2 ^ lb t))) (Primrec.const (put 0 t))).of_eq
    fun y => ?_
  exact ((put_eq t (f y)).1).symm
end A3
