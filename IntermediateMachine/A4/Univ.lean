import IntermediateMachine.A4.Digits
import IntermediateMachine.Statement
/-! Texts of trees, the primitive recursive map `y ↦` (text of a tree that decides `R (y, ·)`), its depth, and universality. -/
namespace A4
open Rows PoC Relation StateTransition

/-! ### Texts -/
/-- length of the text -/
def Tree.len : Tree → ℕ
  | .X => 1
  | .app t u => t.len + u.len + 1
/-- appends the text of a tree to the binary digits of `x` -/
def Tree.put : ℕ → Tree → ℕ
  | x, .X => 2 * x
  | x, .app t u => u.put (t.put (2 * x + 1))

theorem put_eq (t : Tree) : ∀ x, t.put x = x * 2 ^ t.len + t.put 0 ∧ t.put 0 < 2 ^ t.len := by
  induction t with
  | X => intro x; simp only [Tree.put, Tree.len]; omega
  | app a b ha hb =>
    intro x
    have h1 := (ha (2 * x + 1)).1
    have h2 := ha 1
    have h3 := (hb (a.put (2 * x + 1))).1
    have h4 := hb (a.put 1)
    simp only [Tree.put, Tree.len, mul_zero, zero_add]
    rw [h3, h1, h4.1, h2.1, pow_succ, pow_add]
    constructor
    · ring
    · nlinarith [h2.2, h4.2, Nat.one_le_two_pow (n := a.len), Nat.one_le_two_pow (n := b.len)]

theorem read_put (t : Tree) : ∀ z x r r', r' < 2 ^ r → z = t.put x * 2 ^ r + r' →
    readF z (t.len + r) (t.len + r) = (t, r + 1) := by
  induction t with
  | X =>
    intro z x r r' hr hz
    have e1 : z.testBit r = false := by
      rw [hz, A3.bit_val _ _ _ hr, decide_eq_false_iff_not, show Tree.X.put x = 2 * x from rfl]; omega
    rw [show Tree.X.len + r = r + 1 by simp only [Tree.len]; omega, readF_succ, e1]
    simp
  | app a b ha hb =>
    intro z x r r' hr hz
    have h1 := put_eq a (2 * x + 1)
    have h2 := put_eq b (a.put (2 * x + 1))
    have hr2 : b.put 0 * 2 ^ r + r' < 2 ^ (b.len + r) := by
      rw [pow_add]; nlinarith [h2.2]
    have hz2 : z = a.put (2 * x + 1) * 2 ^ (b.len + r) + (b.put 0 * 2 ^ r + r') := by
      rw [hz]; simp only [Tree.put]; rw [h2.1, pow_add]; ring
    have hr3 : a.put 0 * 2 ^ (b.len + r) + (b.put 0 * 2 ^ r + r') < 2 ^ (a.len + (b.len + r)) := by
      rw [pow_add 2 a.len]; nlinarith [h1.2]
    have hz3 : z = (2 * x + 1) * 2 ^ (a.len + (b.len + r)) + (a.put 0 * 2 ^ (b.len + r) + (b.put 0 * 2 ^ r + r')) := by
      rw [hz2, h1.1, pow_add 2 a.len]; ring
    have e : z.testBit (a.len + (b.len + r)) = true := by
      rw [hz3, A3.bit_val _ _ _ hr3, decide_eq_true_eq]; omega
    have ia := ha z (2 * x + 1) (b.len + r) _ hr2 hz2
    have ib := hb z (a.put (2 * x + 1)) r r' hr hz
    rw [show (Tree.app a b).len + r = a.len + (b.len + r) + 1 by simp only [Tree.len]; omega, readF_succ, e, ia]
    simp only [ite_true, Nat.add_sub_cancel, ib]

theorem lg_put (t : Tree) : lg (t.put 1) = t.len := by
  have h := put_eq t 1
  apply A3.lg_eq
  · rw [h.1]; omega
  · rw [h.1, pow_succ]; omega
/-- The machine reads back the tree that was written. -/
theorem read_text (t : Tree) : Ok (t.put 1) ∧ tree (t.put 1) = t := by
  have h := read_put t (t.put 1) 1 0 0 (by norm_num) (by simp)
  simp only [Nat.add_zero, Nat.zero_add] at h
  unfold Ok tree; rw [lg_put, h]; exact ⟨rfl, rfl⟩
theorem len_lt (t : Tree) : t.len < 2 ^ t.depth := by
  induction t with
  | X => simp [Tree.len, Tree.depth]
  | app a b ha hb =>
    have h1 : 2 ^ a.depth ≤ 2 ^ max a.depth b.depth := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h2 : 2 ^ b.depth ≤ 2 ^ max a.depth b.depth := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    simp only [Tree.len, Tree.depth, pow_succ]; omega
theorem put_lt {t : Tree} {d : ℕ} (h : t.depth ≤ d) : t.put 1 < 2 ^ 2 ^ d := by
  have h1 := put_eq t 1
  have h2 := len_lt t
  have h3 : 2 ^ t.depth ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) h
  have h4 : 2 ^ (t.len + 1) ≤ 2 ^ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [h1.1]; rw [pow_succ] at h4; omega

/-! ### Codes: (length, text) -/
def code (t : Tree) : ℕ × ℕ := (t.len, t.put 0)
def apC (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 + b.1 + 1, (2 ^ a.1 + a.2) * 2 ^ b.1 + b.2)
theorem code_app (a b : Tree) : code (a ◇ b) = apC (code a) (code b) := by
  simp only [code, apC, Tree.len, Tree.put, Prod.mk.injEq, true_and, mul_zero, zero_add]
  rw [(put_eq b _).1, (put_eq a 1).1, Nat.one_mul]
theorem apC_prim : Primrec₂ apC := by
  have a := Primrec.fst (α := ℕ × ℕ) (β := ℕ × ℕ)
  have b := Primrec.snd (α := ℕ × ℕ) (β := ℕ × ℕ)
  have a1 := Primrec.fst.comp a
  have b1 := Primrec.fst.comp b
  exact (Primrec.succ.comp (Primrec.nat_add.comp a1 b1)).pair (Primrec.nat_add.comp (Primrec.nat_mul.comp
    (Primrec.nat_add.comp ((prim_pow 2).comp a1) (Primrec.snd.comp a)) ((prim_pow 2).comp b1)) (Primrec.snd.comp b))
/-- code of the translation of `cp F G` -/
def cpC (a b : ℕ × ℕ) : ℕ × ℕ := apC (apC (code nT) (apC (code kT) a)) b
theorem cpC_prim : Primrec₂ cpC :=
  apC_prim.comp (apC_prim.comp (Primrec.const _) (apC_prim.comp (Primrec.const _) Primrec.fst)) Primrec.snd

def dig (y : ℕ) : ℕ × ℕ := if y % 2 = 0 then code (tr A3.E0) else code (tr A3.E1)
/-- the codes of `blk k (y / 2^(i * 2^k))`, for `i < M` (correct for the first values of `i`) -/
def tab (y M : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => (List.range M).map fun i => dig (y / 2 ^ i)
  | k + 1 => (List.range M).map fun i => cpC ((tab y M k).getD (2 * i) (0, 0)) ((tab y M k).getD (2 * i + 1) (0, 0))
theorem tab_get (y M : ℕ) : ∀ k i, (i + 1) * 2 ^ k ≤ M →
    (tab y M k).getD i (0, 0) = code (tr (A3.blk k (y / 2 ^ (i * 2 ^ k)))) := by
  intro k
  induction k with
  | zero =>
    intro i h
    have hi : i < M := by omega
    simp only [tab, List.getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some, A3.blk, pow_zero, mul_one]
    unfold dig A3.E; split <;> rfl
  | succ k ih =>
    intro i h
    rw [pow_succ] at h
    have p : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hi : i < M := by nlinarith
    simp only [tab, List.getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
    have h1 := ih (2 * i) (by nlinarith)
    have h2 := ih (2 * i + 1) (by nlinarith)
    simp only [List.getD] at h1 h2
    rw [h1, h2]
    simp only [A3.blk, A3.cp, tr, code_app, cpC]
    rw [Nat.div_div_eq_div_mul, ← pow_add, show 2 * i * 2 ^ k = i * 2 ^ (k + 1) by rw [pow_succ]; ring,
      show i * 2 ^ (k + 1) + 2 ^ k = (2 * i + 1) * 2 ^ k by rw [pow_succ]; ring]
theorem rows_prim : Primrec fun p : (ℕ × ℕ) × ℕ => tab p.1.1 p.1.2 p.2 := by
  have base : Primrec fun p : ℕ × ℕ => (List.range p.2).map fun i => dig (p.1 / 2 ^ i) := by
    refine Primrec.list_map (Primrec.list_range.comp Primrec.snd) ?_
    exact (Primrec.ite (p_mod 2 0 (Primrec.nat_div.comp (Primrec.fst.comp Primrec.fst) ((prim_pow 2).comp Primrec.snd)))
      (Primrec.const _) (Primrec.const _)).to₂
  have step : Primrec₂ fun (p : ℕ × ℕ) (q : ℕ × List (ℕ × ℕ)) =>
      (List.range p.2).map fun i => cpC (q.2.getD (2 * i) (0, 0)) (q.2.getD (2 * i + 1) (0, 0)) := by
    refine Primrec.list_map (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst)) ?_
    have l : Primrec fun a : ((ℕ × ℕ) × ℕ × List (ℕ × ℕ)) × ℕ => a.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    exact (cpC_prim.comp ((Primrec.list_getD (0, 0)).comp l (p_ma 2 0 Primrec.snd))
      ((Primrec.list_getD (0, 0)).comp l (p_ma 2 1 Primrec.snd))).to₂
  have h : Primrec₂ fun (p : ℕ × ℕ) k => tab p.1 p.2 k := (Primrec.nat_rec base step).of_eq fun p k => by
    induction k with
    | zero => rfl
    | succ k ih => simp only [tab] at *; rw [← ih]
  exact h

/-! ### The programs -/
/-- number of doublings: `y < 2^(2^(kk y))` -/
def kk (y : ℕ) : ℕ := lg (lg y + 1) + 1
theorem kk_spec (y : ℕ) : y < 2 ^ 2 ^ kk y := by
  have h1 := (lg_spec (show 0 < lg y + 1 by omega)).2
  have h2 : 2 ^ (lg y + 1) ≤ 2 ^ 2 ^ kk y := Nat.pow_le_pow_right (by norm_num) (le_of_lt h1)
  rcases Nat.eq_zero_or_pos y with rfl | h
  · positivity
  · exact (lg_spec h).2.trans_le h2
def pg4 (c : Turing.ToPartrec.Code) (y : ℕ) : Tree := prT (tr (A3.prog4 c (kk y) y))

theorem pg4_prim (c) : Primrec fun y => (pg4 c y).put 1 := by
  have hk : Primrec kk := Primrec.succ.comp (lg_prim.comp (Primrec.succ.comp lg_prim))
  have hb : Primrec fun y => code (tr (A3.blk (kk y) y)) := by
    have := (Primrec.list_getD ((0, 0) : ℕ × ℕ)).comp (rows_prim.comp ((Primrec.id.pair ((prim_pow 2).comp hk)).pair hk))
      (Primrec.const 0)
    refine this.of_eq fun y => ?_
    have h := tab_get y (2 ^ kk y) (kk y) 0 (by omega)
    simpa using h
  have hp : Primrec fun y => code (pg4 c y) := by
    have k : ∀ t : Tree, Primrec fun _ : ℕ => code t := fun t => Primrec.const _
    have h1 := apC_prim.comp (k (tr (A3.MA (A3.cmp c)))) (apC_prim.comp hb (k (tr .K)))
    have h2 := apC_prim.comp (apC_prim.comp (k sT) (apC_prim.comp (apC_prim.comp (k sT)
      (apC_prim.comp (apC_prim.comp (k sT) (apC_prim.comp (k kT) h1)) (k (wT ◇ wT)))) (k (kT ◇ kT)))) (k (kT ◇ kT))
    refine h2.of_eq fun y => ?_
    simp only [pg4, prT, A3.prog4, tr, code_app]
  refine (Primrec.nat_add.comp ((prim_pow 2).comp (Primrec.fst.comp hp)) (Primrec.snd.comp hp)).of_eq fun y => ?_
  rw [(put_eq _ 1).1, Nat.one_mul]; rfl

theorem pg4_halts (c y j) : H (.ap (pg4 c y).tm (N j) []) ↔ (c.eval [j, y]).Dom := by
  obtain ⟨v, h1, h2⟩ := conv j
  rw [pg4, H_go (prT_run _ h1)]
  obtain ⟨h3, h4⟩ := A3.prog4_run c (kk_spec y) j (A3.repS_num j)
  rw [← h3]
  refine sim_run (st := (A3.prog4 c (kk y) y, [.num j])) (q := [.K, .K]) (by simp) ?_ (fun h => h4 (h3.1 h)) (fun c => kk_halts)
  exact ⟨_, .num j, _, _, _, rfl, tr_rep (A3.noNum_prog4 c _ y), h2, kk_rep _, rfl⟩

theorem depth_blk : ∃ e, ∀ k y, (tr (A3.blk k y)).depth ≤ e + 3 * k := by
  refine ⟨max (max (tr A3.E0).depth (tr A3.E1).depth) (max nT.depth kT.depth), fun k => ?_⟩
  induction k with
  | zero => intro y; unfold A3.blk A3.E; split <;> simp
  | succ k ih =>
    intro y
    have h1 := ih y
    have h2 := ih (y / 2 ^ 2 ^ k)
    simp only [A3.blk, A3.cp, tr, Tree.depth]
    generalize max (tr A3.E0).depth (tr A3.E1).depth = p at *
    omega
theorem depth_pg4 (c) : ∃ e, ∀ y, (pg4 c y).depth ≤ e + 3 * kk y := by
  obtain ⟨e, h⟩ := depth_blk
  refine ⟨e + (tr (A3.MA (A3.cmp c))).depth + sT.depth + kT.depth + (wT ◇ wT).depth + 10, fun y => ?_⟩
  have h1 := h (kk y) y
  simp only [pg4, prT, A3.prog4, tr]
  generalize wT ◇ wT = w
  generalize tr (A3.MA (A3.cmp c)) = m
  simp only [Tree.depth]; omega

theorem log_small (e : ℕ) : ∃ N, ∀ j ≥ N, e + 3 * (lg (4 * j + 1) + 1) ≤ j := by
  refine ⟨e + 3 * (e + 30), fun j hj => ?_⟩
  set a := lg (4 * j + 1) with ha
  have h1 : 2 ^ a ≤ 4 * j + 1 := (lg_spec (by omega)).1
  by_contra h
  have h2 := A3.Rows.sq_le_two_pow a (by omega)
  have h3 : 4 * j + 1 ≤ 4 * e + 12 * a + 12 := by omega
  have h4 : e + 29 ≤ a := by omega
  nlinarith

theorem universal : Univ mach := by
  intro W hW
  obtain ⟨c, hc⟩ := A3.code_re hW
  obtain ⟨e, he⟩ := depth_pg4 c
  obtain ⟨n0, h0⟩ := log_small e
  refine ⟨fun y => (pg4 c y).put 1, n0, pg4_prim c, fun y j => ?_, fun n y hn hy => ?_⟩
  · obtain ⟨h1, h2⟩ := read_text (pg4 c y)
    simp only [mach_h, h1, h2, true_and]
    exact (pg4_halts c y j).trans (hc y j)
  · obtain ⟨h1, h2⟩ := read_text (pg4 c y)
    have h3 : (pg4 c y).depth ≤ lg n := by
      refine (he y).trans (le_trans ?_ (h0 _ hn))
      have h4 : lg y + 1 ≤ 4 * lg n + 1 := by
        rcases Nat.eq_zero_or_pos y with rfl | h
        · simp [lg]
        · have := A3.Rows.lg_lt h hy; omega
      have h5 : lg (lg y + 1) ≤ lg (4 * lg n + 1) := by
        have a := (lg_spec (show 0 < lg y + 1 by omega)).1
        have b := (lg_spec (show 0 < 4 * lg n + 1 by omega)).2
        have := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1 ((a.trans h4).trans_lt b)
        omega
      unfold kk; omega
    exact ⟨put_lt h3, (mach_w _ _).2 ⟨h1, h2 ▸ h3⟩⟩

/-- `A₄` is c.e., not computable, and does not compute the halting problem. -/
theorem A₄_intermediate : IntermediateMachine.Intermediate A₄ := Rows.degree ok universal
end A4
