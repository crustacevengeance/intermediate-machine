import IntermediateMachine.A4.Trees
/-! Numbers written as balanced compositions of the operations `2n` and `2n+1`: terms of depth `O(log log y)`. -/
namespace A3
open StateTransition Relation

/-- `X` = `F` applied to a number `n` is the number `n * m + a` -/
def Op (m a : ℕ) (F : Tm) : Prop := ∀ n X N, RepN n N → (∀ s, R (X, s) (F, N :: s)) → RepN (n * m + a) X
/-- composition `\n. F (G n)` -/
def cp (F G : Tm) : Tm := .S ⬝ (.K ⬝ F) ⬝ G

theorem op_digit (y : ℕ) : Op 2 (y % 2) (E y) := by
  intro n X N hN h
  have hd : ∀ {X}, (∀ s, R (X, s) (DL ⬝ DL, N :: s)) → RepN (2 * n) X := fun h =>
    rep_double _ hN .rfl fun s => r_trans (h s) (by sk)
  unfold E at h
  split at h
  · rename_i h0; rw [h0, Nat.mul_comm]; exact hd h
  · rename_i h0
    rw [show y % 2 = 1 by omega, Nat.mul_comm]
    refine repN_succ (N := DL ⬝ DL ⬝ N) (fun s => r_trans (h s) ?_) (hd fun s => r_app r_refl)
    unfold E1; sk
theorem op_comp {m a m' a' F G} (hF : Op m a F) (hG : Op m' a' G) : Op (m' * m) (a' * m + a) (cp F G) := by
  intro n X N hN h
  have h1 := hF _ X (G ⬝ N) (hG n (G ⬝ N) N hN fun s => by sk) fun s => r_trans (h s) (by unfold cp; sk)
  rwa [show n * (m' * m) + (a' * m + a) = (n * m' + a') * m + a by ring]

/-- the operations for the last `2^k` binary digits of `y` -/
def blk : ℕ → ℕ → Tm
  | 0, y => E y
  | k + 1, y => cp (blk k y) (blk k (y / 2 ^ 2 ^ k))
theorem op_blk : ∀ k y, Op (2 ^ 2 ^ k) (y % 2 ^ 2 ^ k) (blk k y)
  | 0, y => op_digit y
  | k + 1, y => by
    have h := op_comp (op_blk k y) (op_blk k (y / 2 ^ 2 ^ k))
    have e : 2 ^ 2 ^ (k + 1) = 2 ^ 2 ^ k * 2 ^ 2 ^ k := by rw [← pow_add]; congr 1; rw [pow_succ]; ring
    rw [e, Nat.mod_mul, Nat.add_comm (y % _), Nat.mul_comm (2 ^ 2 ^ k) (_ % _)]
    exact h
theorem rep_blk {k y} (h : y < 2 ^ 2 ^ k) : RepN y (blk k y ⬝ .K) := by
  have := op_blk k y 0 (blk k y ⬝ .K) .K repN_zero fun s => by sk
  rwa [Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt h] at this
theorem noNum_blk : ∀ k y, NoNum (blk k y)
  | 0, y => by unfold blk E; split <;> simp [E0, E1, DL, SC, I, NoNum]
  | k + 1, y => ⟨⟨trivial, trivial, noNum_blk k _⟩, noNum_blk k _⟩

/-- the program: on `s_j`, it runs the code `c` on `[j, y]` -/
def prog4 (c : Turing.ToPartrec.Code) (k y : ℕ) : Tm := MA (cmp c) ⬝ (blk k y ⬝ .K)
theorem prog4_run (c) {k y : ℕ} (hy : y < 2 ^ 2 ^ k) (j : ℕ) {N} (hN : RepS j N) :
    ((eval nu (prog4 c k y, [N])).Dom ↔ (c.eval [j, y]).Dom) ∧
    ((c.eval [j, y]).Dom → R (prog4 c k y, [N]) (.K, [])) := by
  have hQ := rep_blk hy
  unfold prog4
  generalize blk k y ⬝ .K = Q at hQ ⊢
  have key : ∃ L, RepL [j, y] L ∧ R (MA (cmp c) ⬝ Q, [N]) (cmp c, [.K ⬝ .K, L]) := by
    refine ⟨?L, ?h, ?r⟩
    case r => unfold MA; sk
    refine repL_cons (N := ?N1) (V := ?V1) ?e1 ?f1 ?g1
    case e1 => intro s; sk
    · exact rep_conv j hN .rfl fun s => by sk
    · refine repL_cons (N := ?N2) (V := ?V2) ?e2 ?f2 ?g2
      case e2 => intro s; sk
      · exact hQ.le fun s => by sk
      · exact repL_nil.le fun s => by sk
  obtain ⟨L, h1, h2⟩ := key
  obtain ⟨h3, h4⟩ := Final.cmp_dom c h1
  exact ⟨by rw [reaches_eval h2, h3], fun h => h2.trans (h4 h)⟩
theorem noNum_prog4 (c k y) : NoNum (prog4 c k y) :=
  ⟨by have := noNum_cmp c; simp_all [MA, GA, CN, I, NoNum], noNum_blk k y, trivial⟩
end A3
