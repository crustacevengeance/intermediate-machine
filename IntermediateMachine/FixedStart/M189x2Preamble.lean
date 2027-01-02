import IntermediateMachine.FixedStart.M189x2Table
/-! The 189-state machine: the preamble. -/
namespace IntermediateMachine.M189x2
open Blocks FixedStart

/-- the machine in `y` represents the preamble in `x` -/
def RelP (x : FC (Fin 6) (Fin 8)) (y : FC (Fin 189) (Fin 2)) : Prop :=
  ∃ side : Bool, entP x.q side = some y.q ∧ y.p = 4 * x.p + (posN 4 side : ℕ) ∧ ∀ j : ℤ, blk 4 y.T (4 * j) = encP (x.T j)

theorem simP {x x' y} (r : RelP x y) (h : fstep P x = some x') : ∃ t y', Reach (fstep N) t y y' ∧ RelP x' y' := by
  obtain ⟨side, he, hp, hd⟩ := r
  obtain ⟨yq, yp, yT⟩ := y
  obtain ⟨xq, xp, xT⟩ := x
  simp only at he hp hd
  subst hp
  have hsp := lrun_spec N 4 21 yq (posN 4 side) (4 * xp) yT (by unfold posN; split <;> omega)
  have hok := okP_all xq side (xT xp)
  rw [hd xp] at hsp
  unfold okP at hok
  rw [he] at hok
  cases hM : P xq (xT xp) with
  | none => simp [fstep, hM] at h
  | some v =>
    obtain ⟨yy, d, q'⟩ := v
    rw [hM] at hok
    simp only at hok
    generalize lrun N 4 21 yq (encP (xT xp)) (posN 4 side) = r at hsp hok
    cases r with
    | halt => simp at hok
    | stuck => simp at hok
    | exit d' w' z' =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨rfl, hw'⟩, hz'⟩ := hok
      obtain ⟨t, T', _, _, hr, hb, hout⟩ := hsp
      simp only [fstep, hM, Option.map_some, Option.some.injEq] at h
      subst h
      refine ⟨t, _, hr, !d', hz', ?_, fun j => ?_⟩
      · cases d' <;> simp [posN] <;> omega
      · simp only
        by_cases hj : j = xp
        · subst hj; rw [Function.update_self]; exact_mod_cast hb.trans hw'
        · rw [Function.update_of_ne hj, ← hd j]
          exact blk_congr fun i h1 h2 => hout i (by push_cast at h2 ⊢; omega)

theorem simP_reach {t x x'} (h : Reach (fstep P) t x x') : ∀ y, RelP x y → ∃ u y', Reach (fstep N) u y y' ∧ RelP x' y' := by
  induction h with
  | zero => exact fun y r => ⟨0, y, .zero, r⟩
  | succ s _ ih =>
    intro y r
    obtain ⟨u, y1, h1, r1⟩ := simP r s
    obtain ⟨u', y2, h2, r2⟩ := ih y1 r1
    exact ⟨_, y2, h1.trans h2, r2⟩

/-! ### The preamble, symbolically -/
def U (s : ℕ × ℕ × ℕ) (W : List (Fin 8)) : Cfg 6 7 :=
  cR 0 (List.replicate s.2.2 1 ++ (List.replicate s.2.1 2 ++ (4 :: (List.replicate s.1 3 ++ [5])))) W
/-- what one unit of input does to the pair, before the head moves on -/
def eat (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := if s.2.1 = 0 then (0, s.1 + 1, s.2.2 - 1) else (s.1 + 1, s.2.1 - 1, s.2.2)
def nxt (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := ((eat s).1, (eat s).2.1, (eat s).2.2 + 1)
def Good (s : ℕ × ℕ × ℕ) : Prop := s.1 ≤ s.2.2 ∧ 1 ≤ s.1 + s.2.1

theorem good_nxt {s} (h : Good s) : Good (nxt s) := by
  obtain ⟨m, n, c⟩ := s
  unfold Good nxt eat at *
  by_cases hn : n = 0 <;> simp only [hn, ite_true, ite_false] at * <;> constructor <;> omega

theorem eat_run {s} (hs : Good s) {x y : Fin 8} (hx : P 0 x = some (y, false, 1)) (W) :
    Rch P (U s (x :: W)) (U (eat s) (y :: W)) := by
  obtain ⟨m, n, c⟩ := s
  have h0 := rl (M := P) hx (List.replicate c 1 ++ (List.replicate n 2 ++ (4 :: (List.replicate m 3 ++ [5])))) W
  have h1 := sL (M := P) (q := 1) (x := 1) (y := 1) rfl (List.replicate n 2 ++ (4 :: (List.replicate m 3 ++ [5]))) c (y :: W)
  have h2 := sL (M := P) (q := 1) (x := 2) (y := 2) rfl (4 :: (List.replicate m 3 ++ [5])) n (List.replicate c 1 ++ y :: W)
  have h3 := lr (M := P) (q := 1) (x := 4) (y := 3) (q' := 2) rfl (List.replicate m 3 ++ [5]) (List.replicate n 2 ++ (List.replicate c 1 ++ y :: W))
  have h := Rch.trans ⟨_, h0.trans h1⟩ ⟨_, h2.trans h3⟩
  refine Rch.trans h ?_
  cases n with
  | succ n =>
    have h4 := rr (M := P) (q := 2) (x := 2) (y := 4) (q' := 0) rfl (3 :: (List.replicate m 3 ++ [5])) (List.replicate n 2 ++ (List.replicate c 1 ++ y :: W))
    have h5 := sR (M := P) (q := 0) (x := 2) (y := 2) rfl (List.replicate c 1 ++ y :: W) n (4 :: 3 :: (List.replicate m 3 ++ [5]))
    have h6 := sR (M := P) (q := 0) (x := 1) (y := 1) rfl (y :: W) c (List.replicate n 2 ++ 4 :: 3 :: (List.replicate m 3 ++ [5]))
    have := Rch.trans ⟨_, h4⟩ ⟨_, h5.trans h6⟩
    simpa [U, eat, List.replicate_succ] using this
  | zero =>
    have hc : ∃ c', c = c' + 1 := ⟨c - 1, by unfold Good at hs; simp only at hs; omega⟩
    obtain ⟨c, rfl⟩ := hc
    have h4 := rl (M := P) (q := 2) (x := 1) (y := 2) (q' := 3) rfl (3 :: (List.replicate m 3 ++ [5])) (List.replicate c 1 ++ y :: W)
    have h5 := sL (M := P) (q := 3) (x := 3) (y := 2) rfl [5] (m + 1) (2 :: (List.replicate c 1 ++ y :: W))
    have h6 := lr (M := P) (q := 3) (x := 5) (y := 5) (q' := 2) rfl [] (List.replicate (m + 1) 2 ++ 2 :: (List.replicate c 1 ++ y :: W))
    have h7 := rr (M := P) (q := 2) (x := 2) (y := 4) (q' := 0) rfl [5] (List.replicate m 2 ++ 2 :: (List.replicate c 1 ++ y :: W))
    have h8 := sR (M := P) (q := 0) (x := 2) (y := 2) rfl (List.replicate c 1 ++ y :: W) (m + 1) [4, 5]
    have h9 := sR (M := P) (q := 0) (x := 1) (y := 1) rfl (y :: W) c (List.replicate (m + 1) 2 ++ [4, 5])
    rw [← rep_cons] at h8
    simp only [List.replicate_succ, List.cons_append] at h5 h6
    have a := Rch.trans ⟨_, h4⟩ ⟨_, h5.trans h6⟩
    have b := Rch.trans ⟨_, h7⟩ ⟨_, h8.trans h9⟩
    simpa [U, eat, List.replicate_succ] using a.trans b

theorem pass_run (s : ℕ × ℕ × ℕ) (W) : Rch P (U s (1 :: W)) (U (s.1, s.2.1, s.2.2 + 1) W) := by
  have := rr (M := P) (q := 0) (x := 1) (y := 1) (q' := 0) rfl (List.replicate s.2.2 1 ++ (List.replicate s.2.1 2 ++ (4 :: (List.replicate s.1 3 ++ [5])))) W
  refine ⟨1, ?_⟩
  simpa [U, List.replicate_succ] using this

theorem good_iter : ∀ j s, Good s → Good (nxt^[j] s)
  | 0, _, h => h
  | j + 1, s, h => good_iter j _ (good_nxt h)

theorem units_run (W) : ∀ j s, Good s → Rch P (U s (List.replicate j 6 ++ W)) (U (nxt^[j] s) W)
  | 0, _, _ => ⟨0, .zero⟩
  | j + 1, s, h => by
    have h1 := (eat_run h (x := 6) (y := 1) rfl (List.replicate j 6 ++ W)).trans (pass_run _ _)
    exact h1.trans (units_run W j (nxt s) (good_nxt h))

theorem first_run (W) : Rch P (cR 4 [] (6 :: 6 :: 6 :: W)) (U (0, 1, 0) W) :=
  ⟨9, .succ rfl (.succ rfl (.succ rfl (.succ rfl (.succ rfl (.succ rfl (.succ rfl (.succ rfl (.succ rfl .zero))))))))⟩

/-- the last, incomplete, block of the input -/
def tl (r : ℕ) : List (Fin 8) := if r = 0 then [] else if r = 1 then [3] else if r = 2 then [4] else [7]
/-- the pair (and the number of `f`) reached on input `1^N` -/
def fin (N : ℕ) : ℕ × ℕ × ℕ := bif N % 4 == 0 then nxt^[N / 4 - 3] (0, 1, 0) else eat (nxt^[N / 4 - 3] (0, 1, 0))
def lastP (s : ℕ × ℕ × ℕ) : Cfg 6 7 :=
  cL 5 (List.replicate s.2.2 1 ++ (List.replicate s.2.1 2 ++ (4 :: (List.replicate s.1 3 ++ [5])))) [0]

theorem preamble (N : ℕ) (hN : 12 ≤ N) : Rch P (cR 4 [] (List.replicate (N / 4) 6 ++ tl (N % 4))) (lastP (fin N)) := by
  obtain ⟨j, hj⟩ : ∃ j, N / 4 = j + 3 := ⟨N / 4 - 3, by omega⟩
  have g0 : Good (0, 1, 0) := by unfold Good; simp
  have e : List.replicate (N / 4) (6 : Fin 8) ++ tl (N % 4) = 6 :: 6 :: 6 :: (List.replicate j 6 ++ tl (N % 4)) := by
    rw [hj]; simp [List.replicate_succ]
  rw [e]
  refine (first_run _).trans ((units_run _ j _ g0).trans ?_)
  have hf : N / 4 - 3 = j := by omega
  have stop : ∀ s, Rch P (U s [0]) (lastP s) := fun s => ⟨_, rl (M := P) (q := 0) (x := 0) (y := 0) (q' := 5) rfl _ []⟩
  unfold fin
  rw [hf]
  have hr : N % 4 < 4 := Nat.mod_lt _ (by omega)
  generalize N % 4 = r at hr ⊢
  interval_cases r
  · exact stop _
  · exact (eat_run (good_iter j _ g0) (x := 3) (y := 0) rfl []).trans (stop _)
  · exact (eat_run (good_iter j _ g0) (x := 4) (y := 0) rfl []).trans (stop _)
  · exact (eat_run (good_iter j _ g0) (x := 7) (y := 0) rfl []).trans (stop _)

/-! ### From the input `1^N` to the preamble, and from the preamble to the 16 x 12 machine -/
theorem cell_unary (q : Fin 189) (N : ℕ) (i : ℤ) :
    cell (cR (b := 1) q [] (List.replicate N 1)) i = if 0 ≤ i ∧ i < N then 1 else 0 := by
  by_cases h : 0 ≤ i
  · rw [cellR _ h]
    show ((List.replicate N (1 : Fin 2)).headD 0 :: (List.replicate N (1 : Fin 2)).tail).getD _ 0 = _
    rw [getD_tail, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    by_cases h' : i < N
    · rw [ite_eq_left (by omega), ite_eq_left ⟨h, h'⟩]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
  · rw [cellL _ (by omega), ite_eq_right (by omega)]
    obtain ⟨k, hk⟩ : ∃ k, (-i).toNat = k + 1 := ⟨(-i).toNat - 1, by omega⟩
    rw [hk]; simp [cR]

theorem cell_word (q : Fin 6) (K r : ℕ) (i : ℤ) :
    cell (cR (b := 7) q [] (List.replicate K 6 ++ tl r)) i =
      if 0 ≤ i ∧ i < K then 6 else if i = K then (tl r).headD 0 else 0 := by
  have ht : ∀ m, (tl r).getD (m + 1) 0 = 0 := fun m => by unfold tl; split_ifs <;> simp
  by_cases h : 0 ≤ i
  · rw [cellR _ h]
    show ((List.replicate K 6 ++ tl r).headD 0 :: (List.replicate K 6 ++ tl r).tail).getD _ 0 = _
    rw [getD_tail]
    by_cases h' : i < K
    · rw [ite_eq_left ⟨h, h'⟩, List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left (by omega)]; rfl
    · rw [ite_eq_right (by omega), List.getD_append_right _ _ _ _ (by simp; omega), List.length_replicate]
      by_cases h2 : i = K
      · rw [ite_eq_left h2, show i.toNat - K = 0 by omega]; cases tl r <;> rfl
      · rw [ite_eq_right h2, show i.toNat - K = (i.toNat - K - 1) + 1 by omega, ht]
  · rw [cellL _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    obtain ⟨k, hk⟩ : ∃ k, (-i).toNat = k + 1 := ⟨(-i).toNat - 1, by omega⟩
    rw [hk]; simp [cR]

theorem start_rel (N : ℕ) : RelP ⟨4, 0, cell (cR (a := 6) 4 [] (List.replicate (N / 4) 6 ++ tl (N % 4)))⟩
    ⟨q0, 0, cell (cR q0 [] (List.replicate N 1))⟩ := by
  refine ⟨false, rfl, by simp [posN], fun j => ?_⟩
  simp only
  rw [cell_word]
  have hb : blk 4 (cell (cR (b := 1) q0 [] (List.replicate N 1))) (4 * j) =
      [if 0 ≤ 4 * j ∧ 4 * j < N then 1 else 0, if 0 ≤ 4 * j + 1 ∧ 4 * j + 1 < N then 1 else 0,
       if 0 ≤ 4 * j + 2 ∧ 4 * j + 2 < N then 1 else 0, if 0 ≤ 4 * j + 3 ∧ 4 * j + 3 < N then 1 else 0] := by
    simp [blk, List.range_succ, cell_unary]
  rw [hb]
  have hr : N % 4 < 4 := Nat.mod_lt _ (by omega)
  have hN : N = 4 * (N / 4) + N % 4 := by omega
  generalize N / 4 = K at hN ⊢
  generalize N % 4 = r at hr hN ⊢
  subst hN
  by_cases h1 : 0 ≤ j ∧ j < K
  · rw [ite_eq_left h1, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]; rfl
  · rw [ite_eq_right h1]
    by_cases h2 : j = K
    · subst h2
      rw [ite_eq_left rfl]
      interval_cases r
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; rfl
    · rw [ite_eq_right h2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

/-- the symbol of the 16 x 12 machine coded by a block -/
def sig (s : Fin 8) : Fin 12 := M187x2.dec (encP s)

theorem getD_sig (l : List (Fin 8)) (m : ℕ) : (l.map sig).getD m 0 = sig (l.getD m 0) := by
  induction l generalizing m with
  | nil => simp; decide
  | cons x l ih => cases m with
    | zero => simp
    | succ m => simpa using ih m

theorem cell_last (s : ℕ × ℕ × ℕ) (i : ℤ) : cell (cfg16 s) i = sig (cell (lastP s) i) := by
  have e : cfg16 s = (14, (lastP s).2.1.map sig, sig (lastP s).2.2.1, (lastP s).2.2.2.map sig) := by
    have h : List.replicate s.2.2 (6 : Fin 12) ++ (List.replicate s.2.1 2 ++ (10 :: (List.replicate s.1 8 ++ [11]))) =
        List.map sig (List.replicate s.2.2 (1 : Fin 8) ++ (List.replicate s.2.1 2 ++ (4 :: (List.replicate s.1 3 ++ [5])))) := by
      simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil]; rfl
    unfold cfg16 lastP cL
    rw [h]
    simp only
    generalize List.replicate s.2.2 (1 : Fin 8) ++ (List.replicate s.2.1 2 ++ (4 :: (List.replicate s.1 3 ++ [5]))) = l
    cases l <;> rfl
  rw [e]
  unfold cell
  split_ifs
  · exact getD_sig (_ :: _) _
  · exact getD_sig (_ :: _) _

end IntermediateMachine.M189x2
