import IntermediateMachine.FixedStart.M189x2Preamble
/-! The 189-state machine: the theorem. -/
namespace IntermediateMachine.M189x2
open Blocks FixedStart

/-- On input `1^N` the machine does what the 16 x 12 machine does from an explicit configuration. -/
theorem unary_iff (N : ℕ) (hN : 12 ≤ N) :
    Halts M189x2.N (wordCfg q0 (List.replicate N 1)) ↔ Halts M16x12.M (cfg16 (fin N)) := by
  obtain ⟨t, h⟩ := preamble N hN
  obtain ⟨⟨xq, xp, xT⟩, h1, h2, h3⟩ : ∃ x', Reach (fstep P) t ⟨4, 0, cell (cR (a := 6) 4 [] (List.replicate (N / 4) 6 ++ tl (N % 4)))⟩ x' ∧ Rel0 (lastP (fin N)) x' := by
    refine reach_of_bisim (fun f c => Rel0 c f) (fun f c c' r s => ?_) h _ (rel0_view _)
    rcases rel0_step P r with ⟨h1, _⟩ | ⟨c'', f', h1, h2, h3⟩
    · rw [h1] at s; cases s
    · rw [h1] at s; cases s; exact ⟨f', h2, h3⟩
  obtain ⟨u, y, h4, side, h5, h6, h7⟩ := simP_reach h1 _ (start_rel N)
  simp only at h2 h3 h5 h6 h7
  have hq : xq = 5 := h2
  subst hq
  have hs : side = true := by cases side with
    | true => rfl
    | false => simp [entP] at h5
  subst hs
  have r : Blocks.Rel 4 M187x2.dec ent ⟨14, xp, fun j => sig (xT j)⟩ y := by
    refine ⟨0, true, ?_, by simpa using h6, fun j => ?_⟩
    · rw [← h5]; exact (by decide +kernel : ent 14 true = entP 5 true)
    · simp only [zero_add]; exact congrArg M187x2.dec (h7 j)
  have r0 : Rel0 (cfg16 (fin N)) ⟨14, xp, fun j => sig (xT j)⟩ := ⟨rfl, fun i => by rw [cell_last, ← h3]⟩
  exact ((rel0_halts _ (rel0_view _)).trans h4.hal_iff).trans ((rel_hal (by decide) check1_ok r).symm.trans (rel0_halts _ r0).symm)

/-! ### Every pair is reached -/
def J : ℕ → ℕ
  | 0 => 0
  | r + 1 => J r + (r + 2)

theorem row : ∀ m n c, ∃ c', nxt^[m] (0, m + n, c) = (m, n, c')
  | 0, n, c => ⟨c, by simp⟩
  | m + 1, n, c => by
    obtain ⟨c', h⟩ := row m (n + 1) c
    refine ⟨c' + 1, ?_⟩
    rw [Function.iterate_succ_apply', show m + 1 + n = m + (n + 1) by omega, h]
    simp [nxt, eat]

theorem rows : ∀ r, ∃ c, nxt^[J r] (0, 1, 0) = (0, r + 1, c)
  | 0 => ⟨0, rfl⟩
  | r + 1 => by
    obtain ⟨c, h⟩ := rows r
    obtain ⟨c', h'⟩ := row (r + 1) 0 c
    refine ⟨c' - 1 + 1, ?_⟩
    rw [J, Nat.add_comm, Function.iterate_add_apply, h, Function.iterate_succ_apply', show r + 1 = r + 1 + 0 by omega, h']
    simp [nxt, eat]

/-- the input for the pair `(m, k + 1)` -/
def inp (m k : ℕ) : ℕ := 4 * (J (m + k) + m + 3)

theorem inp_iff (m k : ℕ) : Halts M189x2.N (wordCfg q0 (List.replicate (inp m k) 1)) ↔ M22x18.A (k + 1, m) := by
  obtain ⟨c, h⟩ := rows (m + k)
  obtain ⟨c', h'⟩ := row m (k + 1) c
  have e : fin (inp m k) = (m, k + 1, c') := by
    unfold fin inp
    rw [show 4 * (J (m + k) + m + 3) % 4 = 0 by omega, show 4 * (J (m + k) + m + 3) / 4 - 3 = m + J (m + k) by omega,
      Function.iterate_add_apply, h, show m + k + 1 = m + (k + 1) by omega, h']
    rfl
  rw [unary_iff _ (by unfold inp; omega), e, cfg16_iff]

/-! ### Computability -/
theorem eat_prim : Primrec eat :=
  (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0))
    ((Primrec.const 0).pair ((Primrec.succ.comp Primrec.fst).pair (Primrec.pred.comp (Primrec.snd.comp Primrec.snd))))
    ((Primrec.succ.comp Primrec.fst).pair ((Primrec.pred.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd)))).of_eq
    fun s => by unfold eat; split_ifs <;> rfl
theorem nxt_prim : Primrec nxt :=
  (Primrec.fst.comp eat_prim).pair ((Primrec.fst.comp (Primrec.snd.comp eat_prim)).pair
    (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp eat_prim))))
theorem fin_prim : Primrec fin := by
  have h : Primrec fun N : ℕ => nxt^[N / 4 - 3] (0, 1, 0) :=
    Primrec.nat_iterate (Primrec.nat_sub.comp (Primrec.nat_div.comp .id (Primrec.const 4)) (Primrec.const 3)) (Primrec.const _)
      (nxt_prim.comp Primrec.snd).to₂
  exact Primrec.cond (Primrec.beq.comp (Primrec.nat_mod.comp .id (Primrec.const 4)) (Primrec.const 0)) h (eat_prim.comp h)
theorem cfg16_prim : Primrec cfg16 := by
  have h : Primrec fun s : ℕ × ℕ × ℕ => List.replicate s.2.2 (6 : Fin 12) ++ (List.replicate s.2.1 2 ++ (10 :: (List.replicate s.1 8 ++ [11]))) :=
    Primrec.list_append.comp ((rep_prim 6).comp (Primrec.snd.comp Primrec.snd)) (Primrec.list_append.comp
      ((rep_prim 2).comp (Primrec.fst.comp Primrec.snd)) (Primrec.list_cons.comp (Primrec.const _) (Primrec.list_append.comp
      ((rep_prim 8).comp Primrec.fst) (Primrec.const _))))
  have g : Primrec fun l : List (Fin 12) => cL (a := 16) (b := 11) 14 l [0] :=
    (Primrec.const _).pair (Primrec.list_tail.pair ((Primrec.list_headI.of_eq fun l => by cases l <;> rfl).pair (Primrec.const _)))
  exact g.comp h
theorem J_prim : Primrec J :=
  (Primrec.nat_rec₁ 0 (Primrec.nat_add.comp Primrec.snd (Primrec.nat_add.comp Primrec.fst (Primrec.const 2))).to₂).of_eq fun r => by
    induction r with
    | zero => rfl
    | succ r ih => simp only [J, ← ih]
theorem inp_prim : Primrec₂ inp :=
  Primrec.nat_mul.comp (Primrec.const 4) (Primrec.nat_add.comp (Primrec.nat_add.comp
    (J_prim.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd)) Primrec.fst) (Primrec.const 3))

end IntermediateMachine.M189x2
namespace IntermediateMachine
open Blocks FixedStart
open M22x18 (ASet)

/-- The numbers `n` such that `M`, started in state `q` on the input `1^n` (head on the first cell, all other cells
blank), halts. -/
def UnarySet {a b : ℕ} (M : TM a (b + 1)) (q : Fin a) : Set ℕ := {n | Halts M (wordCfg q (List.replicate n 1))}

open M189x2 in
/-- **Strict convention: 2 symbols, one of them the blank, so the inputs are the words `1^n`. The 189-state machine, started
in one fixed state with its head on the first cell, halts on a set of inputs whose degree is strictly between `0` and `0'`.** -/
theorem machine189x2_unary_intermediate : Intermediate (UnarySet M189x2.N q0) := by
  classical
  refine intermediate_between ?_ ?_
  · obtain ⟨x0, hx0⟩ := exists_not_halts16
    obtain ⟨x1, hx1⟩ : ∃ x1, x1 ∈ HaltSet M16x12.M := ⟨_, M187x2.code.haltC, Encodable.encodek _, 0, .stop M187x2.valid.hhalt⟩
    let L : List ℕ := (List.range 12).map fun n => if n ∈ UnarySet M189x2.N q0 then x1 else x0
    refine ⟨fun n => if n < 12 then L.getD n 0 else Encodable.encode (cfg16 (fin n)), Primrec.to_comp ?_, fun n => ?_⟩
    · exact Primrec.ite (Primrec.nat_lt.comp .id (Primrec.const 12)) ((Primrec.list_getD 0).comp (Primrec.const L) .id)
        (Primrec.encode.comp (cfg16_prim.comp fin_prim))
    · show n ∈ UnarySet M189x2.N q0 ↔ (if n < 12 then L.getD n 0 else Encodable.encode (cfg16 (fin n))) ∈ HaltSet M16x12.M
      by_cases h : n < 12
      · rw [ite_eq_left h]
        have e : L.getD n 0 = if n ∈ UnarySet M189x2.N q0 then x1 else x0 := by
          simp [L, List.getD_eq_getElem?_getD, h]
        rw [e]
        split_ifs with h' <;> simp [h', hx0, hx1]
      · rw [ite_eq_right h]
        refine (unary_iff n (by omega)).trans ⟨fun h => ⟨_, Encodable.encodek _, h⟩, ?_⟩
        rintro ⟨c, e, h⟩
        rw [Encodable.encodek] at e; cases e; exact h
  · refine ⟨fun x => inp x.unpair.2 (x.unpair.1 - 1), Primrec.to_comp ?_, fun x => ?_⟩
    · exact inp_prim.comp (Primrec.snd.comp Primrec.unpair) (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 1))
    · exact ((A_pred _ _).symm).trans (inp_iff _ _).symm

end IntermediateMachine
