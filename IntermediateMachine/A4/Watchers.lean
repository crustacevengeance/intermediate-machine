import IntermediateMachine.A4.NotComputable
/-! The watchers of Omega, are watched by row `n`; the value seen, `top`. -/
namespace A4.Rows
open PoC (lg len lg_spec om om_lt)
variable {M : Mach}

/-- The watchers: `xw n i` is a program that halts (without argument) iff `i ≤ Omega|len n`;
from some row on, they are watched by row `n`. -/
structure Watch (M : Mach) (xw : ℕ → ℕ → ℕ) : Prop where
  prim : Primrec₂ xw
  halt : ∀ n i, i < 4 ^ len n → ((∃ t, M.h (xw n i) 0 t = true) ↔ i ≤ om (len n))
  mem : ∃ N, ∀ n ≥ N, ∀ i < 4 ^ len n, xw n i < M.b n ∧ M.w n (xw n i) = true

theorem lg_lt {x k : ℕ} (hx : 0 < x) (h : x < 2 ^ k) : lg x < k := by
  by_contra hk
  have h1 := (lg_spec hx).1
  have : 2 ^ k ≤ 2 ^ lg x := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem watch_exists (U : Univ M) : ∃ xw, Watch M xw := by
  obtain ⟨c, hc⟩ := PoC.watcher
  have hR : REPred fun p : ℕ × ℕ => ∃ t, PoC.halts c p.1 t :=
    PoC.re_exists (P := fun (p : ℕ × ℕ) t => PoC.halts c p.1 t)
      (PoC.halts_prim.comp (((Primrec.const c).pair (Primrec.fst.comp Primrec.fst)).pair Primrec.snd))
  obtain ⟨g, N, hg, hx, hw⟩ := U _ hR
  refine ⟨fun n i => g (4 ^ len n + i), ?_, fun n i hi => ?_, 2 ^ (N + 1), fun n hn i hi => ?_⟩
  · exact hg.comp (Primrec.nat_add.comp ((PoC.prim_pow 4).comp (PoC.len_prim.comp Primrec.fst)) Primrec.snd)
  · rw [hx (4 ^ len n + i) 0]; exact hc (len n) i hi
  · have hj : N + 1 ≤ lg n :=
      Nat.le_findGreatest (P := fun j => 2 ^ j ≤ n) ((Nat.lt_pow_self (by norm_num)).le.trans hn) hn
    refine hw n _ (by omega) ?_
    have h1 : len n = 2 * lg n - 1 := rfl
    have h2 : (4 : ℕ) ^ len n = 2 ^ (2 * len n) := by rw [pow_mul]; norm_num
    have h3 : 4 * lg n = 2 * len n + 1 + 1 := by omega
    rw [h3, pow_succ, pow_succ, ← h2]; omega

/-! ### The value of Omega seen at tick `t` (watchers halted at ticks `< t`) -/
def top (M : Mach) (xw : ℕ → ℕ → ℕ) (n t : ℕ) : ℕ :=
  Nat.findGreatest (fun i => ∃ t' < t, M.h (xw n i) 0 t' = true) (4 ^ len n - 1)

theorem top_prim (ok : M.OK) {xw : ℕ → ℕ → ℕ} (hxw : Primrec₂ xw) :
    Primrec fun q : ℕ × ℕ => top M xw q.1 q.2 := by
  have p := (PoC.prim_pow 4).comp (PoC.len_prim.comp (Primrec.fst (α := ℕ) (β := ℕ)))
  refine Primrec.nat_findGreatest (f := fun q : ℕ × ℕ => 4 ^ len q.1 - 1)
    (p := fun q i => ∃ t' < q.2, M.h (xw q.1 i) 0 t' = true) (Primrec.nat_sub.comp p (Primrec.const 1)) ?_
  have h : PrimrecPred fun z : ((ℕ × ℕ) × ℕ) × ℕ => M.h (xw z.1.1.1 z.1.2) 0 z.2 = true :=
    Primrec.eq.comp (ok.primh.comp ((hxw.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst)).pair ((Primrec.const 0).pair Primrec.snd))) (Primrec.const true)
  exact PoC.prim_exists_lt (P := fun (z : (ℕ × ℕ) × ℕ) t' => M.h (xw z.1.1 z.2) 0 t' = true)
    (f := fun z => z.1.2) h (Primrec.snd.comp Primrec.fst)

/-- The value seen is eventually the true one. -/
theorem top_limit {xw : ℕ → ℕ → ℕ} (hW : Watch M xw) (n : ℕ) : ∃ T, ∀ t ≥ T, top M xw n t = om (len n) := by
  have h0 := om_lt (len n)
  obtain ⟨T, hT⟩ := (hW.halt n (om (len n)) h0).2 le_rfl
  refine ⟨T + 1, fun t ht => le_antisymm ?_ ?_⟩
  · by_cases hz : top M xw n t = 0
    · omega
    · have h1 : top M xw n t ≤ 4 ^ len n - 1 := Nat.findGreatest_le _
      obtain ⟨t', _, h2⟩ :=
        Nat.findGreatest_of_ne_zero (P := fun i => ∃ t' < t, M.h (xw n i) 0 t' = true) rfl hz
      exact (hW.halt n _ (by omega)).1 ⟨t', h2⟩
  · exact Nat.le_findGreatest (P := fun i => ∃ t' < t, M.h (xw n i) 0 t' = true) (by omega)
      ⟨T, by omega, hT⟩

/-- If the price at tick `t` is `≤ t₀ ≤ t`, no watcher has halted between `t₀` and `t`: same value. -/
theorem top_eq {xw : ℕ → ℕ → ℕ} {n t₀ t : ℕ}
    (hmem : ∀ i < 4 ^ len n, xw n i < M.b n ∧ M.w n (xw n i) = true) (ht : t₀ ≤ t)
    (hp : price M n t ≤ t₀) : top M xw n t = top M xw n t₀ := by
  have hp4 : 0 < 4 ^ len n := by positivity
  have key : ∀ s s', (∀ i < 4 ^ len n, (∃ t' < s, M.h (xw n i) 0 t' = true) →
      (∃ t' < s', M.h (xw n i) 0 t' = true)) → top M xw n s ≤ top M xw n s' := by
    intro s s' H
    by_cases hz : top M xw n s = 0
    · omega
    · have h5 : top M xw n s ≤ 4 ^ len n - 1 := Nat.findGreatest_le _
      have h6 := Nat.findGreatest_of_ne_zero (P := fun i => ∃ t' < s, M.h (xw n i) 0 t' = true) rfl hz
      exact Nat.le_findGreatest (P := fun i => ∃ t' < s', M.h (xw n i) 0 t' = true) h5
        (H _ (by omega) h6)
  refine le_antisymm (key _ _ fun i hi h => ?_) (key _ _ fun i _ h => ?_)
  · obtain ⟨t', h1, h2⟩ := h
    obtain ⟨t'', h3, h4⟩ := early (hmem i hi).2 (hmem i hi).1 h1 h2
    exact ⟨t'', by omega, h4⟩
  · obtain ⟨t', h1, h2⟩ := h
    exact ⟨t', by omega, h2⟩

end A4.Rows
