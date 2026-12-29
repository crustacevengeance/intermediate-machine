import IntermediateMachine.M22x18.Undecidable
/-! The watchers of Omega are texts of row `n`; the value seen, `top`. -/
namespace M22x18
namespace PB
open PoC (lg len lg_spec om om_lt)

def base (l : ℕ) : ℕ := 2 ^ (l / 8 + 1)
def dec (B : ℕ) (L : List ℕ) : ℕ := L.foldr (fun d acc => d + B * acc) 0
def digs (B i d : ℕ) : List ℕ := (List.range d).map fun k => i / B ^ k % B
def yv (l i : ℕ) : List.Vector ℕ 17 := ⟨l :: digs (base l) i 16, by simp [digs]⟩

theorem dec_append (B : ℕ) (L : List ℕ) (a : ℕ) : dec B (L ++ [a]) = dec B L + B ^ L.length * a := by
  induction L with
  | nil => simp [dec]
  | cons x L ih =>
    have e1 : dec B (x :: L ++ [a]) = x + B * dec B (L ++ [a]) := rfl
    have e2 : dec B (x :: L) = x + B * dec B L := rfl
    rw [e1, e2, ih, List.length_cons, pow_succ]; ring

theorem digs_succ (B i d : ℕ) : digs B i (d + 1) = digs B i d ++ [i / B ^ d % B] := by
  simp [digs, List.range_succ]

theorem digs_length (B i d : ℕ) : (digs B i d).length = d := by simp [digs]

theorem dec_digs (B i d : ℕ) : dec B (digs B i d) = i % B ^ d := by
  induction d with
  | zero => simp [digs, dec, Nat.mod_one]
  | succ d ih => rw [digs_succ, dec_append, ih, digs_length, Nat.mod_pow_succ]

theorem digs_sum (B i d : ℕ) (hB : 0 < B) : (digs B i d).sum ≤ d * B := by
  induction d with
  | zero => simp [digs]
  | succ d ih =>
    rw [digs_succ, List.sum_append, List.sum_singleton, Nat.succ_mul]
    have := Nat.mod_lt (i / B ^ d) hB
    omega

/-- the watchers: `xw l i` is (the number of) a text whose X-run halts iff `i ≤ Omega|l`;
from some rank on, those of length `len n` are in row `n` -/
structure Watch (xw : ℕ → ℕ → ℕ) : Prop where
  prim : Primrec₂ xw
  halt : ∀ l i, i < 4 ^ l → ((∃ t, (xRun (xw l i) t).isSome) ↔ i ≤ om l)
  mem : ∃ N, ∀ n ≥ N, ∀ i < 4 ^ len n, xw (len n) i ∈ X n

theorem arith {C j q P n s : ℕ} (hq : q = j / 4) (hP : P = 2 ^ q) (hC : 1600 * C ≤ q) (hj : 2 ^ j ≤ n)
    (hs : s + 1 ≤ 40 * P) : C * (s + 1) ^ 2 ≤ n := by
  have hqP : q < P := by rw [hP]; exact Nat.lt_two_pow_self
  have hP1 : 1 ≤ P := by omega
  calc C * (s + 1) ^ 2 ≤ C * (40 * P) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 2)
    _ = (1600 * C) * P ^ 2 := by ring
    _ ≤ P * P ^ 2 := Nat.mul_le_mul_right _ (by omega)
    _ = P ^ 3 := by ring
    _ ≤ P ^ 4 := Nat.pow_le_pow_right hP1 (by norm_num)
    _ = 2 ^ (q * 4) := by rw [hP, ← pow_mul]
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ n := hj

theorem watch_exists (U : Univ) : ∃ xw, Watch xw := by
  obtain ⟨c, hc⟩ := PoC.watcher
  let R : List.Vector ℕ 17 × ℕ × ℕ → Prop := fun q =>
    PoC.halts c (4 ^ q.1.head + dec (base q.1.head) q.1.toList.tail) q.2.2
  have ppow : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have pbase : Primrec base :=
    (PoC.prim_pow 2).comp (Primrec.succ.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 8)))
  have pdec : Primrec₂ dec :=
    Primrec.list_foldr (h := fun (a : ℕ × List ℕ) (p : ℕ × ℕ) => p.1 + a.1 * p.2) Primrec.snd (Primrec.const 0)
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))
  have hR : PrimrecPred R := by
    have hd : Primrec fun q : List.Vector ℕ 17 × ℕ × ℕ => q.1.head := Primrec.vector_head.comp Primrec.fst
    exact PoC.halts_prim.comp (((Primrec.const c).pair (Primrec.nat_add.comp ((PoC.prim_pow 4).comp hd)
      (pdec.comp (pbase.comp hd) (Primrec.list_tail.comp (Primrec.vector_toList.comp Primrec.fst))))).pair
      (Primrec.snd.comp Primrec.snd))
  obtain ⟨w, C, hw, hhead, hlen, hx, -⟩ := U 17 R hR
  have pyv : Primrec₂ yv := by
    have hd : Primrec₂ fun (p : ℕ × ℕ) (k : ℕ) => p.2 / base p.1 ^ k % base p.1 :=
      Primrec.nat_mod.comp (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst)
        (ppow.comp (pbase.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
        (pbase.comp (Primrec.fst.comp Primrec.fst))
    exact Primrec.vector_toList_iff.1 (Primrec.list_cons.comp Primrec.fst
      (Primrec.list_map (Primrec.const (List.range 16)) hd))
  have hB : ∀ l, 0 < base l := fun l => by unfold base; positivity
  refine ⟨fun l i => num (w true (yv l i)), num_prim.comp ((hw true).comp pyv), fun l i hi => ?_, ?_⟩
  · have e1 : ∀ t, xRun (num (w true (yv l i))) t = haltsBy (w true (yv l i)) [Cell.tok] t := fun t => by
      unfold xRun; rw [(num_spec (hhead true (yv l i))).1]
    simp only [e1]
    rw [hx (yv l i), ← hc l i hi]
    have e2 : dec (base l) (digs (base l) i 16) = i := by
      rw [dec_digs]
      apply Nat.mod_eq_of_lt
      refine lt_of_lt_of_le hi ?_
      have : (4 : ℕ) ^ l = 2 ^ (2 * l) := by rw [pow_mul]; norm_num
      rw [this, base, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have e3 : ∀ t, R (yv l i, 1, t) ↔ PoC.halts c (4 ^ l + i) t := fun t => by
      show PoC.halts c (4 ^ l + dec (base l) (digs (base l) i 16)) t ↔ _
      rw [e2]
    simp only [e3]
  · refine ⟨2 ^ (6400 * C + 3), fun n hn i _ => ?_⟩
    have hj0 : 6400 * C + 3 ≤ lg n :=
      Nat.le_findGreatest (P := fun j => 2 ^ j ≤ n) ((Nat.lt_pow_self (by norm_num)).le.trans hn) hn
    have hnpos : 0 < n := lt_of_lt_of_le (by positivity) hn
    obtain ⟨h1, h2⟩ := lg_spec hnpos
    set j := lg n with hj
    have hl : len n = 2 * j - 1 := rfl
    set l := len n with hl'
    obtain ⟨_, n1, n2⟩ := num_spec (hhead true (yv l i))
    obtain ⟨L1, L2⟩ := hlen true (yv l i)
    have hsum : (yv l i).toList.sum = l + (digs (base l) i 16).sum := by
      show (l :: digs (base l) i 16).sum = _
      simp
    have hds := digs_sum (base l) i 16 (hB l)
    set P := 2 ^ (j / 4) with hP
    have hbase : base l ≤ 2 * P := by
      have : base l = 2 ^ (l / 8 + 1) := rfl
      rw [this, hP, ← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hqP : j / 4 < P := Nat.lt_two_pow_self
    have hs : (yv l i).toList.sum + 1 ≤ 40 * P := by omega
    have hLn : (w true (yv l i)).length ≤ n :=
      L2.trans (arith (q := j / 4) rfl hP (by omega) h1 hs)
    simp only [X, Finset.mem_filter, Finset.mem_range]
    constructor
    · exact lt_of_lt_of_le n2 (Nat.pow_le_pow_right (by norm_num) hLn)
    · refine lt_of_lt_of_le h2 (le_trans (Nat.pow_le_pow_right (by norm_num) ?_) n1)
      omega

/-! ### the value of Omega seen at stage `t` -/
def top (xw : ℕ → ℕ → ℕ) (l t : ℕ) : ℕ := Nat.findGreatest (fun i => (xRun (xw l i) t).isSome = true) (4 ^ l - 1)

theorem top_prim {xw : ℕ → ℕ → ℕ} (hxw : Primrec₂ xw) : Primrec fun q : ℕ × ℕ => top xw q.1 q.2 := by
  have p := (PoC.prim_pow 4).comp (Primrec.fst (α := ℕ) (β := ℕ))
  refine Primrec.nat_findGreatest (f := fun q : ℕ × ℕ => 4 ^ q.1 - 1)
    (p := fun q i => (xRun (xw q.1 i) q.2).isSome = true) (Primrec.nat_sub.comp p (Primrec.const 1)) ?_
  have h : Primrec fun z : (ℕ × ℕ) × ℕ => (xRun (xw z.1.1 z.2) z.1.2).isSome :=
    Primrec.option_isSome.comp (xRun_prim.comp ((hxw.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).pair
      (Primrec.snd.comp Primrec.fst)))
  exact Primrec.eq.comp h (Primrec.const true)

theorem xRun_some_mono {x t t' : ℕ} (h : t ≤ t') (hs : (xRun x t).isSome) : (xRun x t').isSome := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hs
  rw [xRun_mono h hr]; rfl

/-- The value seen is eventually the true one. -/
theorem top_limit {xw : ℕ → ℕ → ℕ} (hW : Watch xw) (l : ℕ) : ∃ T, ∀ t ≥ T, top xw l t = om l := by
  have h0 := om_lt l
  obtain ⟨T, hT⟩ := (hW.halt l (om l) h0).2 le_rfl
  refine ⟨T, fun t ht => le_antisymm ?_ ?_⟩
  · have hp : 0 < 4 ^ l := by positivity
    by_cases hz : top xw l t = 0
    · omega
    · have h1 : top xw l t ≤ 4 ^ l - 1 := Nat.findGreatest_le _
      have h2 : (xRun (xw l (top xw l t)) t).isSome = true :=
        Nat.findGreatest_of_ne_zero (P := fun i => (xRun (xw l i) t).isSome = true) rfl hz
      exact (hW.halt l _ (by omega)).1 ⟨t, h2⟩
  · exact Nat.le_findGreatest (P := fun i => (xRun (xw l i) t).isSome = true) (by omega)
      (xRun_some_mono ht hT)

/-- Two stages between which no watcher of the row halts see the same value. -/
theorem top_eq {xw : ℕ → ℕ → ℕ} {n t₀ t : ℕ} (hmem : ∀ i < 4 ^ len n, xw (len n) i ∈ X n) (ht : t₀ ≤ t)
    (hp : Mprice t n ≤ t₀) : top xw (len n) t = top xw (len n) t₀ := by
  have hp4 : 0 < 4 ^ len n := by positivity
  have key : ∀ s s', (∀ i < 4 ^ len n, (xRun (xw (len n) i) s).isSome = true →
      (xRun (xw (len n) i) s').isSome = true) → top xw (len n) s ≤ top xw (len n) s' := by
    intro s s' H
    by_cases hz : top xw (len n) s = 0
    · omega
    · have h5 : top xw (len n) s ≤ 4 ^ len n - 1 := Nat.findGreatest_le _
      have h6 : (xRun (xw (len n) (top xw (len n) s)) s).isSome = true :=
        Nat.findGreatest_of_ne_zero (P := fun i => (xRun (xw (len n) i) s).isSome = true) rfl hz
      exact Nat.le_findGreatest (P := fun i => (xRun (xw (len n) i) s').isSome = true) h5
        (H _ (by omega) h6)
  exact le_antisymm (key _ _ fun i hi h => early (hmem i hi) hp h) (key _ _ fun i _ h => xRun_some_mono ht h)

end PB
end M22x18
