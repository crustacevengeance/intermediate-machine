import IntermediateMachine.A4.Watchers
/-! There are finitely many exceptional rows (same method as `Degree/Tail.lean`). -/
namespace A4.Rows
open PoC (lg len lg_spec lg_prim len_prim om om_lt ev od ev_prim ev_prefix ev_od_inj od_lt count_exists_le geo'
  om_random re_exists)
variable {M : Mach}

/-- Row `n` announces the high word `ev l i`. -/
def Says (M : Mach) (xw : ℕ → ℕ → ℕ) (n t l i : ℕ) : Prop := l = len n ∧ First M n t ∧ ev l i = ev l (top M xw n (t + 1))
/-- The test: some row of rank `≥ 2^(m+3)` announces `i`. -/
def Exc (M : Mach) (xw : ℕ → ℕ → ℕ) (q : ℕ × ℕ × ℕ) : Prop :=
  ∃ z : ℕ, q.1 + 3 ≤ lg z.unpair.1 ∧ Says M xw z.unpair.1 z.unpair.2 q.2.1 q.2.2

theorem exc_re (ok : M.OK) {xw : ℕ → ℕ → ℕ} (hxw : Primrec₂ xw) : REPred (Exc M xw) := by
  refine re_exists (P := fun (q : ℕ × ℕ × ℕ) z =>
    q.1 + 3 ≤ lg z.unpair.1 ∧ Says M xw z.unpair.1 z.unpair.2 q.2.1 q.2.2) ?_
  have n : Primrec fun p : (ℕ × ℕ × ℕ) × ℕ => p.2.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have t : Primrec fun p : (ℕ × ℕ × ℕ) × ℕ => p.2.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have l : Primrec fun p : (ℕ × ℕ × ℕ) × ℕ => p.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have i : Primrec fun p : (ℕ × ℕ × ℕ) × ℕ => p.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  exact (Primrec.nat_le.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst)
    (Primrec.const 3)) (lg_prim.comp n)).and ((Primrec.eq.comp l (len_prim.comp n)).and
    (((first_prim ok).comp (n.pair t)).and (Primrec.eq.comp (ev_prim.comp l i)
      (ev_prim.comp l ((top_prim ok hxw).comp (n.pair (Primrec.succ.comp t)))))))

open Classical in
/-- One row covers only a fraction `2^-l` of the words. -/
theorem row_count (M : Mach) (xw : ℕ → ℕ → ℕ) (n l s : ℕ) (hl : l ≤ s) :
    Nat.count (fun i => ∃ t, Says M xw n t l (i / 4 ^ (s - l))) (4 ^ s) ≤ 2 ^ (s - l) * 2 ^ s := by
  rw [Nat.count_eq_card_filter_range]
  have : ((Finset.range (4 ^ s)).filter fun i => ∃ t, Says M xw n t l (i / 4 ^ (s - l))).card
      ≤ (Finset.range (2 ^ (s - l)) ×ˢ Finset.range (2 ^ s)).card := by
    refine Finset.card_le_card_of_injOn (fun i => (ev s i % 2 ^ (s - l), od s i)) ?_ ?_
    · intro i _
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      exact ⟨Nat.mod_lt _ (by positivity), od_lt s i⟩
    · intro i hi j hj hij
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
      simp only [Prod.mk.injEq] at hij
      obtain ⟨hi, t, _, hf, h⟩ := hi
      obtain ⟨hj, t', _, hf', h'⟩ := hj
      rw [← first_unique hf hf', ← h, ev_prefix hl, ev_prefix hl] at h'
      refine ev_od_inj s hi hj ?_ hij.2
      rw [← Nat.div_add_mod (ev s i) (2 ^ (s - l)), hij.1, ← h', Nat.div_add_mod]
  simpa using this

open Classical in
theorem exc_bound (M : Mach) (xw : ℕ → ℕ → ℕ) (m s : ℕ) :
    Nat.count (fun i => ∃ r ≤ s, Exc M xw (m, r, i / 4 ^ (s - r))) (4 ^ s) * 2 ^ m ≤ 4 ^ s := by
  let Q : ℕ → ℕ → Prop := fun e i => ∃ u < 2 ^ (m + e + 3), 2 * (m + e + 3) - 1 ≤ s ∧
    ∃ t, Says M xw (2 ^ (m + e + 3) + u) t (2 * (m + e + 3) - 1) (i / 4 ^ (s - (2 * (m + e + 3) - 1)))
  have hsub : ∀ i < 4 ^ s, (∃ r ≤ s, Exc M xw (m, r, i / 4 ^ (s - r))) → ∃ e < s, Q e i := by
    rintro i _ ⟨r, hr, z, hz, h⟩
    simp only at hz h
    set n := z.unpair.1
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0] at hz; simp [lg] at hz
      · exact h0
    obtain ⟨h1, h2⟩ := lg_spec hn
    rw [pow_succ] at h2
    have hrl : r = 2 * lg n - 1 := h.1
    have e1 : m + (lg n - (m + 3)) + 3 = lg n := by omega
    refine ⟨lg n - (m + 3), by omega, n - 2 ^ lg n, ?_, ?_, z.unpair.2, ?_⟩
    · rw [e1]; omega
    · rw [e1]; omega
    · rw [e1, ← hrl, Nat.add_sub_cancel' h1]; exact h
  have hQ : ∀ e, Nat.count (Q e) (4 ^ s) * 2 ^ m * 2 ^ (e + 2) ≤ 4 ^ s := by
    intro e
    set j := m + e + 3 with hj
    by_cases hs : 2 * j - 1 ≤ s
    · have h1 : Nat.count (Q e) (4 ^ s) ≤ 2 ^ j * (2 ^ (s - (2 * j - 1)) * 2 ^ s) := by
        refine le_trans (Nat.count_mono_left (q := fun i => ∃ u < 2 ^ j,
          ∃ t, Says M xw (2 ^ j + u) t (2 * j - 1) (i / 4 ^ (s - (2 * j - 1))))
          fun i _ ⟨u, hu, _, h⟩ => ⟨u, hu, h⟩) ?_
        refine le_trans (count_exists_le (fun u i =>
          ∃ t, Says M xw (2 ^ j + u) t (2 * j - 1) (i / 4 ^ (s - (2 * j - 1)))) _ _) ?_
        refine le_trans (Finset.sum_le_sum fun u _ => row_count M xw (2 ^ j + u) _ s hs) ?_
        simp
      calc _ ≤ 2 ^ j * (2 ^ (s - (2 * j - 1)) * 2 ^ s) * 2 ^ m * 2 ^ (e + 2) := by gcongr
        _ = 2 ^ (j + (s - (2 * j - 1)) + s + m + (e + 2)) := by simp only [pow_add]; ring
        _ = 2 ^ (2 * s) := by congr 1; omega
        _ = 4 ^ s := by rw [pow_mul]; norm_num
    · have : Nat.count (Q e) (4 ^ s) = 0 :=
        Nat.count_of_forall_not fun i _ ⟨_, _, h, _⟩ => hs h
      simp [this]
  have h1 := le_trans (Nat.count_mono_left hsub) (count_exists_le Q s (4 ^ s))
  have h2 := geo' (c := fun e => Nat.count (Q e) (4 ^ s) * 2 ^ m) hQ s
  rw [← Finset.sum_mul] at h2
  have := Nat.mul_le_mul_right (2 ^ m) h1
  omega

/-- From some row on, the first acting tick never sees the true value. -/
theorem not_exceptional (ok : M.OK) {xw : ℕ → ℕ → ℕ} (hxw : Primrec₂ xw) : ∃ N, ∀ n ≥ N, ∀ t, First M n t →
    ev (len n) (top M xw n (t + 1)) ≠ ev (len n) (om (len n)) := by
  obtain ⟨m, hm⟩ := om_random (exc_re ok hxw) (exc_bound M xw)
  refine ⟨2 ^ (m + 3), fun n hn t ht he => hm (len n) ⟨Nat.pair n t, ?_, ?_⟩⟩
  · simp only [Nat.unpair_pair]
    exact Nat.le_findGreatest (P := fun j => 2 ^ j ≤ n)
      ((Nat.lt_pow_self (by norm_num)).le.trans hn) hn
  · simp only [Nat.unpair_pair]
    exact ⟨rfl, ht, he.symm⟩

end A4.Rows
