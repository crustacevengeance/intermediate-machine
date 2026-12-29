import IntermediateMachine.Degree.Halves
import IntermediateMachine.Degree.Price
/-! There are finitely many exceptional rows (tail of a geometric series). -/
namespace PoC

/-- Integer part of the logarithm in base 2. -/
def lg (n : ℕ) : ℕ := Nat.findGreatest (fun j => 2 ^ j ≤ n) n
theorem lg_spec {n : ℕ} (hn : 0 < n) : 2 ^ lg n ≤ n ∧ n < 2 ^ (lg n + 1) := by
  constructor
  · exact Nat.findGreatest_spec (P := fun j => 2 ^ j ≤ n) (Nat.zero_le _) (show 2 ^ 0 ≤ n by rw [pow_zero]; exact hn)
  · by_contra h
    have h' : 2 ^ (lg n + 1) ≤ n := not_lt.1 h
    have := Nat.le_findGreatest (P := fun j => 2 ^ j ≤ n) (n := n)
      ((Nat.lt_pow_self (by norm_num)).le.trans h') h'
    change lg n + 1 ≤ lg n at this
    omega
/-- Number of digits of Omega watched by row `n`. -/
def len (n : ℕ) : ℕ := 2 * lg n - 1
/-- The value of Omega (on `l` digits) seen at time `t`. -/
def top (c l t : ℕ) : ℕ := Nat.findGreatest (fun i => halts c (4 ^ l + i) t) (4 ^ l - 1)

instance (n t : ℕ) : Decidable (Act n t) := inferInstanceAs (Decidable (halts _ _ _))
instance (n t : ℕ) : Decidable (First n t) := inferInstanceAs (Decidable (_ ∧ _))

theorem lg_prim : Primrec lg :=
  Primrec.nat_findGreatest (f := fun n => n) (p := fun n j => 2 ^ j ≤ n) Primrec.id
    (Primrec.nat_le.comp ((prim_pow 2).comp Primrec.snd) Primrec.fst)
theorem len_prim : Primrec len :=
  Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) lg_prim) (Primrec.const 1)
theorem top_prim (c : ℕ) : Primrec fun q : ℕ × ℕ => top c q.1 q.2 := by
  have p := (prim_pow 4).comp (Primrec.fst (α := ℕ) (β := ℕ))
  refine Primrec.nat_findGreatest (f := fun q : ℕ × ℕ => 4 ^ q.1 - 1)
    (p := fun q i => halts c (4 ^ q.1 + i) q.2) (Primrec.nat_sub.comp p (Primrec.const 1)) ?_
  exact halts_prim.comp (((Primrec.const c).pair (Primrec.nat_add.comp (p.comp Primrec.fst)
    Primrec.snd)).pair (Primrec.snd.comp Primrec.fst))
theorem act_prim : PrimrecPred fun q : ℕ × ℕ => Act q.1 q.2 :=
  halts_prim.comp ((Primrec.fst.pair (price_prim.comp Primrec.fst Primrec.snd)).pair Primrec.snd)
theorem first_prim : PrimrecPred fun q : ℕ × ℕ => First q.1 q.2 :=
  act_prim.and (prim_forall_lt (P := fun (q : ℕ × ℕ) t => ¬ Act q.1 t) (f := fun q => q.2)
    (act_prim.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).not Primrec.snd)

theorem first_unique {n t t' : ℕ} (h : First n t) (h' : First n t') : t = t' := by
  rcases lt_trichotomy t t' with g | g | g
  · exact absurd h.1 (h'.2 t g)
  · exact g
  · exact absurd h'.1 (h.2 t' g)

/-- Row `n` predicts the high word `ev l i`. -/
def Says (c n t l i : ℕ) : Prop := l = len n ∧ First n t ∧ ev l i = ev l (top c l t)
/-- The test: some row of index `≥ 2^(m+3)` predicts `i`. -/
def Exc (c : ℕ) (q : ℕ × ℕ × ℕ) : Prop :=
  ∃ z : ℕ, q.1 + 3 ≤ lg z.unpair.1 ∧ Says c z.unpair.1 z.unpair.2 q.2.1 q.2.2

theorem exc_re (c : ℕ) : REPred (Exc c) := by
  refine re_exists (P := fun (q : ℕ × ℕ × ℕ) z =>
    q.1 + 3 ≤ lg z.unpair.1 ∧ Says c z.unpair.1 z.unpair.2 q.2.1 q.2.2) ?_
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
    ((first_prim.comp (n.pair t)).and (Primrec.eq.comp (ev_prim.comp l i)
      (ev_prim.comp l ((top_prim c).comp (l.pair t))))))

open Classical in
/-- A row covers only a fraction `2^-l` of the words. -/
theorem row_count (c n l s : ℕ) (hl : l ≤ s) :
    Nat.count (fun i => ∃ t, Says c n t l (i / 4 ^ (s - l))) (4 ^ s) ≤ 2 ^ (s - l) * 2 ^ s := by
  rw [Nat.count_eq_card_filter_range]
  have : ((Finset.range (4 ^ s)).filter fun i => ∃ t, Says c n t l (i / 4 ^ (s - l))).card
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
theorem exc_bound (c m s : ℕ) :
    Nat.count (fun i => ∃ r ≤ s, Exc c (m, r, i / 4 ^ (s - r))) (4 ^ s) * 2 ^ m ≤ 4 ^ s := by
  let Q : ℕ → ℕ → Prop := fun e i => ∃ u < 2 ^ (m + e + 3), 2 * (m + e + 3) - 1 ≤ s ∧
    ∃ t, Says c (2 ^ (m + e + 3) + u) t (2 * (m + e + 3) - 1) (i / 4 ^ (s - (2 * (m + e + 3) - 1)))
  have hsub : ∀ i < 4 ^ s, (∃ r ≤ s, Exc c (m, r, i / 4 ^ (s - r))) → ∃ e < s, Q e i := by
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
          ∃ t, Says c (2 ^ j + u) t (2 * j - 1) (i / 4 ^ (s - (2 * j - 1))))
          fun i _ ⟨u, hu, _, h⟩ => ⟨u, hu, h⟩) ?_
        refine le_trans (count_exists_le (fun u i =>
          ∃ t, Says c (2 ^ j + u) t (2 * j - 1) (i / 4 ^ (s - (2 * j - 1)))) _ _) ?_
        refine le_trans (Finset.sum_le_sum fun u _ => row_count c (2 ^ j + u) _ s hs) ?_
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

/-- From some row on, the first time of action never sees the true value. -/
theorem not_exceptional (c : ℕ) : ∃ N, ∀ n ≥ N, ∀ t, First n t →
    ev (len n) (top c (len n) t) ≠ ev (len n) (om (len n)) := by
  obtain ⟨m, hm⟩ := om_random (exc_re c) (exc_bound c)
  refine ⟨2 ^ (m + 3), fun n hn t ht he => hm (len n) ⟨Nat.pair n t, ?_, ?_⟩⟩
  · simp only [Nat.unpair_pair]
    exact Nat.le_findGreatest (P := fun j => 2 ^ j ≤ n)
      ((Nat.lt_pow_self (by norm_num)).le.trans hn) hn
  · simp only [Nat.unpair_pair]
    exact ⟨rfl, ht, he.symm⟩

end PoC
