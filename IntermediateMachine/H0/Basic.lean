import IntermediateMachine.H0.Machine
/-! Monotonicity of the machine, counting words, and: from some stage on, everything is cheap. -/
namespace H0

theorem Halts.append {s w} (h : Halts s w) (u : List Bool) : Halts s (w ++ u) := by
  induction h with
  | stop h => exact .stop h
  | free h _ ih => exact .free h ih
  | tick h _ ih => exact .tick h ih
  | read h _ ih => exact .read h ih

theorem halts_free {s s' w} (h : micro s = .free s') : Halts s w ↔ Halts s' w := by
  refine ⟨fun k => ?_, .free h⟩
  cases k with
  | stop h' | tick h' | read h' => rw [h] at h'; cases h'
  | free h' k => rw [h] at h'; cases h'; exact k
theorem halts_tick {s s' w} (h : micro s = .tick s') : Halts s w ↔ ∃ b v, w = b :: v ∧ Halts s' v := by
  constructor
  · intro k
    cases k with
    | stop h' | free h' | read h' => rw [h] at h'; cases h'
    | tick h' k => rw [h] at h'; cases h'; exact ⟨_, _, rfl, k⟩
  · rintro ⟨b, v, rfl, k⟩; exact .tick h k
theorem halts_read {s s0 s1 w} (h : micro s = .read s0 s1) :
    Halts s w ↔ ∃ b v, w = b :: v ∧ Halts (cond b s1 s0) v := by
  constructor
  · intro k
    cases k with
    | stop h' | free h' | tick h' => rw [h] at h'; cases h'
    | read h' k => rw [h] at h'; cases h'; exact ⟨_, _, rfl, k⟩
  · rintro ⟨b, v, rfl, k⟩; exact .read h k

theorem readF_append : ∀ f w a u, readF f w = some a → readF f (w ++ u) = some (a.1, a.2 ++ u) := by
  intro f
  induction f with
  | zero => intro w a u h; simp [readF] at h
  | succ f ih =>
    intro w a u h
    match w with
    | [] => simp [readF] at h
    | [false] => simp [readF] at h
    | false :: b :: w => simp only [readF, Option.some.injEq] at h; subst h; rfl
    | true :: w =>
      simp only [readF, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a1, h1, b1, h2, rfl⟩ := h
      simp only [List.cons_append, readF, ih _ _ u h1, Option.bind_some, ih _ _ u h2, Option.map_some]
theorem readF_mono : ∀ f w a, readF f w = some a → ∀ g ≥ f, readF g w = some a := by
  intro f
  induction f with
  | zero => intro w a h; simp [readF] at h
  | succ f ih =>
    intro w a h g hg
    obtain ⟨g, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
    match w with
    | [] => simp [readF] at h
    | [false] => simp [readF] at h
    | false :: b :: w => simpa only [readF] using h
    | true :: w =>
      simp only [readF, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a1, h1, b1, h2, rfl⟩ := h
      simp only [readF, ih _ _ h1 g (by omega), Option.bind_some, ih _ _ h2 g (by omega), Option.map_some]
theorem readTm_append {w a} (u) (h : readTm w = some a) : readTm (w ++ u) = some (a.1, a.2 ++ u) :=
  readF_mono _ _ _ (readF_append _ _ _ u h) _ (by simp)

theorem E.append {w} (h : E w) (u : List Bool) : E (w ++ u) := by
  obtain ⟨a, h1, h2⟩ := h
  exact ⟨_, readTm_append u h1, h2.append u⟩
theorem E.of_take {w} (m : ℕ) (h : E (w.take m)) : E w := by
  have := h.append (w.drop m); rwa [List.take_append_drop] at this

/-! ### Counting -/
theorem cnt_mono : ∀ {n P Q}, (∀ v : List Bool, v.length = n → P v → Q v) → cnt n P ≤ cnt n Q := by
  intro n
  induction n with
  | zero =>
    intro P Q h; have := h [] rfl
    unfold cnt; split <;> split <;> simp_all
  | succ n ih =>
    intro P Q h
    exact Nat.add_le_add (ih fun v hv => h _ (by simp [hv])) (ih fun v hv => h _ (by simp [hv]))
theorem cnt_congr {n P Q} (h : ∀ v : List Bool, v.length = n → (P v ↔ Q v)) : cnt n P = cnt n Q :=
  le_antisymm (cnt_mono fun v hv => (h v hv).1) (cnt_mono fun v hv => (h v hv).2)
theorem cnt_true {n P} (h : ∀ v : List Bool, v.length = n → P v) : cnt n P = 2 ^ n := by
  induction n generalizing P with
  | zero => simp [cnt, h]
  | succ n ih => rw [cnt, ih fun v hv => h _ (by simp [hv]), ih fun v hv => h _ (by simp [hv])]; ring
theorem cnt_false {n P} (h : ∀ v : List Bool, v.length = n → ¬ P v) : cnt n P = 0 := by
  induction n generalizing P with
  | zero => simp [cnt, h]
  | succ n ih => rw [cnt, ih fun v hv => h _ (by simp [hv]), ih fun v hv => h _ (by simp [hv])]
theorem cnt_le (n P) : cnt n P ≤ 2 ^ n := by
  rw [← cnt_true (n := n) (P := fun _ => True) fun _ _ => trivial]; exact cnt_mono fun _ _ _ => trivial
/-- The words with a given prefix. -/
theorem cnt_prefix (u : List Bool) (n : ℕ) (P : List Bool → Prop) : cnt n (fun v => P (u ++ v)) ≤ cnt (u.length + n) P := by
  induction u generalizing P with
  | nil => simp
  | cons b u ih =>
    rw [List.length_cons, show u.length + 1 + n = (u.length + n) + 1 by omega, cnt]
    have : cnt n (fun v => P (b :: (u ++ v))) ≤ cnt (u.length + n) (fun v => P (b :: v)) :=
      ih fun v => P (b :: v)
    simp only [List.cons_append]
    cases b <;> omega
theorem cnt_and_not (n) (P Q : List Bool → Prop) (h : ∀ v, Q v → P v) :
    cnt n (fun v => P v ∧ ¬ Q v) + cnt n Q = cnt n P := by
  induction n generalizing P Q with
  | zero => have := h []; unfold cnt; by_cases P [] <;> by_cases Q [] <;> simp_all
  | succ n ih =>
    have h0 := ih (fun v => P (false :: v)) (fun v => Q (false :: v)) fun v => h _
    have h1 := ih (fun v => P (true :: v)) (fun v => Q (true :: v)) fun v => h _
    simp only [cnt]; omega
theorem cnt_take (m d) (P : List Bool → Prop) : cnt (m + d) (fun v => P (v.take m)) = 2 ^ d * cnt m P := by
  induction m generalizing P with
  | zero =>
    simp only [List.take_zero, Nat.zero_add]
    by_cases h : P []
    · rw [cnt_true fun _ _ => h]; simp [cnt, h]
    · rw [cnt_false fun _ _ => h]; simp [cnt, h]
  | succ m ih =>
    rw [show m + 1 + d = (m + d) + 1 by omega]
    simp only [cnt, List.take_succ_cons]
    rw [ih fun v => P (false :: v), ih fun v => P (true :: v)]; ring

theorem late_eq {m t} (h : m ≤ t) : late m t + 2 ^ (t - m) * cnt m E = cnt t E := by
  have := cnt_and_not t E (fun v => E (v.take m)) fun v hv => hv.of_take m
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [cnt_take] at this
  rw [Nat.add_sub_cancel_left]; exact this
/-- `late m t` decreases when `m` increases. -/
theorem late_anti {m m' t} (h : m ≤ m') : late m' t ≤ late m t := by
  refine cnt_mono fun v _ hv => ⟨hv.1, fun k => hv.2 ?_⟩
  have := k.append ((v.take m').drop m)
  rwa [show v.take m = (v.take m').take m by rw [List.take_take, Nat.min_eq_left h], List.take_append_drop] at this

/-- The measure seen at stage `t`, a real number. -/
noncomputable def mu (t : ℕ) : ℝ := (cnt t E : ℝ) / 2 ^ t
theorem mu_late {m t} (h : m ≤ t) : (late m t : ℝ) = (mu t - mu m) * 2 ^ t := by
  have h1 := late_eq h
  have h2 : (late m t : ℝ) + 2 ^ (t - m) * cnt m E = cnt t E := by exact_mod_cast h1
  have h3 : (2 : ℝ) ^ t = 2 ^ (t - m) * 2 ^ m := by rw [← pow_add]; congr 1; omega
  unfold mu
  rw [sub_mul, div_mul_cancel₀ _ (by positivity), h3]
  field_simp
  linarith
theorem mu_mono : Monotone mu := by
  intro m t h
  have h1 := mu_late h
  have h2 : (0 : ℝ) ≤ late m t := Nat.cast_nonneg _
  by_contra hc
  have h3 : mu t - mu m < 0 := by linarith
  have := mul_neg_of_neg_of_pos h3 (show (0 : ℝ) < 2 ^ t by positivity)
  linarith
theorem mu_le_one (t) : mu t ≤ 1 := by
  unfold mu; rw [div_le_one (by positivity)]; exact_mod_cast cnt_le t E

/-- From some number on, every choice is cheap. -/
theorem cheap_eventually (p : List Bool) : ∃ M, ∀ m ≥ M, ∀ t ≥ m, Cheap p m t := by
  have hb : BddAbove (Set.range mu) := ⟨1, by rintro _ ⟨t, rfl⟩; exact mu_le_one t⟩
  have lim := tendsto_atTop_ciSup mu_mono hb
  have e : (0 : ℝ) < 1 / 4 ^ p.length := by positivity
  obtain ⟨M, hM⟩ := (Filter.eventually_atTop.1 (lim.eventually (lt_mem_nhds (sub_lt_self (⨆ i, mu i) e))))
  refine ⟨M, fun m hm t ht => ?_⟩
  have h1 := hM m hm
  have h2 := le_ciSup hb t
  have h3 : mu t - mu m < 1 / 4 ^ p.length := by linarith
  have h4 : (late m t : ℝ) * 4 ^ p.length < 2 ^ t := by
    rw [mu_late ht, mul_right_comm]
    have := mul_lt_mul_of_pos_right h3 (show (0 : ℝ) < 4 ^ p.length by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at this
    nlinarith [show (0 : ℝ) < 2 ^ t by positivity]
  unfold Cheap; exact_mod_cast h4

/-! ### The numbers tried by a row -/
theorem tried_le (p t) : tried p t ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => rw [tried]; split <;> omega
theorem tried_mono (p) {t t'} (h : t ≤ t') : tried p t ≤ tried p t' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => refine ih.trans ?_; rw [tried]; split <;> omega

theorem tape_length (p m s) : (tape p m s).length = p.length + (m + s) := by simp [tape]
theorem tape_add (p m s d) : tape p m (s + d) = tape p m s ++ List.replicate d true := by
  unfold tape; rw [List.replicate_add]; simp only [List.append_assoc]
theorem E_tape_mono {p m s s'} (h : s ≤ s') (k : E (tape p m s)) : E (tape p m s') := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [tape_add]; exact k.append _

/-- If `p` stops on every number, the row `p` chooses some number. -/
theorem chooses_of_total {p} (h : ∀ m, ∃ s, E (tape p m s)) : ∃ t, Chooses p t := by
  by_contra hn
  have hn : ∀ t, ¬ Chooses p t := fun t ht => hn ⟨t, ht⟩
  have up : ∀ m, ∃ t, tried p t = m := by
    intro m
    induction m with
    | zero => exact ⟨0, rfl⟩
    | succ m ih =>
      obtain ⟨t, ht⟩ := ih
      by_contra hc
      have stay : ∀ d, tried p (t + d) = m := by
        intro d
        induction d with
        | zero => exact ht
        | succ d ih =>
          have h1 : tried p (t + d + 1) ≠ m + 1 := fun e => hc ⟨_, e⟩
          rw [tried, ih] at h1
          rw [← Nat.add_assoc, tried, ih]
          split <;> simp_all
      obtain ⟨s, hs⟩ := h m
      have h2 := stay (m + s)
      have h3 := stay (m + s + 1)
      have h4 : E (tape p m (t + (m + s) - m)) := E_tape_mono (by omega) hs
      have h5 := hn (t + (m + s))
      unfold Chooses at h5
      rw [h2] at h5
      rw [← Nat.add_assoc, tried, h2, ite_eq_left ⟨h4, fun k => h5 ⟨h4, k⟩⟩] at h3
      omega
  obtain ⟨M, hM⟩ := cheap_eventually p
  obtain ⟨t, ht⟩ := up M
  obtain ⟨t', ht'⟩ := up (M + 1)
  have key : ∀ d, tried p (t + d) = M ∨ ∃ u, tried p u = M ∧ E (tape p M (u - M)) := by
    intro d
    induction d with
    | zero => exact .inl ht
    | succ d ih =>
      rcases ih with ih | ih
      · by_cases hE : E (tape p M (t + d - M))
        · exact .inr ⟨_, ih, hE⟩
        · left; rw [← Nat.add_assoc, tried, ih, ite_eq_right fun k => hE k.1]
      · exact .inr ih
  have hlt : t < t' := by
    by_contra hc
    have := tried_mono p (not_lt.1 hc); omega
  rcases key (t' - t) with h1 | ⟨u, h1, h2⟩
  · rw [show t + (t' - t) = t' by omega] at h1; omega
  · refine hn u ⟨by rw [h1]; exact h2, ?_⟩
    rw [h1]; exact hM M le_rfl u (by have := tried_le p u; omega)

end H0
