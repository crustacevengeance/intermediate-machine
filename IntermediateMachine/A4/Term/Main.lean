import IntermediateMachine.A4.Term.Loop
/-! # The 650-bit lambda term, on every bit string
`outcome_zeros`: on the text of a tree followed by `m` zeros, the term has a weak head normal form iff the pair is in `A₄`.
`term_halting_intermediate`, at the end: the halting set of the term over ALL finite bit strings has intermediate degree. -/
namespace A4.Term
open A3.Term
open A4.Rows (chg price acts price_mono price_pos mem_pair)
open PoC (lg)
open IntermediateMachine (Intermediate)

/-- row number of a tree -/
abbrev row (τ : Tree) : ℕ := τ.put 1
theorem h_row (τ j t) : mach.h (row τ) j t = true ↔ HaltsWithin (start τ j) t := by
  obtain ⟨h1, h2⟩ := read_text τ
  rw [mach_h, h2]; exact and_iff_right h1
theorem changes_iff (τ k) : changes τ.len k ↔ chg mach (row τ) k := by
  constructor
  · rintro ⟨t, h1, h2, h3⟩
    refine ⟨row t, ?_, ?_, (h_row _ _ _).2 h2, fun k' hk => ?_⟩
    · show row t < 2 ^ 2 ^ lg (row τ)
      rw [lg_put]; exact put_lt h1
    · rw [mach_w, (read_text t).2, lg_put]; exact ⟨(read_text t).1, h1⟩
    · rw [← Bool.not_eq_true, h_row]; exact h3 k' hk
  · rintro ⟨y, _, h1, h2, h3⟩
    rw [mach_w, lg_put] at h1
    refine ⟨tree y, h1.2, ((mach_h _ _ _).1 h2).2, fun k' hk h => ?_⟩
    have := h3 k' hk
    rw [← Bool.not_eq_true, mach_h] at this
    exact this ⟨h1.1, h⟩
theorem chg_zero (τ) : chg mach (row τ) 0 := (changes_iff _ _).1 (X_change (len_pos τ))
theorem acts_iff (τ t) : acts mach (row τ) t ↔
    HaltsWithin (start τ (price mach (row τ) (t + 1) - 1)) (t + 1 - price mach (row τ) (t + 1)) := h_row _ _ _

/-- a change that is not allowed by the word `q` -/
def Bad (τ : Tree) (q : List Bool) (t : ℕ) : Prop := chg mach (row τ) t ∧ q[t]? ≠ some false

/-- The state of the loop at tick `t`. -/
def AtTick (τ : Tree) (q : List Bool) (t : ℕ) (A : St) : Prop :=
  ∃ c, Loop τ q t c (fun i => chg mach (row τ) (t + i)) A ∧
    (chg mach (row τ) t ∨ ∀ s, HaltsWithin c s ↔ HaltsWithin (start τ (price mach (row τ) t - 1)) (t + 1 - price mach (row τ) t + s))

theorem atTick {τ q t A} (h : AtTick τ q t A) :
    (¬ Bad τ q t → (acts mach (row τ) t → Halts A) ∧ (¬ acts mach (row τ) t → Fut1 A (AtTick τ q (t + 1)))) ∧
    (Bad τ q t → (Halts A ↔ q[t]? = some true ∧ t + 1 = q.length)) := by
  obtain ⟨c, h1, h2⟩ := h
  obtain ⟨a1, a2, a3, a4⟩ := loop_turn h1
  simp only [Nat.add_zero] at a1 a2 a3 a4
  have hg : (fun i => chg mach (row τ) (t + (i + 1))) = fun i => chg mach (row τ) (t + 1 + i) := by
    funext i; rw [show t + (i + 1) = t + 1 + i by omega]
  rw [hg] at a1 a2
  have p1 := price_pos (t := t) (chg_zero τ)
  have p2 := Rows.price_le (M := mach) (row τ) (t + 1)
  constructor
  · intro hb
    -- the run continued during this tick
    have key : ∀ c', (∀ s, HaltsWithin c' s ↔ HaltsWithin (start τ (price mach (row τ) (t + 1) - 1))
        (t + 1 - price mach (row τ) (t + 1) + s)) →
        ((HaltsWithin c' 0 → Halts A) ∧ (¬ HaltsWithin c' 0 → ∃ c'', (∀ s, HaltsWithin c' (s + 1) ↔ HaltsWithin c'' s) ∧
          Fut1 A (Loop τ q (t + 1) c'' fun i => chg mach (row τ) (t + 1 + i)))) →
        (acts mach (row τ) t → Halts A) ∧ (¬ acts mach (row τ) t → Fut1 A (AtTick τ q (t + 1))) := by
      intro c' e k
      rw [acts_iff, ← Nat.add_zero (t + 1 - _), ← e]
      refine ⟨k.1, fun h0 => ?_⟩
      obtain ⟨c'', h3, n, h4⟩ := k.2 h0
      refine ⟨n, c'', h4, .inr fun s => ?_⟩
      rw [← h3, e, show t + 1 + 1 - price mach (row τ) (t + 1) + s = t + 1 - price mach (row τ) (t + 1) + (s + 1) by omega]
    by_cases hc : chg mach (row τ) t
    · have hq : q[t]? = some false := by_contra fun h => hb ⟨hc, h⟩
      refine key (start τ t) (fun s => ?_) (a2 hc hq)
      rw [show price mach (row τ) (t + 1) = t + 1 by rw [price, ite_eq_left hc]]; simp
    · refine key c (fun s => ?_) (a1 hc)
      rw [h2.resolve_left hc, show price mach (row τ) (t + 1) = price mach (row τ) t by rw [price, ite_eq_right hc]]
  · rintro ⟨hc, hq⟩
    rcases e : q[t]? with _ | _ | _
    · exact ⟨fun h => absurd h (a3 hc e), fun h => by simp at h⟩
    · exact absurd e hq
    · rw [a4 hc e]; simp

/-- how a run ends -/
def EndsAt (τ : Tree) (q : List Bool) (t : ℕ) : Prop := (∀ t' < t, ¬ Bad τ q t' ∧ ¬ acts mach (row τ) t') ∧
  ((¬ Bad τ q t ∧ acts mach (row τ) t) ∨ (Bad τ q t ∧ q[t]? = some true ∧ t + 1 = q.length))

theorem ends_of_halts {τ q} : ∀ n t A, AtTick τ q t A → (∀ t' < t, ¬ Bad τ q t' ∧ ¬ acts mach (row τ) t') → Final (run n A) →
    ∃ t', EndsAt τ q t' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t A h hp hn
    by_cases hb : Bad τ q t
    · exact ⟨t, hp, .inr ⟨hb, ((atTick h).2 hb).1 ⟨n, hn⟩⟩⟩
    by_cases ha : acts mach (row τ) t
    · exact ⟨t, hp, .inl ⟨hb, ha⟩⟩
    · obtain ⟨i, hi⟩ := ((atTick h).1 hb).2 ha
      cases n with
      | zero => obtain ⟨_, h, _⟩ := h; exact absurd hn (loop_not_final h)
      | succ n =>
        refine ih (n + 1 - (i + 1)) (by omega) (t + 1) _ hi (fun t' h' => ?_) (final_sub hn)
        rcases Nat.lt_succ_iff_lt_or_eq.1 h' with h' | rfl
        · exact hp t' h'
        · exact ⟨hb, ha⟩
theorem halts_of_ends {τ q} : ∀ d t A, AtTick τ q t A → EndsAt τ q (t + d) → Halts A := by
  intro d
  induction d with
  | zero =>
    rintro t A h ⟨_, ⟨hb, ha⟩ | ⟨hb, hq⟩⟩
    · exact ((atTick h).1 hb).1 ha
    · exact ((atTick h).2 hb).2 hq
  | succ d ih =>
    intro t A h he
    obtain ⟨hb, ha⟩ := he.1 t (by omega)
    obtain ⟨i, hi⟩ := ((atTick h).1 hb).2 ha
    obtain ⟨n, hn⟩ := ih (t + 1) _ hi (by rwa [show t + 1 + d = t + (d + 1) by omega])
    exact ⟨i + 1 + n, by rwa [run_add]⟩

theorem listTerm_closed' (l) : FreeBelow 0 (listTerm l) := listTerm_closed l
abbrev HaltsOn (w : List Bool) : Prop := HasWHNF (.app mainTerm (listTerm w))
theorem halts_iff_ends (τ q) : HaltsOn (text τ ++ q) ↔ ∃ t, EndsAt τ q t := by
  rw [HaltsOn, halts_app mainTerm_closed (listTerm_closed _)]
  obtain ⟨i, hi⟩ := main_start τ q (start τ 0)
  have h0 : AtTick τ q 0 (run i (.mk mainTerm [], [.mk (listTerm (text τ ++ q)) []])) := by
    refine ⟨start τ 0, ?_, .inl (chg_zero τ)⟩
    have : (fun i => chg mach (row τ) (0 + i)) = changes τ.len := by
      funext i; rw [Nat.zero_add]; exact (propext (changes_iff τ i)).symm
    rw [this]; exact hi
  rw [Fut.halts_iff ⟨i, rfl⟩]
  constructor
  · rintro ⟨k, hk⟩; exact ends_of_halts k 0 _ h0 (fun _ h => absurd h (Nat.not_lt_zero _)) hk
  · rintro ⟨t, h⟩; exact halts_of_ends t 0 _ h0 (by rwa [Nat.zero_add])

/-! ### The words with a change at a position where `q` has a 1 -/
/-- `t` is the first change of the row `x` at a position where `q` has a 1, and the row has not acted before. -/
def Dead (x : ℕ) (q : List Bool) (t : ℕ) : Prop := (chg mach x t ∧ q.getD t false = true) ∧
  ∀ t' < t, ¬ (acts mach x t' ∨ (chg mach x t' ∧ q.getD t' false = true))

theorem getD_true {q : List Bool} {t} : q.getD t false = true ↔ q[t]? = some true := by
  rw [List.getD]; rcases q[t]? with _ | _ | _ <;> simp
theorem lt_of_getD {q : List Bool} {t} (h : q.getD t false = true) : t < q.length :=
  (List.getElem?_eq_some_iff.1 (getD_true.1 h)).1

theorem outcome_dead {τ q t} (h : Dead (row τ) q t) : HaltsOn (text τ ++ q) ↔ t + 1 = q.length := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hb : Bad τ q t := ⟨h1, by rw [getD_true.1 h2]; simp⟩
  rw [halts_iff_ends]
  constructor
  · rintro ⟨t1, h4, h5⟩
    rcases lt_trichotomy t1 t with h | rfl | h
    · rcases h5 with ⟨_, h5⟩ | ⟨h5, h6, _⟩
      · exact absurd (.inl h5) (h3 _ h)
      · exact absurd (.inr ⟨h5.1, getD_true.2 h6⟩) (h3 _ h)
    · exact h5.elim (fun h => absurd hb h.1) fun h => h.2.2
    · exact absurd hb (h4 _ h).1
  · intro h
    refine ⟨t, fun t' ht => ⟨fun hb' => ?_, fun ha => h3 _ ht (.inl ha)⟩, .inr ⟨hb, getD_true.1 h2, h⟩⟩
    refine h3 _ ht (.inr ⟨hb'.1, getD_true.2 ?_⟩)
    have hl : t' < q.length := by omega
    have := hb'.2
    rw [List.getElem?_eq_getElem hl] at this ⊢
    rcases e : q[t'] with _ | _
    · rw [e] at this; exact absurd rfl this
    · rfl

theorem chg_lt_price {n c t : ℕ} (h : chg mach n c) (hc : c ≤ t) : c + 1 ≤ price mach n (t + 1) := by
  have : price mach n (c + 1) = c + 1 := by rw [price, ite_eq_left h]
  exact this ▸ price_mono (by omega)
theorem price_spec (n : ℕ) : ∀ t, price mach n t = 0 ∨ ∃ c < t, chg mach n c ∧ price mach n t = c + 1 := by
  intro t
  induction t with
  | zero => exact .inl rfl
  | succ t ih =>
    by_cases h : chg mach n t
    · exact .inr ⟨t, by omega, h, by rw [price, ite_eq_left h]⟩
    · rw [price, ite_eq_right h]
      exact ih.imp id fun ⟨c, h1, h2⟩ => ⟨c, by omega, h2⟩

open Classical in
theorem outcome_alive {τ q} (h : ∀ t, ¬ Dead (row τ) q t) : HaltsOn (text τ ++ q) ↔ Nat.pair (row τ) q.length ∈ A₄ := by
  rw [halts_iff_ends]
  unfold A₄
  rw [mem_pair]
  -- there is no change at a position with a 1 before the first act
  have key : ∀ t, (∀ t' < t, ¬ acts mach (row τ) t') → ∀ t' ≤ t, ¬ (chg mach (row τ) t' ∧ q.getD t' false = true) := by
    intro t ha t' ht hb
    have hex : ∃ t, chg mach (row τ) t ∧ q.getD t false = true := ⟨t', hb⟩
    have hm := Nat.find_min' hex hb
    exact h _ ⟨Nat.find_spec hex, fun s hs k => k.elim (ha s (by omega)) (Nat.find_min hex hs)⟩
  constructor
  · rintro ⟨t, h1, h2⟩
    have hk := key t fun t' ht => (h1 t' ht).2
    rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3, _⟩
    · refine ⟨t, h3, ?_⟩
      rcases price_spec (row τ) (t + 1) with e | ⟨c, hc, hg, e⟩
      · omega
      · have : q[c]? = some false := by
          by_contra hq
          rcases Nat.lt_succ_iff_lt_or_eq.1 hc with h | rfl
          · exact (h1 c h).1 ⟨hg, hq⟩
          · exact h2 ⟨hg, hq⟩
        have := (List.getElem?_eq_some_iff.1 this).1
        omega
    · exact absurd ⟨h2.1, getD_true.2 h3⟩ (hk t le_rfl)
  · rintro ⟨t, h1, h2⟩
    have hex : ∃ t, acts mach (row τ) t := ⟨t, h1⟩
    have hm := Nat.find_min' hex h1
    have ha : ∀ t' < Nat.find hex, ¬ acts mach (row τ) t' := fun t' => Nat.find_min hex
    have hb : ∀ t' ≤ Nat.find hex, ¬ Bad τ q t' := by
      rintro t' ht ⟨hc, hq⟩
      have h3 := chg_lt_price hc (ht.trans hm)
      have hl : t' < q.length := by omega
      refine key _ ha t' ht ⟨hc, getD_true.2 ?_⟩
      rw [List.getElem?_eq_getElem hl] at hq ⊢
      rcases e : q[t'] with _ | _
      · rw [e] at hq; exact absurd rfl hq
      · rfl
    exact ⟨Nat.find hex, fun t' ht => ⟨hb t' ht.le, ha t' ht⟩, .inl ⟨hb _ le_rfl, Nat.find_spec hex⟩⟩

/-- On the text of `τ` followed by `m` zeros, the term halts iff `(row τ, m) ∈ A₄`. -/
theorem outcome_zeros (τ : Tree) (m : ℕ) : HaltsOn (text τ ++ List.replicate m false) ↔ Nat.pair (row τ) m ∈ A₄ := by
  have := outcome_alive (τ := τ) (q := List.replicate m false) fun t h => by
    have := getD_true.1 h.1.2
    simp [List.getElem?_replicate] at this
  rwa [List.length_replicate] at this
end A4.Term
