import IntermediateMachine.Degree.SetA
/-! The heart of incompleteness: the price argument, on the concrete set `A`.
No randomness here. `c` is a fixed watcher program, read on the inputs `y < n^4`. -/
namespace PoC

def Act (n t : ℕ) : Prop := halts n (price n t) t
/-- `t` is the first time at which row `n` acts. -/
def First (n t : ℕ) : Prop := Act n t ∧ ∀ t' < t, ¬ Act n t'
/-- The watchers of row `n` that have halted by time `t`. -/
def seen (c n t : ℕ) : Finset ℕ := (Finset.range (n ^ 4)).filter fun y => halts c y t

theorem price_le (n t : ℕ) : price n t ≤ t := by
  induction t with
  | zero => simp [price]
  | succ t ih => unfold price; split <;> omega

theorem price_mono {n t t' : ℕ} (h : t ≤ t') : price n t ≤ price n t' := by
  induction t', h using Nat.le_induction with
  | base => rfl
  | succ t' _ ih =>
    have := price_le n t'
    show _ ≤ if New n t' then t' + 1 else price n t'
    split <;> omega

theorem not_halts_zero (c y : ℕ) : ¬ halts c y 0 := by
  simp [halts, Nat.Partrec.Code.evaln]

/-- Every witness that has halted by time `t` had already halted by time `price n t`. -/
theorem cover {n c y t : ℕ} (hc : c < n) (hy : y < n ^ 4) (h : halts c y t) :
    halts c y (price n t) := by
  induction t with
  | zero => exact absurd h (not_halts_zero c y)
  | succ t ih =>
    show halts c y (if New n t then t + 1 else price n t)
    split
    · exact h
    · next hn =>
      refine ih (by_contra fun h' => hn ⟨c, hc, y, hy, h, h'⟩)

/-- `A` can be read at the first time of action. -/
theorem A_iff_first (n m : ℕ) : A (n, m) ↔ ∃ t, First n t ∧ price n t ≤ m := by
  classical
  constructor
  · rintro ⟨t, h, hm⟩
    have hex : ∃ t, Act n t := ⟨t, h⟩
    refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun t' h' => Nat.find_min hex h'⟩, ?_⟩
    exact le_trans (price_mono (Nat.find_min' hex h)) hm
  · rintro ⟨t, h, hm⟩
    exact ⟨t, h.1, hm⟩

/-- A late and cheap action: no watcher has halted between `s₀` and this time. -/
theorem seen_eq {c n m s₀ t : ℕ} (hc : c < n) (hm : m ≤ s₀) (hs : s₀ ≤ t)
    (hp : price n t ≤ m) : seen c n t = seen c n s₀ := by
  ext y
  simp only [seen, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨hy, h⟩ => ⟨hy, halts_mono (hp.trans hm) (cover hc hy h)⟩,
    fun ⟨hy, h⟩ => ⟨hy, halts_mono hs h⟩⟩

/-- PRICE ARGUMENT. Let `φ` be an information read from the watchers (the high half of Omega).
If `φ` at time `s₀` is the true value `v`, and if row `n` is not exceptional
(`φ` at the first time of action is not `v`), then `A (n,m)` is decided by looking at the times `≤ s₀`. -/
theorem price_argument {β : Type*} {c n m s₀ : ℕ} (φ : Finset ℕ → β) (v : β)
    (hc : c < n) (hm : m ≤ s₀) (hv : φ (seen c n s₀) = v)
    (good : ∀ t, First n t → φ (seen c n t) ≠ v) :
    A (n, m) ↔ ∃ t ≤ s₀, First n t ∧ price n t ≤ m := by
  rw [A_iff_first]
  constructor
  · rintro ⟨t, h, hp⟩
    rcases le_total t s₀ with hts | hts
    · exact ⟨t, hts, h, hp⟩
    · exact absurd (by rw [seen_eq hc hm hts hp, hv]) (good t h)
  · rintro ⟨t, _, h, hp⟩
    exact ⟨t, h, hp⟩

end PoC
