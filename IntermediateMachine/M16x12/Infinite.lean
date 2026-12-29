import IntermediateMachine.M16x12.Cases
import IntermediateMachine.M16x12.Elimination
/-! The sorting lemma by contradiction: a bad run overflows infinitely often and is never clean at an overflow. -/

namespace M16x12Over
open IntermediateMachine Mach
open M16x12 (M Decide Overflowing startCfg it_add decide_add)

def Bad (c : Cfg 16 11) : Prop :=
  Overflowing c ∧ (∀ m, ¬ Decide c m) ∧ (∀ m, Overflowing (it M m c) → ¬ CleanOvf (it M m c)) ∧ ∀ m, ∃ m', m ≤ m' ∧ Overflowing (it M m' c)

def NoBad : Prop := ∀ c, ¬ Bad c

theorem not_outcome_decided {c : Cfg 16 11} (h : ¬ Outcome c) (m : ℕ) : ¬ Decide c m := fun hd => h ⟨m, .inl hd⟩

theorem afterA_of_noBad (h12 : M16x12.ReachesA) (hs : NoBad) : M16x12.AfterA := by
  intro c hc
  by_contra h
  have h' : ¬ Outcome c := h
  refine hs c ⟨hc, not_outcome_decided h', fun m _ hp => h' (transport (cleanOvf_end hp)), fun m => ?_⟩
  obtain ⟨m0, hd | hd⟩ := h12 (it M (m + 1) c)
  · exact absurd (decide_add hd) (not_outcome_decided h' _)
  · exact ⟨m0 + (m + 1), by omega, by rw [it_add]; exact hd⟩

theorem bad_following {c : Cfg 16 11} (h : Bad c) {m : ℕ} (hm : Overflowing (it M m c)) : Bad (it M m c) := by
  obtain ⟨_, h2, h3, h4⟩ := h
  refine ⟨hm, fun m' hd => h2 _ (decide_add hd), fun m' hd => ?_, fun m' => ?_⟩
  · rw [← it_add] at hd ⊢; exact h3 _ hd
  · obtain ⟨k, hk, hd⟩ := h4 (m' + m)
    exact ⟨k - m, by omega, by rw [← it_add, Nat.sub_add_cancel (by omega)]; exact hd⟩

theorem noBad_of_decrease (hb : Decrease) : NoBad := by
  intro c
  refine WellFounded.induction (InvImage.wf mu wellFounded_lt) (C := fun c => ¬ Bad c) c ?_
  intro c ih hm
  obtain ⟨hc, h2, h3, h4⟩ := hm
  have ex : ∃ m, 1 ≤ m ∧ Overflowing (it M m c) := by obtain ⟨m, h, hd⟩ := h4 1; exact ⟨m, h, hd⟩
  classical
  obtain ⟨m1, m2⟩ := Nat.find_spec ex
  have m3 : ∀ j, 1 ≤ j → j < Nat.find ex → ¬ Overflowing (it M j c) := fun j hj hl hd => Nat.find_min ex hl ⟨hj, hd⟩
  rcases hb c hc (h3 0 hc) _ m1 m2 m3 with h | h | ⟨m', h⟩
  · exact ih _ h (bad_following ⟨hc, h2, h3, h4⟩ m2)
  · exact h3 _ m2 h
  · exact h2 _ (decide_add h)

theorem bad_run {c : Cfg 16 11} (h : Bad c) : Elim.Run M (fun n => it M n c) ∧ Elim.NoLoop (fun n => it M n c) := by
  obtain ⟨_, h2, _, _⟩ := h
  constructor
  · intro n
    show step M (it M n c) = some (it M (n + 1) c)
    cases hs : step M (it M n c) with
    | none => exact absurd (.inl hs) (h2 n)
    | some d => rw [Nat.add_comm, it_add, it_one _ hs]
  · intro i j hij e
    exact h2 j (.inr (.inl ⟨i, hij, e⟩))

theorem bad_not_drift {c : Cfg 16 11} (h : Bad c) (n : ℕ) : ¬ M16x12.Drifts (it M n c) := fun hm => h.2.1 n (.inr (.inr hm))
end M16x12Over
