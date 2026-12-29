import IntermediateMachine.M16x12.OverflowStep
/-! The same on the machine: from a clean overflow the run is decided or reaches a canonical start. -/

namespace M16x12Over
open IntermediateMachine Mach Relation
open M16x12 (M Decide Overflowing startCfg it_add)
open M16x12Half (D ds view nf strip Rd Pg Ovf rul strip_app fa_app fa_rep)
open M16x12Half.D
open M22x18 (cap)

def CleanOvf (c : Cfg 16 11) : Prop := ∃ (ρ : List Bool) (t n J p p' : ℕ), true ∈ ρ ∧ t ≤ cap ρ ∧
  c = (14, rul ρ 0 t ++ List.replicate p 0, 10, List.replicate (n + 1) 1 ++ (List.replicate J 6 ++ List.replicate p' 0))

theorem rul_ne (ρ : List Bool) : ∀ (T t : ℕ), ∀ s ∈ rul ρ T t, s ≠ 0 := by
  induction ρ with
  | nil => intro T t s hs; simp [rul] at hs
  | cons b ρ ih =>
    intro T t s hs
    cases b with
    | true =>
      rcases List.mem_cons.1 hs with rfl | hs
      · decide
      · exact ih _ _ s hs
    | false =>
      rcases T with _ | T
      · rcases t with _ | t
        · rcases List.mem_cons.1 hs with rfl | hs
          · decide
          · exact ih _ _ s hs
        · rcases List.mem_cons.1 hs with rfl | hs
          · decide
          · exact ih _ _ s hs
      · rcases List.mem_cons.1 hs with rfl | hs
        · decide
        · exact ih _ _ s hs

def Outcome (c : Cfg 16 11) : Prop := ∃ m, Decide c m ∨ ∃ ρ k J p p', true ∈ ρ ∧ it M m c = startCfg ρ k J p p'

theorem transport {c : Cfg 16 11} {m : ℕ} (h : Outcome (it M m c)) : Outcome c := by
  obtain ⟨m', h | ⟨ρ, k, J, p, p', hρ, h⟩⟩ := h
  · exact ⟨m' + m, .inl (M16x12.decide_add h)⟩
  · exact ⟨m' + m, .inr ⟨ρ, k, J, p, p', hρ, by rw [it_add]; exact h⟩⟩

theorem outcome_ovf {ρ : List Bool} {n J t : ℕ} (hρ : true ∈ ρ) (ht : t ≤ cap ρ) {c : Cfg 16 11}
    (hc : view c = Ovf ρ (n + 1) J t) : Outcome c := by
  rcases to_zero (n := n + 1) (by omega) (cap ρ - t) ρ J t hρ ht rfl with ⟨e, g1, g2⟩ | ⟨ρ', J', h1, g⟩
  · obtain ⟨m, hm⟩ := follow g1 c hc
    rcases g2 with g2 | g2
    · exact ⟨m, .inl (.inl (halting_view g2 hm))⟩
    · have := trapped_config g2 hm
      exact ⟨2 + m, .inl (.inr (.inl ⟨m, by omega, by rw [it_add, this]⟩))⟩
  · obtain ⟨m, hm⟩ := follow g c hc
    obtain ⟨p, p', e⟩ := start_view (ρ := ρ') (n := n) (J := J') hm
    exact ⟨m, .inr ⟨ρ', n, J', p, p', h1, e⟩⟩

theorem cleanOvf_end {c : Cfg 16 11} (h : CleanOvf c) : Outcome c := by
  obtain ⟨ρ, t, n, J, p, p', hρ, ht, rfl⟩ := h
  refine transport (m := 1) ?_
  have e1 : it M 1 (14, rul ρ 0 t ++ List.replicate p 0, 10, List.replicate (n + 1) 1 ++ (List.replicate J 6 ++ List.replicate p' 0))
      = (0, 8 :: (rul ρ 0 t ++ List.replicate p 0), 1, List.replicate n 1 ++ (List.replicate J 6 ++ List.replicate p' 0)) := by
    apply it_one
    rw [List.replicate_succ]; rfl
  rw [e1]
  apply outcome_ovf hρ ht
  have a1 := strip_app (8 :: rul ρ 0 t) (by
    intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · decide
    · exact rul_ne ρ 0 t s hs) p
  have a2 := strip_app (1 :: (List.replicate n 1 ++ List.replicate J 6)) (by
    intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · decide
    · exact fa_app (P := (· ≠ 0)) (fa_rep (by decide) n) (fa_rep (by decide) J) s hs) p'
  rw [Ovf, List.replicate_succ, List.cons_append, ← a1, ← a2]
  simp only [view, List.cons_append, List.append_assoc]
end M16x12Over
