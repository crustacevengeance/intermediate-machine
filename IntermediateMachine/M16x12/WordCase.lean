import IntermediateMachine.M16x12.WordStage
import IntermediateMachine.M16x12.Cases
/-! The case where the left side holds only ruler letters and the right side is `0^n f^J`. -/

namespace M16x12Word
open IntermediateMachine Mach Relation
open M16x12 (M Decide Overflowing startCfg it_add)
open M16x12Half (D ds view nf strip Rd Pg Ovf one swR iL fa_app fa_rep strip_app)
open M16x12Half.D
open M16x12Over

theorem empty_field (W : List (Fin 12)) (J : ℕ) : DoneRun (OvfW W 0 J) := by
  have s1 := swR 0 (fun _ => 9) (List.replicate J 6) (fa_rep (by decide) _) (8 :: W) []
  have s2 := iL 14 (List.replicate J 9) (fa_rep (by decide) _) (8 :: W) [9]
  simp only [List.append_nil, List.map_replicate, List.reverse_replicate] at s1
  refine ⟨_, ?_, .inl (?_ : ds (Lt 14 (8 :: W) ((List.replicate J 9).reverse ++ [9])) = none)⟩
  · simpa [OvfW] using s1.trans (one (b := Lt 14 (List.replicate J 9 ++ 8 :: W) [9]) rfl s2)
  · rfl

theorem outcome_view {W : List (Fin 12)} (hW : RW W) (n J : ℕ) {c : Cfg 16 11}
    (hc : view c = Rt 14 W (10 :: (List.replicate n 1 ++ List.replicate J 6))) : Outcome c := by
  have h0 : Rd (Rt 14 W (10 :: (List.replicate n 1 ++ List.replicate J 6))) (OvfW W n J) := one rfl .refl
  have key : DoneRun (OvfW W n J) → Outcome c := by
    rintro ⟨e, g1, g2⟩
    obtain ⟨m, hm⟩ := follow (h0.trans g1) c hc
    rcases g2 with g2 | g2
    · exact ⟨m, .inl (.inl (halting_view g2 hm))⟩
    · have := trapped_config g2 hm
      exact ⟨2 + m, .inl (.inr (.inl ⟨m, by omega, by rw [it_add, this]⟩))⟩
  rcases n with _ | n
  · exact key (empty_field W J)
  · rcases to_canonical (n := n + 1) (by omega) _ W J hW rfl with h | ⟨ρ, J', hρ, r⟩
    · exact key h
    · obtain ⟨m, hm⟩ := follow (h0.trans r) c hc
      exact transport (outcome_ovf hρ (Nat.zero_le _) hm)

theorem outcome_word {W : List (Fin 12)} (hW : ∀ s ∈ W, s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 11) (n J p p' : ℕ) :
    Outcome (14, W ++ List.replicate p 0, 10, List.replicate n 1 ++ (List.replicate J 6 ++ List.replicate p' 0)) := by
  refine outcome_view (W := W) hW n J ?_
  have a1 := strip_app W (fun s hs => by rcases hW s hs with rfl | rfl | rfl | rfl <;> decide) p
  have a2 := strip_app (10 :: (List.replicate n 1 ++ List.replicate J 6)) (by
    intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · decide
    · exact fa_app (P := (· ≠ 0)) (fa_rep (by decide) n) (fa_rep (by decide) J) s hs) p'
  simp only [List.cons_append, List.append_assoc] at a2
  simp only [view, a1, a2]

theorem mem_tw {p : Fin 12 → Bool} {a : Fin 12} : ∀ {L : List (Fin 12)}, a ∈ L.takeWhile p → p a = true
  | [], h => by simp at h
  | b :: L, h => by
    rw [List.takeWhile_cons] at h
    split at h
    · next hb =>
      rcases List.mem_cons.1 h with rfl | h
      · exact hb
      · exact mem_tw h
    · simp at h

theorem tw_rep (a : Fin 12) (R : List (Fin 12)) : ∃ n, R = List.replicate n a ++ R.dropWhile (· == a) := by
  refine ⟨(R.takeWhile (· == a)).length, ?_⟩
  conv_lhs => rw [← List.takeWhile_append_dropWhile (p := (· == a)) (l := R)]
  congr 1
  exact List.eq_replicate_of_mem fun b hb => by simpa using mem_tw hb

theorem outcome_ruler {c : Cfg 16 11} (hd : Overflowing c) (ha : ma c = 0) (hr : mr c = 0) : Outcome c := by
  obtain ⟨q, L, x, R⟩ := c
  obtain ⟨h1, h2⟩ := hd
  simp only at h1 h2
  subst h1 h2
  obtain ⟨p, hp⟩ := strip_eq (L.dropWhile estR) [] (List.length_eq_zero_iff.1 ha) (by simp)
  obtain ⟨n, hn⟩ := tw_rep 1 R
  obtain ⟨J, hJ⟩ := tw_rep 6 (R.dropWhile (· == 1))
  have h0 : ∀ s ∈ (R.dropWhile (· == 1)).dropWhile (· == 6), s = 0 := by
    intro s hs
    have := List.countP_eq_zero.1 (hr : ((R.dropWhile (· == 1)).dropWhile (· == 6)).countP (· != 0) = 0) s hs
    simpa using this
  have hz := List.eq_replicate_of_mem h0
  have eL : L = L.takeWhile estR ++ List.replicate p 0 := by
    conv_lhs => rw [← List.takeWhile_append_dropWhile (p := estR) (l := L), hp]
    rfl
  rw [eL, hn, hJ, hz]
  refine outcome_word (fun s hs => ?_) n J p _
  have := mem_tw hs
  simpa [estR, or_assoc] using this

def DecreaseI : Prop := ∀ c, Overflowing c → ¬ (ma c = 0 ∧ mr c = 0) → ∀ m, 1 ≤ m → Overflowing (it M m c) → (∀ j, 1 ≤ j → j < m → ¬ Overflowing (it M j c)) →
  mu (it M m c) < mu c ∨ Outcome (it M m c)

theorem afterA_ofI (h12 : M16x12.ReachesA) (hb : DecreaseI) : M16x12.AfterA := by
  intro c
  refine WellFounded.induction (InvImage.wf mu wellFounded_lt) (C := fun c => Overflowing c → Outcome c) c ?_
  intro c ih hc
  by_cases hp : ma c = 0 ∧ mr c = 0
  · exact outcome_ruler hc hp.1 hp.2
  · obtain ⟨m0, h | h⟩ := h12 (it M 1 c)
    · exact transport ⟨m0, .inl h⟩
    · have ex : ∃ m, 1 ≤ m ∧ Overflowing (it M m c) := ⟨m0 + 1, by omega, by rw [it_add]; exact h⟩
      classical
      obtain ⟨m1, m2⟩ := Nat.find_spec ex
      have m3 : ∀ j, 1 ≤ j → j < Nat.find ex → ¬ Overflowing (it M j c) := fun j hj hl hd => Nat.find_min ex hl ⟨hj, hd⟩
      rcases hb c hc hp _ m1 m2 m3 with h | h
      · exact transport (ih _ h m2)
      · exact transport h

theorem decreaseI_of (h3 : Decrease3) (h4 : Decrease4) : DecreaseI := by
  intro c hc hp m m1 m2 m3
  have hs : Following c := by
    by_cases ha : ma c = 0
    · exact h4 c hc ha fun hr => hp ⟨ha, hr⟩
    · exact h3 c hc ha
  rcases hs m m1 m2 m3 with h | h | ⟨m', h⟩
  · exact .inl h
  · exact .inr (cleanOvf_end h)
  · exact .inr ⟨m', .inl h⟩

theorem afterA_of2 (h12 : M16x12.ReachesA) (h3 : Decrease3) (h4 : Decrease4) : M16x12.AfterA := afterA_ofI h12 (decreaseI_of h3 h4)
theorem sorting_of2 (h12 : M16x12.ReachesA) (h3 : Decrease3) (h4 : Decrease4) : M16x12.Sorting := M16x12.sorting_of h12 (afterA_of2 h12 h3 h4)
end M16x12Word
