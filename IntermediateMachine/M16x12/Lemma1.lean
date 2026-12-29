import IntermediateMachine.M16x12.Stage
import IntermediateMachine.M16x12.Frame
import IntermediateMachine.M22x18.Stability
/-! Lemma 1: from every canonical start the machine halts if and only if the pair is in `A`. -/

namespace M16x12Half
open D Relation IntermediateMachine
open M22x18 (Cell Cmd parse round roundDel runGo cap text sp xRun ajout Bon Reste q0 suiv acts S Mprice inp A
  JO fin_iff Tous tous_iff suiv_ok cap_app acts_ge acts_zero S_zero S_one M_mono price_two)

theorem del_ge {n : ℕ} (h : Cmd.del ∈ parse (text n)) : 4 ≤ n := by
  by_contra hn
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> revert h <;> simp [text, parse]

def JK (n t J : ℕ) : Prop := JO n t J ∧ (2 ≤ n → 1 ≤ t → Cmd.del ∉ parse (text n) → J = 1)

theorem entry {n t J : ℕ} (h : JK n t J) : 0 < t → 2 ≤ n → 1 ≤ J + S t n := by
  intro ht hn
  by_cases hd : Cmd.del ∈ parse (text n)
  · rcases Nat.lt_or_ge t 2 with h1 | h2
    · have := (h.1 hn).1 (by omega); omega
    · have := M22x18.PB.S_pos (del_ge hd) h2; omega
  · have := h.2 hn ht hd; omega

theorem step_stage {ρ n t J} (hn : 1 ≤ n) (hρ : true ∈ ρ) (ht : t ≤ cap ρ) (hJ : JK n t J) (ha : ¬ acts n t) :
    ∃ J', JK n (suiv ρ t).2 J' ∧ ∃ b, ds (Ovf ρ n (J + S t n) t) = some b ∧
      (Tous (ρ.findIdx id) n (suiv ρ t).2 → b ⟶* Ovf (suiv ρ t).1 n (J' + S (suiv ρ t).2 n) (suiv ρ t).2) ∧
      (¬ Tous (ρ.findIdx id) n (suiv ρ t).2 → ∃ e, b ⟶* e ∧ Pg e) := by
  have f := finalRunStage (ρ := ρ) (J := J + S t n) hn ht (entry hJ)
  have hnone : runGo (parse (text n)) (q0 n (J + S t n)) 0 0 t = none := by
    rw [← fin_iff hn hJ.1] at ha; simpa using ha
  rw [hnone] at f
  obtain ⟨J', h1, h2, h3, b, hb, r1⟩ := f
  obtain ⟨o1, o2, o3⟩ := suiv_ok hρ ht
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  have e := stageX (n := n) o3 o1 (2 ^ n - n - 1) n J' (by omega)
  rw [o2] at e
  refine ⟨J', ⟨?_, fun hn2 _ hd => h3 hn2 hd⟩, b, hb, fun h => r1.trans (e.1 h), fun h => ?_⟩
  · intro hn2
    unfold suiv
    split
    · refine ⟨fun h => ?_, fun h hd => h2 (by simp only at h; omega) hd⟩
      rw [h1 (by simpa using h), q0, ite_eq_right (by omega)]; rfl
    · exact ⟨fun h => by simp at h, fun h => by simp at h⟩
  · simp only [Tous, not_forall] at h
    obtain ⟨y, hy, h⟩ := h
    obtain ⟨e1, g1, g2⟩ := e.2 ⟨y, hy, h⟩
    exact ⟨e1, r1.trans g1, g2⟩

theorem halting {n m t1 : ℕ} (hn : 1 ≤ n) (h1 : acts n t1) (h2 : ∀ t' < t1, ¬ acts n t') (hp : Mprice t1 n < m)
    (ρ : List Bool) (t J : ℕ) (hρ : true ∈ ρ) (hm : ρ.findIdx id = m) (ht : t ≤ cap ρ) (htt : t ≤ t1) (hJ : JK n t J) :
    H (Ovf ρ n (J + S t n) t) := by
  by_cases e : t = t1
  · subst e
    have f := finalRunStage (ρ := ρ) (J := J + S t n) hn ht (entry hJ)
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 ((fin_iff hn hJ.1).2 h1)
    rw [hz] at f; obtain ⟨e, f1, f2⟩ := f
    exact (H_red f1).2 (H_stop f2)
  · obtain ⟨J', j, b, hb, g, _⟩ := step_stage hn hρ ht hJ (h2 t (by omega))
    obtain ⟨o1, o2, o3⟩ := suiv_ok hρ ht
    have le : (suiv ρ t).2 ≤ t1 := by unfold suiv; split <;> simp; omega
    have tous : Tous (ρ.findIdx id) n (suiv ρ t).2 := by
      rw [hm]; exact (tous_iff (by omega)).2 (lt_of_le_of_lt (M_mono n le) hp)
    rw [H_step hb, H_red (g tous)]
    exact halting hn h1 h2 hp _ _ J' o1 (o2.trans hm) o3 le j
termination_by (t1 - cap ρ, cap ρ - t)
decreasing_by
  unfold suiv
  split
  · exact Prod.Lex.right _ (by simp only; omega)
  · exact Prod.Lex.left _ _ (by simp only [cap_app]; omega)

theorem suit_D {n J : ℕ} (hn : 1 ≤ n) (ρ : List Bool) (hρ : true ∈ ρ) : H (Ovf ρ n J 0) ↔ A (n, ρ.findIdx id) := by
  have e0 : Ovf ρ n J 0 = Ovf ρ n (J + S 0 n) 0 := by rw [S_zero]; rfl
  have j0 : JK n 0 J := ⟨fun _ => ⟨by simp, by simp⟩, fun _ h => by omega⟩
  constructor
  · intro h
    by_contra hA
    revert h
    rw [e0]
    refine never (fun d => ∃ ρ' t J', true ∈ ρ' ∧ ρ'.findIdx id = ρ.findIdx id ∧ t ≤ cap ρ' ∧ JK n t J' ∧
      Tous (ρ.findIdx id) n t ∧ d = Ovf ρ' n (J' + S t n) t) ?_ _
      ⟨ρ, 0, J, hρ, rfl, Nat.zero_le _, j0, fun y _ T d h => by simp [xRun, M22x18.haltsBy, runGo] at h, rfl⟩
    rintro a ⟨ρ', t, J', h1, h2, h3, h4, h5, rfl⟩
    have na : ¬ acts n t := by
      intro ha
      obtain ⟨g1, g2⟩ := acts_ge ha
      apply hA
      have pos := price_two n t g1 g2
      have hm : 0 < ρ.findIdx id := by
        by_contra hm
        have : Mprice t n ≤ 0 := by
          refine Finset.sup_le fun y hy => ?_
          cases hr : xRun y t with
          | none => simp
          | some z => have := h5 y hy z.1 z.2 hr; omega
        omega
      classical
      have hex : ∃ t, acts n t := ⟨t, ha⟩
      have hf := Nat.find_spec hex
      refine ⟨by simp only; omega, Nat.find hex, by have := (acts_ge hf).2; omega, hf, fun t' _ h => Nat.find_min hex h, ?_⟩
      exact lt_of_le_of_lt (M_mono n (Nat.find_min' hex ha)) ((tous_iff hm).1 h5)
    obtain ⟨J2, j, b, hb, g1, g2⟩ := step_stage hn h1 h3 h4 na
    obtain ⟨o1, o2, o3⟩ := suiv_ok h1 h3
    rw [h2] at g1 g2 o2
    by_cases ht : Tous (ρ.findIdx id) n (suiv ρ' t).2
    · exact .inr ⟨b, _, hb, g1 ht, _, _, J2, o1, o2, o3, j, ht, rfl⟩
    · obtain ⟨e', k1, k2⟩ := g2 ht
      exact .inl (by rw [H_step hb, H_red k1]; exact k2.not_H)
  · rintro ⟨_, t1, h0, h1, h2, h3⟩
    rw [e0]
    refine halting hn h1 (fun t' h h' => ?_) h3 ρ 0 J hρ rfl (Nat.zero_le _) (Nat.zero_le _) j0
    exact h2 t' (by have := (acts_ge h').2; omega) h h'

theorem strip_zeros (p : ℕ) : strip (List.replicate p 0) = [] := by
  induction p with
  | zero => rfl
  | succ p ih => rw [List.replicate_succ, strip, ih]; rfl
theorem strip_app (w : List (Fin 12)) (h : ∀ s ∈ w, s ≠ 0) (p : ℕ) : strip (w ++ List.replicate p 0) = w := by
  induction w with
  | nil => exact strip_zeros p
  | cons s w ih => rw [List.cons_append, strip, ih fun s hs => h s (by simp [hs]), push_ne (h s (by simp))]
theorem rul_zero (ρ : List Bool) : rul ρ 0 0 = ρ.map fun x => bif x then 11 else 8 := by
  induction ρ with
  | nil => rfl
  | cons b ρ ih => cases b <;> simp [rul, ih]

theorem followsTable : M16x12.FollowsTable := by
  intro ρ k J p p' hρ
  have e : view (M16x12.startCfg ρ k J p p') = Ovf ρ (k + 1) J 0 := by
    have e1 := strip_app (8 :: ρ.map fun x => bif x then 11 else 8) (by
      intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · decide
      · obtain ⟨b, _, rfl⟩ := List.mem_map.1 hs; cases b <;> decide) p
    have e2 := strip_app (1 :: (List.replicate k 1 ++ List.replicate J 6)) (by
      intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · decide
      · exact fa_app (P := (· ≠ 0)) (fa_rep (by decide) k) (fa_rep (by decide) J) s hs) p'
    rw [Ovf, rul_zero, List.replicate_succ, List.cons_append, ← e1, ← e2]
    simp only [view, M16x12.startCfg, List.cons_append, List.append_assoc]
  rw [view_halts, e]
  exact suit_D (by omega) ρ hρ

end M16x12Half
