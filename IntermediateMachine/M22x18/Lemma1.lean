import IntermediateMachine.M22x18.Stage
import IntermediateMachine.M22x18.Frame
/-! LEMMA 1: from every general canonical start, the 22 x 18 table halts iff (n, m) ∈ A. -/
namespace M22x18
open D Relation IntermediateMachine

theorem runGo_dead {n : ℕ} (hd : Cmd.del ∉ parse (text n)) (q : List Cell) (hq : q ≠ []) (t : ℕ) :
    runGo (parse (text n)) q 0 0 t = none := runGo_no_del _ hd t q 0 0 hq
theorem q0_ne (n J) : q0 n J ≠ [] := by unfold q0; split <;> simp [List.replicate_succ]

theorem not_acts_one (n : ℕ) : ¬ acts n 1 := by
  intro h
  have h1 : inp 1 n = 1 := by simp [inp]
  unfold acts finalRun at h
  rw [h1, lemma1c_final (text n) 1 (le_refl 1)] at h
  simp at h
theorem acts_zero (n : ℕ) : ¬ acts n 0 := by simp [acts, finalRun, haltsBy, runGo]
theorem S_zero (n : ℕ) : S 0 n = 0 := by simp [S, xRun, haltsBy, runGo]
theorem S_one (n : ℕ) : S 1 n = 0 := by simp [S, xRun, lemma1c_x]
theorem acts_del {n t} (h : acts n t) : Cmd.del ∈ parse (text n) := by
  by_contra hd
  have := runGo_dead hd (Cell.spec :: List.replicate (inp t n) Cell.tok) (by simp) t
  simp [acts, finalRun, haltsBy, this] at h
theorem acts_ge {n t} (h : acts n t) : 4 ≤ n ∧ 2 ≤ t := by
  constructor
  · have := acts_del h
    by_contra hn
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> revert this <;> simp [text, parse]
  · by_contra ht
    have : t = 0 ∨ t = 1 := by omega
    rcases this with rfl | rfl
    · exact acts_zero n h
    · exact not_acts_one n h

/-- leftover cells at the beginning of stage `t` -/
def JO (n t J : ℕ) : Prop := 2 ≤ n → (t = 1 → J = 1) ∧ (2 ≤ t → Cmd.del ∈ parse (text n) → J = 0)

theorem fin_iff {n t J} (hn : 1 ≤ n) (h : JO n t J) : (runGo (parse (text n)) (q0 n (J + S t n)) 0 0 t).isSome ↔ acts n t := by
  by_cases hd : Cmd.del ∈ parse (text n)
  · have h2 : 2 ≤ n := by
      by_contra h2
      obtain rfl : n = 1 := by omega
      simp [text, parse] at hd
    obtain ⟨j1, j2⟩ := h h2
    rcases t with _ | _ | t
    · simp [runGo, acts_zero]
    · have : J + S 1 n = inp 1 n := by rw [j1 rfl, S_one]; simp [inp]
      rw [this, q0, ite_eq_right (by omega)]; rfl
    · have : J + S (t + 1 + 1) n = inp (t + 1 + 1) n := by rw [j2 (by omega) hd]; simp [inp]
      rw [this, q0, ite_eq_right (by omega)]; rfl
  · rw [runGo_dead hd _ (q0_ne _ _)]
    exact ⟨fun h => by simp at h, fun h => absurd (acts_del h) hd⟩

/-- all X-runs of the stage pass the price test -/
def Tous (m n t : ℕ) : Prop := ∀ y ∈ X n, Bon m t y

theorem suiv_ok {ρ t} (hρ : true ∈ ρ) (ht : t ≤ cap ρ) :
    true ∈ (suiv ρ t).1 ∧ (suiv ρ t).1.findIdx id = ρ.findIdx id ∧ (suiv ρ t).2 ≤ cap (suiv ρ t).1 := by
  unfold suiv
  split
  · exact ⟨hρ, rfl, by simpa⟩
  · refine ⟨by simp, ?_, by simp⟩
    have h := List.findIdx_lt_length_of_exists (p := id) ⟨true, hρ, rfl⟩
    simp only [List.findIdx_append, h, ite_true]
theorem cap_app (ρ) : cap (ρ ++ [true, false]) = cap ρ + 1 := by
  induction ρ with
  | nil => rfl
  | cons b ρ ih => cases b <;> simp [cap, ih]

/-- from one stage to the next -/
theorem pas_etape {ρ n t J} (hn : 1 ≤ n) (hρ : true ∈ ρ) (ht : t ≤ cap ρ) (hJ : JO n t J) (ha : ¬ acts n t) :
    ∃ J', JO n (suiv ρ t).2 J' ∧ ∃ b, dc (Ovf ρ n (J + S t n) t) = some b ∧
      (Tous (ρ.findIdx id) n (suiv ρ t).2 → ∃ e, b ⟶* e ∧ e ⟶* Ovf (suiv ρ t).1 n (J' + S (suiv ρ t).2 n) (suiv ρ t).2 ∧
        (Large e t ∨ Large e (suiv ρ t).2)) ∧
      (¬ Tous (ρ.findIdx id) n (suiv ρ t).2 → ∃ e, b ⟶* e ∧ Pg e) := by
  have f := finale (ρ := ρ) (J := J + S t n) hn ht
  have hnone : runGo (parse (text n)) (q0 n (J + S t n)) 0 0 t = none := by
    rw [← fin_iff hn hJ] at ha; simpa using ha
  rw [hnone] at f
  obtain ⟨J', h1, h2, b, e0, hb, r0, r1, r2⟩ := f
  obtain ⟨o1, o2, o3⟩ := suiv_ok hρ ht
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  have e := etapeX (n := n) o3 o1 (2 ^ n - n - 1) n J' (by omega)
  rw [o2] at e
  refine ⟨J', ?_, b, hb, fun h => ?_, fun h => ?_⟩
  · intro hn2
    unfold suiv
    split
    · refine ⟨fun h => ?_, fun h hd => h2 (by simp only at h; omega) hd⟩
      rw [h1 (by simpa using h), q0, ite_eq_right (by omega)]; rfl
    · exact ⟨fun h => by simp at h, fun h => by simp at h⟩
  · obtain ⟨e1, g1, g2, g3⟩ := e.1 h
    by_cases h1 : n = 1
    · exact ⟨e0, r0, r1.trans (g1.trans g2), .inl (r2 h1)⟩
    · refine ⟨e1, r0.trans (r1.trans g1), g2, .inr (g3 ?_)⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have : k < 2 ^ k := Nat.lt_two_pow_self
      rw [pow_add]; omega
  · simp only [Tous, not_forall] at h
    obtain ⟨y, hy, h⟩ := h
    obtain ⟨e1, g1, g2⟩ := e.2 ⟨y, hy, h⟩
    exact ⟨e1, r0.trans (r1.trans g1), g2⟩

theorem tous_iff {m n t} (hm : 0 < m) : Tous m n t ↔ Mprice t n < m := by
  unfold Mprice
  rw [Finset.sup_lt_iff (by simpa using hm)]
  refine forall₂_congr fun y _ => ?_
  unfold Bon
  cases xRun y t with
  | none => simp [hm]
  | some z => obtain ⟨T, d⟩ := z; simp

/-- the first action stage exists and costs less than `m`: the machine halts -/
theorem arret {n m t1 : ℕ} (hn : 1 ≤ n) (h1 : acts n t1) (h2 : ∀ t' < t1, ¬ acts n t') (hp : Mprice t1 n < m)
    (ρ : List Bool) (t J : ℕ) (hρ : true ∈ ρ) (hm : ρ.findIdx id = m) (ht : t ≤ cap ρ) (htt : t ≤ t1) (hJ : JO n t J) :
    H (Ovf ρ n (J + S t n) t) := by
  by_cases e : t = t1
  · subst e
    have f := finale (ρ := ρ) (J := J + S t n) hn ht
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 ((fin_iff hn hJ).2 h1)
    rw [hz] at f; obtain ⟨e, f1, _, f2⟩ := f
    exact (H_red f1).2 (H_stop f2)
  · obtain ⟨J', j, b, hb, g, _⟩ := pas_etape hn hρ ht hJ (h2 t (by omega))
    obtain ⟨o1, o2, o3⟩ := suiv_ok hρ ht
    have le : (suiv ρ t).2 ≤ t1 := by unfold suiv; split <;> simp; omega
    have tous : Tous (ρ.findIdx id) n (suiv ρ t).2 := by
      rw [hm]; exact (tous_iff (by omega)).2 (lt_of_le_of_lt (M_mono n le) hp)
    obtain ⟨e', g1, g2, _⟩ := g tous
    rw [H_step (dc_ds hb), H_red (g1.trans g2)]
    exact arret hn h1 h2 hp _ _ J' o1 (o2.trans hm) o3 le j
termination_by (t1 - cap ρ, cap ρ - t)
decreasing_by
  unfold suiv
  split
  · exact Prod.Lex.right _ (by simp only; omega)
  · exact Prod.Lex.left _ _ (by simp only [cap_app]; omega)

theorem suit_D {n J : ℕ} (hn : 1 ≤ n) (ρ : List Bool) (hρ : true ∈ ρ) : H (Ovf ρ n J 0) ↔ A (n, ρ.findIdx id) := by
  have e0 : Ovf ρ n J 0 = Ovf ρ n (J + S 0 n) 0 := by rw [S_zero]; rfl
  have j0 : JO n 0 J := fun _ => ⟨by simp, by simp⟩
  constructor
  · intro h
    by_contra hA
    revert h
    rw [e0]
    refine never (fun d => ∃ ρ' t J', true ∈ ρ' ∧ ρ'.findIdx id = ρ.findIdx id ∧ t ≤ cap ρ' ∧ JO n t J' ∧
      Tous (ρ.findIdx id) n t ∧ d = Ovf ρ' n (J' + S t n) t) ?_ _
      ⟨ρ, 0, J, hρ, rfl, Nat.zero_le _, j0, fun y _ T d h => by simp [xRun, haltsBy, runGo] at h, rfl⟩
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
    obtain ⟨J2, j, b, hb, g1, g2⟩ := pas_etape hn h1 h3 h4 na
    obtain ⟨o1, o2, o3⟩ := suiv_ok h1 h3
    rw [h2] at g1 g2 o2
    by_cases ht : Tous (ρ.findIdx id) n (suiv ρ' t).2
    · obtain ⟨e', k1, k2, _⟩ := g1 ht
      exact .inr ⟨b, _, hb, k1.trans k2, _, _, J2, o1, o2, o3, j, ht, rfl⟩
    · obtain ⟨e', k1, k2⟩ := g2 ht
      exact .inl (by rw [H_step (dc_ds hb), H_red k1]; exact k2.not_H)
  · rintro ⟨_, t1, h0, h1, h2, h3⟩
    rw [e0]
    refine arret hn h1 (fun t' h h' => ?_) h3 ρ 0 J hρ rfl (Nat.zero_le _) (Nat.zero_le _) j0
    exact h2 t' (by have := (acts_ge h').2; omega) h h'

/-! ### back to the real machine -/
theorem strip_zeros (p : ℕ) : strip (List.replicate p 0) = [] := by
  induction p with
  | zero => rfl
  | succ p ih => rw [List.replicate_succ, strip, ih]; rfl
theorem strip_app (w : List (Fin 18)) (h : ∀ s ∈ w, s ≠ 0) (p : ℕ) : strip (w ++ List.replicate p 0) = w := by
  induction w with
  | nil => exact strip_zeros p
  | cons s w ih => rw [List.cons_append, strip, ih fun s hs => h s (by simp [hs]), push_ne (h s (by simp))]
theorem rul_zero (ρ : List Bool) : rul ρ 0 0 = ρ.map fun x => bif x then 9 else 6 := by
  induction ρ with
  | nil => rfl
  | cons b ρ ih => cases b <;> simp [rul, ih]

/-- LEMMA 1. -/
theorem suit : Suit := by
  intro ρ k J p p' hρ
  have e : view (depart ρ k J p p') = Ovf ρ (k + 1) J 0 := by
    have e1 := strip_app (11 :: ρ.map fun x => bif x then 9 else 6) (by
      intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · decide
      · obtain ⟨b, _, rfl⟩ := List.mem_map.1 hs; cases b <;> decide) p
    have e2 := strip_app (1 :: (List.replicate k 1 ++ List.replicate J 12)) (by
      intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · decide
      · exact fa_app (P := (· ≠ 0)) (fa_rep (by decide) k) (fa_rep (by decide) J) s hs) p'
    rw [Ovf, rul_zero, List.replicate_succ, List.cons_append, ← e1, ← e2]
    simp only [view, depart, List.cons_append, List.append_assoc]
  rw [view_halts, e]
  exact suit_D (by omega) ρ hρ

def Intermediaire : Prop := REPred (· ∈ HaltSet M) ∧ ¬ ComputablePred (· ∈ HaltSet M) ∧
  TuringReducible (IntermediateMachine.chi (HaltSet M)) (IntermediateMachine.chi IntermediateMachine.K) ∧ ¬ TuringReducible (IntermediateMachine.chi IntermediateMachine.K) (IntermediateMachine.chi (HaltSet M))
/-- what remains after Lemma 1: `Trie` and `DegreA` -/
theorem table_intermediaire' (h2 : Trie) (h3 : DegreA) : Intermediaire := table_intermediaire suit h2 h3
end M22x18
