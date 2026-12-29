import IntermediateMachine.M20x18.Contact
import IntermediateMachine.M22x18.Frame
import IntermediateMachine.M20x18.Table
/-! THE WEAK MACHINE, part 3: every configuration is sorted; link with the set `A`. -/
namespace M22x18
open D Relation IntermediateMachine Mach
namespace Fb

theorem zero15 (ρ : List Bool) (J : ℕ) : ∃ e, Ovf ρ 0 J 0 ⟶* e ∧ okd e = true ∧ ds e = none ∧ st e ≠ 19 := by
  have a := swR 9 (fun _ => 16) (List.replicate J 12) (fa_rep (by decide) J) (11 :: rul ρ 0 0) []
  rw [List.append_nil, List.map_replicate, List.reverse_replicate] at a
  refine ⟨_, a.trans (one (b := Rt 16 (16 :: (List.replicate J 16 ++ 11 :: rul ρ 0 0)) []) rfl
    (one (b := Lt 15 (16 :: (List.replicate J 16 ++ 11 :: rul ρ 0 0)) []) rfl (one (b := Lt 15 (List.replicate J 16 ++ 11 :: rul ρ 0 0) [16]) rfl
    (iL 15 _ (fa_rep (by decide) J) _ _)))), rfl, rfl, by simp [st]⟩

theorem S0_nil (a d) : S0 [] a d = d := by cases d <;> simp [S0, sal]

theorem inc0W {XR : List (Fin 18)} {w : List (Fin 18)} (hw : Dg w) {ρ} (hρ : true ∈ ρ) (J a0) (hR : XR = [] ∨ hd XR ≠ 0)
    (g : Good (S0 XR (a0 + 1) (Lt 15 (List.replicate J 12 ++ (w ++ 10 :: rul ρ 0 0)) []))) :
    BW (wv (S0 XR (a0 + 1) (Lt 15 (List.replicate J 12 ++ (w ++ 10 :: rul ρ 0 0)) []))) := by
  have i : Inv [] XR _ 0 (Lt 15 (List.replicate J 12 ++ (w ++ 10 :: rul ρ 0 0)) []) (a0 + 1) 1 :=
    ⟨.inl (by omega), .inl (by omega), ⟨10, by simp [wd], rfl⟩, fun _ => rfl, fun h => absurd rfl h⟩
  have p : P XR _ 0 _ _ := ⟨_, _, i, .inl ⟨g, .refl⟩⟩
  rcases Prun hR (brut ρ J _ w le_rfl hw) p with h | p
  · exact h.1.bw
  rcases Nat.eq_zero_or_pos w.length with h0 | h0
  · rw [h0] at p
    obtain ⟨e, f1, f2, f3, f4⟩ := zero15 ρ J
    rcases Prun hR f1 p with h | p
    · exact h.1.bw
    · exact (Pstop hR p f3 f2 f4).bw
  · by_cases hX : XR = []
    · obtain ⟨a, _, _, _, r⟩ := Pexact p (by simp [Ovf, st])
      refine ⟨_, r, .inr (.inr ⟨ρ, w.length - 1, J, hρ, ?_⟩)⟩
      subst hX; rw [S0_nil, Nat.sub_add_cancel h0]
    · have e0 : Ovf ρ w.length J 0 = Ovf ρ w.length (J + S 0 w.length) 0 := by rw [S_zero]; rfl
      rw [e0] at p
      exact contactW hR h0 hX ρ 0 J hρ (Nat.zero_le _) (fun _ => ⟨by simp, by simp⟩) p (Nat.zero_le _)

/-- after a cut at the edge -/
theorem bordW {R} (g : Good (Rt 21 [9, 6] R)) (nR : nrm R) : BW (wv (Rt 21 [9, 6] R)) := by
  rcases balN [] R nR [true, false] (by simp) with h | ⟨ρ, M22x18, n2, hρ, h⟩
  · exact h.bw g
  obtain ⟨r1, g1⟩ := runM h g
  refine .of r1 ?_
  rcases balQ (rul ρ 0 0 ++ []) M22x18 n2 [] (by intro s hs; simp at hs) with h | ⟨w, J, R4, hw, n4, h⟩
  · exact h.bw g1
  obtain ⟨r2, g2⟩ := runM h g1
  refine .of r2 ?_
  obtain ⟨a0, XR, e, hR⟩ := dec n4
  have e2 : Lt 15 (List.replicate J 12 ++ (w ++ 10 :: (rul ρ 0 0 ++ []))) (push 0 R4) =
      S0 XR (a0 + 1) (Lt 15 (List.replicate J 12 ++ (w ++ 10 :: rul ρ 0 0)) []) := by
    rw [e, push0_gp]; simp [S0, sal]
  rw [e2] at g2 ⊢
  exact inc0W hw hρ J a0 hR g2

theorem c4nD {q L R} (h1 : nrm L) (h2 : nrm R) : nD (c4 (Rt q L R)) := ⟨h1, h2.tail⟩
theorem nrm9 {L} (h : nrm L) : nrm (9 :: L) := h.push 9

theorem triA : ∀ N x, Good x → nD (c4 x) → Ai x → mu (wd x) ≤ N → BW (wv x) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro x g hn ha hN
    rcases triW x g hn with h | ⟨e, r, g', hn', hm, ha', h1, h2⟩
    · exact h
    refine .of r ?_
    have ha' := ha' ha
    cases e with
    | Rt q L R => exact absurd h1 ha'
    | Lt q L R =>
      simp only [st, rd] at h1 h2; subst h1
      cases L with
      | nil => exact .of (.single (cutE R)) (bordW (cutE_good g') hn'.2)
      | cons s L =>
        simp only [hd_cons] at h2; subst h2
        have hL : L ≠ [] := by rintro rfl; exact absurd (show clr 0 = true from g'.w) (by decide)
        have hlt : mu (wd (Rt 21 (9 :: L) R)) < N := lt_of_lt_of_le (mu_lt R.reverse L (ash_br R (ha' rfl)).rev) (hm.trans hN)
        exact .of (.single (cutI L R)) (ih _ hlt _ (cut_good hL (wl_tail R hL g'.w) (by decide)) (c4nD (nrm9 hn'.1) hn'.2) (by simp [Ai]) le_rfl)

/-- every configuration is sorted -/
theorem triT (x : D) (g : Good x) (hn : nD (c4 x)) : BW (wv x) := by
  rcases triW x g hn with h | ⟨e, r, g', hn', _, _, h1, h2⟩
  · exact h
  refine .of r ?_
  cases e with
  | Rt q L R =>
    simp only [st, rd] at h1 h2; subst h1
    have hL : L ≠ [] := by rintro rfl; exact clr0 (show clr (hd R) = true from g'.w) h2
    exact .of (.single (cutR L R h2)) (triA _ _ (cut_good hL g'.w (by decide)) (c4nD (nrm9 hn'.1) hn'.2) (by simp [Ai]) le_rfl)
  | Lt q L R =>
    simp only [st, rd] at h1 h2; subst h1
    cases L with
    | nil => exact .of (.single (cutE R)) (bordW (cutE_good g') hn'.2)
    | cons s L =>
      simp only [hd_cons] at h2; subst h2
      have hL : L ≠ [] := by rintro rfl; exact absurd (show clr 0 = true from g'.w) (by decide)
      exact .of (.single (cutI L R)) (triA _ _ (cut_good hL (wl_tail R hL g'.w) (by decide)) (c4nD (nrm9 hn'.1) hn'.2) (by simp [Ai]) le_rfl)

/-! ### link with `A` -/
theorem wl_all : ∀ (L R : List (Fin 18)), L ≠ [] → (∀ s ∈ L, clr s = true) → wl L R
  | [], _, h, _ => absurd rfl h
  | [s], _, _, h => h s (by simp)
  | _ :: b :: L, R, _, h => wl_all (b :: L) R (by simp) fun s hs => h s (by simp [hs])
theorem rul_clr (ρ T t) : ∀ s ∈ rul ρ T t, clr s = true := by
  induction ρ generalizing T t with
  | nil => simp [rul]
  | cons b ρ ih => cases b <;> cases T <;> cases t <;> intro s hs <;> simp only [rul, List.mem_cons] at hs <;>
      (rcases hs with rfl | hs <;> [rfl; exact ih _ _ s hs])
theorem ovf_P {ρ n J t} (hρ : true ∈ ρ) : P [] 0 0 (wv (Ovf ρ n J t)) (Ovf ρ n J t) := by
  have ne : rul ρ 0 t ≠ [] := by
    intro h; have := congrArg List.length h; rw [rul_len] at this
    have := List.length_pos_of_mem hρ; simp_all
  refine ⟨1, 1, ⟨.inl le_rfl, .inl le_rfl, ⟨11, by simp [Ovf, wd], rfl⟩, fun h => absurd rfl h, fun h => absurd rfl h⟩, .inl ?_⟩
  rw [S0_nil]
  exact ⟨⟨wl_cons _ _ ne (wl_all _ [] ne (rul_clr ρ 0 t)), trivial, by simp [Ovf, st]⟩, .refl⟩
theorem clean {a0 d e} (h : d ⟶* e) (p : P [] 0 0 a0 d) : P [] 0 0 a0 e := (Prun (.inl rfl) h p).resolve_left fun h => h.2 rfl
theorem exact0 {a0 d} (p : P [] 0 0 a0 d) (h : st d ≠ 19 ∧ st d ≠ 20 ∧ st d ≠ 21) : Good d ∧ RW a0 (wv d) := by
  obtain ⟨a, _, _, g, r⟩ := Pexact p h; rw [S0_nil] at g r; exact ⟨g, r⟩
theorem EW.hw {a} (h : EW a) : HW a := by obtain ⟨e, h1, h2⟩ := h; exact (HW_red h1).2 (HW_stop h2)

theorem arretW {n m t1 : ℕ} (hn : 1 ≤ n) (h1 : acts n t1) (h2 : ∀ t' < t1, ¬ acts n t') (hp : Mprice t1 n < m)
    (ρ : List Bool) (t J : ℕ) (hρ : true ∈ ρ) (hm : ρ.findIdx id = m) (ht : t ≤ cap ρ) (htt : t ≤ t1) (hJ : JO n t J) :
    HW (wv (Ovf ρ n (J + S t n) t)) := by
  by_cases e : t = t1
  · subst e
    obtain ⟨e, f1, f2, f3, f4⟩ := finale13 (ρ := ρ) (J := J + S t n) hn ht ((fin_iff hn hJ).2 h1)
    exact (Pstop (.inl rfl) (clean f1 (ovf_P hρ)) f3 f2 f4).hw
  · obtain ⟨J', j, b, hb, g, _⟩ := pas_etape hn hρ ht hJ (h2 t (by omega))
    obtain ⟨o1, o2, o3⟩ := suiv_ok hρ ht
    have le : (suiv ρ t).2 ≤ t1 := by unfold suiv; split <;> simp; omega
    have tous : Tous (ρ.findIdx id) n (suiv ρ t).2 := by
      rw [hm]; exact (tous_iff (by omega)).2 (lt_of_le_of_lt (M_mono n le) hp)
    obtain ⟨e', g1, g2, _⟩ := g tous
    rw [HW_red (exact0 (clean (one hb (g1.trans g2)) (ovf_P hρ)) (by simp [Ovf, st])).2]
    exact arretW hn h1 h2 hp _ _ J' o1 (o2.trans hm) o3 le j
termination_by (t1 - cap ρ, cap ρ - t)
decreasing_by
  unfold suiv
  split
  · exact Prod.Lex.right _ (by simp only; omega)
  · exact Prod.Lex.left _ _ (by simp only [cap_app]; omega)

theorem pgW {a0 e} (p : P [] 0 0 a0 e) (h : Pg e) : ¬ HW a0 := by
  obtain ⟨L, R, s, hs, rfl⟩ := h
  obtain ⟨g, r⟩ := exact0 p (by simp [st])
  rw [HW_red r]
  refine boW_not (boW g (.inr ⟨rfl, .inr ⟨rfl, ?_⟩⟩))
  rcases hs with rfl | rfl <;> simp [c4]

theorem suitW {n J : ℕ} (hn : 1 ≤ n) (ρ : List Bool) (hρ : true ∈ ρ) : HW (wv (Ovf ρ n J 0)) ↔ A (n, ρ.findIdx id) := by
  have e0 : Ovf ρ n J 0 = Ovf ρ n (J + S 0 n) 0 := by rw [S_zero]; rfl
  have j0 : JO n 0 J := fun _ => ⟨by simp, by simp⟩
  constructor
  · intro h
    by_contra hA
    revert h
    rw [e0]
    refine neverW (fun d => ∃ ρ' t J', true ∈ ρ' ∧ ρ'.findIdx id = ρ.findIdx id ∧ t ≤ cap ρ' ∧ JO n t J' ∧
      Tous (ρ.findIdx id) n t ∧ d = wv (Ovf ρ' n (J' + S t n) t)) ?_ _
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
    have p0 := ovf_P (ρ := ρ') (n := n) (J := J' + S t n) (t := t) h1
    have pb := clean (one hb .refl) p0
    obtain ⟨g0, -⟩ := exact0 p0 (by simp [Ovf, st])
    obtain ⟨gb, sb, _⟩ := stepG g0 (by simp [Ovf, st]) (dc_ds hb)
    have pb' : P [] 0 0 (wv b) b := by
      obtain ⟨a, b', i, _⟩ := pb
      exact ⟨a, b', i, .inl (by rw [S0_nil]; exact ⟨gb, .refl⟩)⟩
    by_cases ht : Tous (ρ.findIdx id) n (suiv ρ' t).2
    · obtain ⟨e', k1, k2, _⟩ := g1 ht
      exact .inr ⟨wv b, _, sb, (exact0 (clean (k1.trans k2) pb') (by simp [Ovf, st])).2, _, _, J2, o1, o2, o3, j, ht, rfl⟩
    · obtain ⟨e', k1, k2⟩ := g2 ht
      exact .inl (by rw [HW_step sb]; exact pgW (clean k1 pb') k2)
  · rintro ⟨_, t1, h0, h1, h2, h3⟩
    rw [e0]
    refine arretW hn h1 (fun t' h h' => ?_) h3 ρ 0 J hρ rfl (Nat.zero_le _) (Nat.zero_le _) j0
    exact h2 t' (by have := (acts_ge h').2; omega) h h'
end Fb
end M22x18
