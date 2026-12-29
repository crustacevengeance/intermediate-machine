import IntermediateMachine.M16x12.Lemma1
import IntermediateMachine.M16x12.Steps
/-! Bridge between the half tapes and the raw configurations. -/

namespace M16x12Over
open IntermediateMachine Mach Relation
open M16x12 (M Decide Overflowing startCfg it_add)
open M16x12Half (D ds view nf strip push hd view_step ds_nf Rd Pg)
open M16x12Half.D

theorem it_one (c : Cfg 16 11) {c' : Cfg 16 11} (h : step M c = some c') : it M 1 c = c' := by
  show (step M c).getD c = c'; rw [h]; rfl

theorem follow {d d' : D} (h : Rd d d') : ∀ c : Cfg 16 11, view c = nf d → ∃ m, view (it M m c) = nf d' := by
  induction h using ReflTransGen.head_induction_on with
  | refl => intro c hc; exact ⟨0, hc⟩
  | @head a b e _ ih =>
    intro c hc
    have := view_step c
    rw [hc, ds_nf, e] at this
    cases hs : step M c with
    | none => rw [hs] at this; cases this
    | some c1 =>
      rw [hs] at this
      obtain ⟨m, hm⟩ := ih c1 (Option.some.inj this)
      exact ⟨m + 1, by rw [it_add, it_one c hs]; exact hm⟩

theorem halting_view {d : D} (h : ds d = none) {c : Cfg 16 11} (hc : view c = nf d) : step M c = none := by
  have := view_step c
  rw [hc, ds_nf, h] at this
  cases hs : step M c with
  | none => rfl
  | some => rw [hs] at this; cases this

theorem strip_cons {x a : Fin 12} {R T : List (Fin 12)} (ha : a ≠ 0) (h : strip (x :: R) = a :: T) : x = a ∧ strip R = T := by
  rw [strip] at h
  unfold push at h
  split at h
  · cases h
  · exact List.cons.inj h

theorem strip_eq : ∀ (L w : List (Fin 12)), strip L = w → (∀ s ∈ w, s ≠ 0) → ∃ p, L = w ++ List.replicate p 0
  | [], w, h, _ => ⟨0, by rw [← h]; rfl⟩
  | y :: L, [], h, _ => by
    rw [strip] at h
    unfold push at h
    split at h
    · next h1 =>
      obtain ⟨p, hp⟩ := strip_eq L [] (by assumption) (by simp)
      exact ⟨p + 1, by rw [hp]; rfl⟩
    · cases h
  | y :: L, a :: w, h, hw => by
    obtain ⟨rfl, h2⟩ := strip_cons (hw a (by simp)) h
    obtain ⟨p, hp⟩ := strip_eq L w h2 (fun s hs => hw s (by simp [hs]))
    exact ⟨p, by rw [hp]; rfl⟩

theorem trapped_config {e : D} (he : Pg e) {c : Cfg 16 11} (hc : view c = nf e) : it M 2 c = c := by
  obtain ⟨L, R, s, hs, rfl⟩ := he
  obtain ⟨q, L', x, R'⟩ := c
  have h1 : q = 6 ∧ strip (x :: R') = 11 :: s :: R := by
    simp only [view, nf, hd, List.tail] at hc
    injection hc with a b c
    exact ⟨a, by rw [c]; rfl⟩
  obtain ⟨rfl, h2⟩ := h1
  obtain ⟨rfl, h3⟩ := strip_cons (by decide) h2
  cases R' with
  | nil => rcases hs with rfl | rfl <;> cases h3
  | cons y R'' =>
    obtain ⟨rfl, -⟩ := strip_cons (by rcases hs with rfl | rfl <;> decide) h3
    rcases hs with rfl | rfl <;> rfl

theorem start_view {ρ : List Bool} {n J : ℕ} {c : Cfg 16 11}
    (hc : view c = Rt 0 (8 :: M16x12Half.rul ρ 0 0) (List.replicate (n + 1) 1 ++ List.replicate J 6)) :
    ∃ p p', c = startCfg ρ n J p p' := by
  obtain ⟨q, L, x, R⟩ := c
  simp only [view] at hc
  injection hc with a b c
  subst a
  have nz1 : ∀ s ∈ (8 : Fin 12) :: M16x12Half.rul ρ 0 0, s ≠ 0 := by
    rw [M16x12Half.rul_zero]
    intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · decide
    · obtain ⟨b, _, rfl⟩ := List.mem_map.1 hs; cases b <;> decide
  have nz2 : ∀ s ∈ List.replicate (n + 1) (1 : Fin 12) ++ List.replicate J 6, s ≠ 0 :=
    M16x12Half.fa_app (P := (· ≠ 0)) (M16x12Half.fa_rep (by decide) _) (M16x12Half.fa_rep (by decide) _)
  obtain ⟨p, hp⟩ := strip_eq L _ b nz1
  obtain ⟨p', hp'⟩ := strip_eq (x :: R) _ c nz2
  rw [List.replicate_succ, List.cons_append, List.cons_append] at hp'
  obtain ⟨rfl, rfl⟩ := List.cons.inj hp'
  refine ⟨p, p', ?_⟩
  rw [hp, M16x12Half.rul_zero]
  simp [startCfg]
end M16x12Over
