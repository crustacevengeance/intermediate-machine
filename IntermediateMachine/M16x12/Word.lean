import IntermediateMachine.M16x12.OverflowStep
/-! Runs with an arbitrary ruler word over `{f, g, i, *}`. -/

namespace M16x12Word
open Relation
open M16x12Half (D ds Rd Pg rul one push)
open M16x12Half.D
open M22x18 (cap)

def Lr (s : Fin 12) : Prop := s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 11

def RW (W : List (Fin 12)) : Prop := ∀ s ∈ W, Lr s

def Mm (W W' : List (Fin 12)) : Prop := RW W' ∧ W'.count 8 = W.count 8

def DoneRun (d : D) : Prop := ∃ e, Rd d e ∧ (ds e = none ∨ Pg e)

theorem DoneRun.pre {d d' : D} (h : Rd d d') (h' : DoneRun d') : DoneRun d := by
  obtain ⟨e, a, b⟩ := h'; exact ⟨e, h.trans a, b⟩
theorem DoneRun.stop {d : D} (h : ds d = none) : DoneRun d := ⟨d, .refl, .inl h⟩

theorem RW.cons {a W} (h : RW (a :: W)) : Lr a ∧ RW W := ⟨h a (by simp), fun s hs => h s (by simp [hs])⟩
theorem RW.mk {a W} (h : Lr a) (h' : RW W) : RW (a :: W) := by
  intro s hs; rcases List.mem_cons.1 hs with rfl | hs
  · exact h
  · exact h' s hs
theorem Mm.trans {a b c} (h : Mm a b) (h' : Mm b c) : Mm a c := ⟨h'.1, h'.2.trans h.2⟩
theorem Mm.rfl' {a} (h : RW a) : Mm a a := ⟨h, rfl⟩
theorem Mm.cons {a b W W'} (h : Mm W W') (hb : Lr b) (e : (b = 8) ↔ (a = 8)) : Mm (a :: W) (b :: W') := by
  refine ⟨.mk hb h.1, ?_⟩
  simp only [List.count_cons, h.2, beq_iff_eq, e]

def fu : List (Fin 12) → ℕ
  | [] => 0
  | a :: W => if a = 6 then fu W + 1 else if a = 8 then 0 else fu W

theorem use (W : List (Fin 12)) (hW : RW W) : ∀ f, fu W = f + 1 → ∃ W', Mm W W' ∧ fu W' = f ∧ ∀ R, Rd (Lt 11 W R) (Rt 1 W' R) := by
  induction W with
  | nil => intro f h; simp [fu] at h
  | cons a W ih =>
    intro f h
    obtain ⟨ha, hW'⟩ := hW.cons
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨7 :: W, (Mm.rfl' hW').cons (by simp [Lr]) (by decide), by simpa [fu] using h, fun R => one rfl .refl⟩
    · obtain ⟨W', m, e, r⟩ := ih hW' f (by simpa [fu] using h)
      exact ⟨7 :: W', m.cons (by simp [Lr]) (by decide), by simpa [fu] using e, fun R => one rfl ((r _).trans (one rfl .refl))⟩
    · simp [fu] at h
    · obtain ⟨W', m, e, r⟩ := ih hW' f (by simpa [fu] using h)
      exact ⟨11 :: W', m.cons (by simp [Lr]) (by decide), by simpa [fu] using e, fun R => one rfl ((r _).trans (one rfl .refl))⟩

theorem rest (W : List (Fin 12)) (hW : RW W) (h : fu W = 0) : ∃ W', Mm W W' ∧ ∀ R, Rd (Lt 11 W R) (Rt 12 W' R) := by
  induction W with
  | nil => exact ⟨[], .rfl' hW, fun R => one rfl .refl⟩
  | cons a W ih =>
    obtain ⟨ha, hW'⟩ := hW.cons
    rcases ha with rfl | rfl | rfl | rfl
    · simp [fu] at h
    · obtain ⟨W', m, r⟩ := ih hW' (by simpa [fu] using h)
      exact ⟨6 :: W', m.cons (by simp [Lr]) (by decide), fun R => one rfl ((r _).trans (one rfl .refl))⟩
    · exact ⟨8 :: W, (Mm.rfl' hW').cons (by simp [Lr]) (by decide), fun R => one rfl .refl⟩
    · obtain ⟨W', m, r⟩ := ih hW' (by simpa [fu] using h)
      exact ⟨11 :: W', m.cons (by simp [Lr]) (by decide), fun R => one rfl ((r _).trans (one rfl .refl))⟩

theorem tick (W : List (Fin 12)) (hW : RW W) (h : 8 ∈ W) :
    ∃ W', RW W' ∧ W'.count 8 + 1 = W.count 8 ∧ ∀ R, Rd (Lt 9 W R) (Rt 12 W' R) := by
  induction W with
  | nil => simp at h
  | cons a W ih =>
    obtain ⟨ha, hW'⟩ := hW.cons
    by_cases h8 : a = 8
    · subst h8
      exact ⟨6 :: W, .mk (by simp [Lr]) hW', by simp, fun R => one rfl .refl⟩
    · obtain ⟨W', m, e, r⟩ := ih hW' (by simpa [Ne.symm h8] using h)
      rcases ha with rfl | rfl | rfl | rfl
      · exact ⟨6 :: W', .mk (by simp [Lr]) m, by simpa using e, fun R => one rfl ((r _).trans (one rfl .refl))⟩
      · exact ⟨6 :: W', .mk (by simp [Lr]) m, by simpa using e, fun R => one rfl ((r _).trans (one rfl .refl))⟩
      · exact absurd rfl h8
      · exact ⟨11 :: W', .mk (by simp [Lr]) m, by simpa using e, fun R => one rfl ((r _).trans (one rfl .refl))⟩

theorem turn (W : List (Fin 12)) (hW : RW W) (h : 8 ∉ W) :
    (∀ R, DoneRun (Lt 9 W R)) ∨ ∃ ρ, true ∈ ρ ∧ ∀ R, Rd (Lt 9 W R) (Rt 8 (rul ρ 0 0) R) := by
  induction W with
  | nil => exact .inr ⟨[true, false], by simp, fun R => one rfl (one rfl (one rfl .refl))⟩
  | cons a W ih =>
    obtain ⟨ha, hW'⟩ := hW.cons
    rcases ih hW' (fun h' => h (by simp [h'])) with i | ⟨ρ, hρ, r⟩
    · left; intro R
      rcases ha with rfl | rfl | rfl | rfl
      · exact .pre (one rfl .refl) (i _)
      · exact .pre (one rfl .refl) (i _)
      · simp at h
      · exact .pre (one rfl .refl) (i _)
    · rcases ha with rfl | rfl | rfl | rfl
      · exact .inr ⟨false :: ρ, by simp [hρ], fun R => one rfl ((r _).trans (one rfl .refl))⟩
      · exact .inl fun R => .pre (one rfl (r _)) (.stop rfl)
      · simp at h
      · exact .inr ⟨true :: ρ, by simp, fun R => one rfl ((r _).trans (one rfl .refl))⟩

theorem price (W : List (Fin 12)) (hW : RW W) :
    (∀ s R, s = 7 ∨ s = 10 → DoneRun (Lt 6 W (s :: R))) ∨ ∃ W', Mm W W' ∧ ∀ R, Rd (Lt 6 W R) (Rt 12 W' R) := by
  induction W with
  | nil => exact .inl fun s R _ => .pre (one rfl (one rfl (one rfl .refl))) (.stop rfl)
  | cons a W ih =>
    obtain ⟨ha, hW'⟩ := hW.cons
    rcases ha with rfl | rfl | rfl | rfl
    · exact .inr ⟨6 :: W, (Mm.rfl' hW').cons (by simp [Lr]) (by decide), fun R => one rfl .refl⟩
    · rcases ih hW' with i | ⟨W', m, r⟩
      · exact .inl fun s R _ => .pre (one rfl .refl) (i 7 _ (.inl rfl))
      · exact .inr ⟨6 :: W', m.cons (by simp [Lr]) (by decide), fun R => one rfl ((r _).trans (one rfl .refl))⟩
    · exact .inr ⟨8 :: W, (Mm.rfl' hW').cons (by simp [Lr]) (by decide), fun R => one rfl .refl⟩
    · exact .inl fun s R hs => ⟨_, .refl, .inr ⟨_, _, s, hs, rfl⟩⟩
end M16x12Word
