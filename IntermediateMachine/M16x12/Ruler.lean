import IntermediateMachine.M16x12.HalfTapes
import IntermediateMachine.M22x18.Ruler
/-! The ruler of the 16 x 12 table: clock, restoring, extension and price test. -/

namespace M16x12Half
open D Relation
open M22x18 (cap)

def rul : List Bool → ℕ → ℕ → List (Fin 12)
  | [], _, _ => []
  | true :: ρ, T, t => 11 :: rul ρ T t
  | false :: ρ, T + 1, t => 7 :: rul ρ T (t - 1)
  | false :: ρ, 0, t + 1 => 6 :: rul ρ 0 t
  | false :: ρ, 0, 0 => 8 :: rul ρ 0 0

theorem use {ρ : List Bool} {T t : ℕ} (h1 : T < t) (h2 : t ≤ cap ρ) (R) : Lt 11 (rul ρ T t) R ⟶* Rt 1 (rul ρ (T + 1) t) R := by
  induction ρ generalizing T t R with
  | nil => simp [cap] at h2; omega
  | cons b ρ ih =>
    cases b with
    | true => un; exact (ih h1 (by simpa [cap] using h2) _).trans (one rfl .refl)
    | false =>
      cases T with
      | zero =>
        obtain ⟨t, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
        exact one rfl .refl
      | succ T => un; exact (ih (t := t - 1) (by omega) (by simp only [cap] at h2; omega) _).trans (one rfl .refl)

theorem rest (ρ : List Bool) (t : ℕ) (h2 : t ≤ cap ρ) (R) : Lt 11 (rul ρ t t) R ⟶* Rt 12 (rul ρ 0 t) R := by
  induction ρ generalizing t R with
  | nil => exact one rfl .refl
  | cons b ρ ih =>
    cases b with
    | true => un; exact (ih t (by simpa [cap] using h2) _).trans (one rfl .refl)
    | false =>
      cases t with
      | zero => exact one rfl .refl
      | succ t => un; exact (ih t (by simp only [cap] at h2; omega) _).trans (one rfl .refl)

theorem tick (ρ : List Bool) (t : ℕ) (h2 : t < cap ρ) (R) : Lt 9 (rul ρ 0 t) R ⟶* Rt 12 (rul ρ 0 (t + 1)) R := by
  induction ρ generalizing t R with
  | nil => simp [cap] at h2
  | cons b ρ ih =>
    cases b with
    | true => un; exact (ih t (by simpa [cap] using h2) _).trans (one rfl .refl)
    | false =>
      cases t with
      | zero => exact one rfl .refl
      | succ t => un; exact (ih t (by simp only [cap] at h2; omega) _).trans (one rfl .refl)

theorem turn (ρ : List Bool) (R) : Lt 9 (rul ρ 0 (cap ρ)) R ⟶* Rt 8 (rul (ρ ++ [true, false]) 0 0) R := by
  induction ρ generalizing R with
  | nil => exact one rfl (one rfl (one rfl .refl))
  | cons b ρ ih =>
    cases b with
    | true => un; exact (ih _).trans (one rfl .refl)
    | false => un; exact (ih _).trans (one rfl .refl)

theorem price_ok (ρ : List Bool) (T t : ℕ) (hT : T ≤ t) (hm : T < ρ.findIdx id) (hρ : true ∈ ρ) (R) :
    Lt 6 (rul ρ T t) R ⟶* Rt 12 (rul ρ 0 t) R := by
  induction ρ generalizing T t R with
  | nil => simp at hρ
  | cons b ρ ih =>
    cases b with
    | true => simp [List.findIdx_cons] at hm
    | false =>
      have hρ' : true ∈ ρ := by simpa using hρ
      cases T with
      | zero => cases t <;> exact one rfl .refl
      | succ T =>
        obtain ⟨t, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
        un
        exact (ih T t (by omega) (by simpa [List.findIdx_cons] using hm) hρ' _).trans (one rfl .refl)

theorem trapped (L R) (s : Fin 12) (hs : s = 7 ∨ s = 10) : ¬ H (Lt 6 (11 :: L) (s :: R)) := by
  refine never (fun d => ∃ L R s, (s = 7 ∨ s = 10) ∧ d = Lt 6 (11 :: L) (s :: R)) ?_ _ ⟨L, R, s, hs, rfl⟩
  rintro a ⟨L, R, s, hs, rfl⟩
  right
  rcases hs with rfl | rfl
  · exact ⟨_, _, rfl, one rfl .refl, L, R, 7, .inl rfl, rfl⟩
  · exact ⟨_, _, rfl, one rfl .refl, L, R, 10, .inr rfl, rfl⟩

def Pg (d : D) : Prop := ∃ L R s, (s = 7 ∨ s = 10) ∧ d = Lt 6 (11 :: L) (s :: R)
theorem Pg.not_H {d} (h : Pg d) : ¬ H d := by obtain ⟨L, R, s, hs, rfl⟩ := h; exact trapped L R s hs

theorem price_bad (ρ : List Bool) (T t : ℕ) (hm : ρ.findIdx id ≤ T) (hρ : true ∈ ρ) (R) (s : Fin 12) (hs : s = 7 ∨ s = 10) :
    ∃ e, Lt 6 (rul ρ T t) (s :: R) ⟶* e ∧ Pg e := by
  induction ρ generalizing T t R s with
  | nil => simp at hρ
  | cons b ρ ih =>
    cases b with
    | true => exact ⟨_, .refl, _, _, s, hs, rfl⟩
    | false =>
      have hρ' : true ∈ ρ := by simpa using hρ
      cases T with
      | zero => simp [List.findIdx_cons] at hm
      | succ T =>
        obtain ⟨e, h1, h2⟩ := ih T (t - 1) (by simpa [List.findIdx_cons] using hm) hρ' (s :: R) 7 (.inl rfl)
        exact ⟨e, one rfl h1, h2⟩
end M16x12Half
