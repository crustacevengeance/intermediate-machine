import IntermediateMachine.M22x18.HalfTapes
import Mathlib.Data.Nat.Find
/-! The ruler: clock, reset, extension, price test. -/
namespace M22x18
open D Relation

/-- ruler, cell nearest to the edge first: `T` used cells (g), then fuel (f) up to `t` cells in all, then i; `true` = mark -/
def rul : List Bool → ℕ → ℕ → List (Fin 18)
  | [], _, _ => []
  | true :: ρ, T, t => 9 :: rul ρ T t
  | false :: ρ, T + 1, t => 8 :: rul ρ T (t - 1)
  | false :: ρ, 0, t + 1 => 7 :: rul ρ 0 t
  | false :: ρ, 0, 0 => 6 :: rul ρ 0 0
/-- number of cells -/
def cap : List Bool → ℕ
  | [] => 0
  | true :: ρ => cap ρ
  | false :: ρ => cap ρ + 1

syntax "pas" : tactic
macro_rules | `(tactic| pas) => `(tactic| refine one rfl ?_)

/-- a round uses one cell of fuel -/
theorem use {ρ : List Bool} {T t : ℕ} (h1 : T < t) (h2 : t ≤ cap ρ) (R) : Lt 8 (rul ρ T t) R ⟶* Rt 0 (rul ρ (T + 1) t) R := by
  induction ρ generalizing T t R with
  | nil => simp [cap] at h2; omega
  | cons b ρ ih =>
    cases b with
    | true => pas; exact (ih h1 (by simpa [cap] using h2) _).trans (one rfl .refl)
    | false =>
      cases T with
      | zero =>
        obtain ⟨t, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
        exact one rfl .refl
      | succ T => pas; exact (ih (t := t - 1) (by omega) (by simp only [cap] at h2; omega) _).trans (one rfl .refl)

/-- no fuel left: everything becomes f again -/
theorem rest (ρ : List Bool) (t : ℕ) (h2 : t ≤ cap ρ) (R) : Lt 8 (rul ρ t t) R ⟶* Rt 9 (rul ρ 0 t) R := by
  induction ρ generalizing t R with
  | nil => exact one rfl .refl
  | cons b ρ ih =>
    cases b with
    | true => pas; exact (ih t (by simpa [cap] using h2) _).trans (one rfl .refl)
    | false =>
      cases t with
      | zero => exact one rfl .refl
      | succ t => pas; exact (ih t (by simp only [cap] at h2; omega) _).trans (one rfl .refl)

/-- clock: one more cell -/
theorem tick (ρ : List Bool) (t : ℕ) (h2 : t < cap ρ) (R) : Lt 18 (rul ρ 0 t) R ⟶* Rt 9 (rul ρ 0 (t + 1)) R := by
  induction ρ generalizing t R with
  | nil => simp [cap] at h2
  | cons b ρ ih =>
    cases b with
    | true => pas; exact (ih t (by simpa [cap] using h2) _).trans (one rfl .refl)
    | false =>
      cases t with
      | zero => exact one rfl .refl
      | succ t => pas; exact (ih t (by simp only [cap] at h2; omega) _).trans (one rfl .refl)

/-- ruler full: one more mark and one more cell, clock back to zero -/
theorem turn (ρ : List Bool) (R) : Lt 18 (rul ρ 0 (cap ρ)) R ⟶* Rt 21 (rul (ρ ++ [true, false]) 0 0) R := by
  induction ρ generalizing R with
  | nil => exact one rfl (one rfl (one rfl (one rfl (one rfl .refl))))
  | cons b ρ ih =>
    cases b with
    | true => pas; exact (ih _).trans (one rfl .refl)
    | false => pas; exact (ih _).trans (one rfl .refl)

/-- price test passed -/
theorem price_ok (ρ : List Bool) (T t : ℕ) (hT : T ≤ t) (hm : T < ρ.findIdx id) (hρ : true ∈ ρ) (R) :
    Lt 14 (rul ρ T t) R ⟶* Rt 9 (rul ρ 0 t) R := by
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
        pas
        exact (ih T t (by omega) (by simpa [List.findIdx_cons] using hm) hρ' _).trans (one rfl .refl)

theorem piege (L R) (s : Fin 18) (hs : s = 8 ∨ s = 10) : ¬ H (Lt 14 (9 :: L) (s :: R)) := by
  refine never (fun d => ∃ L R s, (s = 8 ∨ s = 10) ∧ d = Lt 14 (9 :: L) (s :: R)) ?_ _ ⟨L, R, s, hs, rfl⟩
  rintro a ⟨L, R, s, hs, rfl⟩
  right
  rcases hs with rfl | rfl
  · exact ⟨_, _, rfl, one rfl .refl, L, R, 8, .inl rfl, rfl⟩
  · exact ⟨_, _, rfl, one rfl .refl, L, R, 10, .inr rfl, rfl⟩

/-- the trap: V between a mark and g or # -/
def Pg (d : D) : Prop := ∃ L R s, (s = 8 ∨ s = 10) ∧ d = Lt 14 (9 :: L) (s :: R)
theorem Pg.not_H {d} (h : Pg d) : ¬ H d := by obtain ⟨L, R, s, hs, rfl⟩ := h; exact piege L R s hs

/-- price test failed: the machine enters the trap -/
theorem price_bad (ρ : List Bool) (T t : ℕ) (hm : ρ.findIdx id ≤ T) (hρ : true ∈ ρ) (R) (s : Fin 18) (hs : s = 8 ∨ s = 10) :
    ∃ e, Lt 14 (rul ρ T t) (s :: R) ⟶* e ∧ Pg e := by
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
        obtain ⟨e, h1, h2⟩ := ih T (t - 1) (by simpa [List.findIdx_cons] using hm) hρ' (s :: R) 8 (.inl rfl)
        exact ⟨e, one rfl h1, h2⟩
end M22x18
