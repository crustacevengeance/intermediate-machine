import IntermediateMachine.M16x12.Elimination
import IntermediateMachine.M16x12.Steps
/-! The table with a ghost letter that marks some occurrences of `i`. -/

namespace M16x12
open IntermediateMachine Mach Elim

def up (x : Fin 12) : Fin 13 := x.castSucc
def dn (x : Fin 13) : Fin 12 := if h : x.val < 12 then ⟨x.val, h⟩ else 8
def G : TM 16 12 := fun q s => (M q (dn s)).map fun (y, m, p) => (if y = 8 ∧ (s = 12 ∨ q = 8) then 12 else up y, m, p)

def dc (c : Cfg 16 12) : Cfg 16 11 := (c.1, c.2.1.map dn, dn c.2.2.1, c.2.2.2.map dn)
def uc (c : Cfg 16 11) : Cfg 16 12 := (c.1, c.2.1.map up, up c.2.2.1, c.2.2.2.map up)
theorem dn_up (x) : dn (up x) = x := by revert x; decide
theorem dc_uc (c) : dc (uc c) = c := by
  have : dn ∘ up = id := funext dn_up
  simp [dc, uc, dn_up, this]
theorem dn_hd (L : List (Fin 13)) : (L.map dn).headD 0 = dn (L.headD 0) := by cases L <;> rfl

theorem G_dn : ∀ q s, M q (dn s) = (G q s).map fun (y, m, p) => (dn y, m, p) := by decide +kernel

theorem step_dc (c : Cfg 16 12) : step M (dc c) = (step G c).map dc := by
  obtain ⟨q, L, s, R⟩ := c
  have h := G_dn q s
  unfold step
  simp only [dc]
  rw [h]
  rcases G q s with _ | ⟨y, m, p⟩
  · rfl
  · cases m
    · cases L <;> rfl
    · cases R <;> rfl

theorem ghost {r : ℕ → Cfg 16 11} (hr : Run M r) : ∃ g, Run G g ∧ g 0 = uc (r 0) ∧ ∀ n, dc (g n) = r n := by
  let g : ℕ → Cfg 16 12 := fun n => Nat.rec (uc (r 0)) (fun _ c => (step G c).getD c) n
  have key : ∀ n, dc (g n) = r n → step G (g n) = some (g (n + 1)) ∧ dc (g (n + 1)) = r (n + 1) := by
    intro n h
    have h1 := step_dc (g n)
    rw [h, hr n] at h1
    have e : g (n + 1) = (step G (g n)).getD (g n) := rfl
    cases h2 : step G (g n) with
    | none => rw [h2] at h1; cases h1
    | some d => rw [h2] at h1 e; exact ⟨by rw [e]; rfl, by rw [e]; exact (Option.some.inj h1).symm⟩
  have h : ∀ n, dc (g n) = r n := by
    intro n
    induction n with
    | zero => exact dc_uc _
    | succ n ih => exact (key n ih).2
  exact ⟨g, fun n => (key n (h n)).1, rfl, h⟩

def good : List (Fin 13) → Prop
  | [] => True
  | x :: L => ((x = 3 ∨ x = 4 ∨ x = 8) → 12 ∉ L) ∧ good L
theorem good_of {L : List (Fin 13)} (h : 12 ∉ L) : good L := by
  induction L with
  | nil => trivial
  | cons x L ih => simp only [List.mem_cons, not_or] at h; exact ⟨fun _ => h.2, ih h.2⟩

def JIM (q : Fin 16) : Prop := q = 8 ∨ q = 9 ∨ q = 12
instance (q) : Decidable (JIM q) := by unfold JIM; infer_instance

structure Inv (c : Cfg 16 12) : Prop where
  r : 12 ∉ c.2.2.2
  l : good c.2.1
  st : 12 ∈ c.2.2.1 :: c.2.1 → JIM c.1
  m : c.2.2.1 = 12 → c.1 ≠ 12
  j : c.1 = 9 → good (c.2.2.1 :: c.2.1)

def PR (q : Fin 16) (s y : Fin 13) (p : Fin 16) : Prop := p ≠ 14 → q ≠ 14 → p ≠ 9 ∧
    (JIM q → ¬ (y = 3 ∨ y = 4 ∨ y = 8) ∨ (q = 9 ∧ (s = 3 ∨ s = 4) ∧ y = s)) ∧ (¬ JIM q → s ≠ 12 → y ≠ 12) ∧
    (JIM q → JIM p ∨ (q = 9 ∧ (s = 3 ∨ s = 4) ∧ y = s))
instance (q s y p) : Decidable (PR q s y p) := by unfold PR; infer_instance
def PL (q : Fin 16) (s y : Fin 13) (p : Fin 16) : Prop :=
    p ≠ 14 → q ≠ 14 → p ≠ 12 ∧ (y = 12 → s = 12 ∧ ¬ JIM q) ∧ (JIM q → JIM p)
instance (q s y p) : Decidable (PL q s y p) := by unfold PL; infer_instance
theorem tRL : ∀ q s, (match G q s with
    | none => true
    | some (y, m, p) => bif m then decide (PR q s y p) else decide (PL q s y p)) = true := by decide +kernel
theorem tR (q s y p) (h : G q s = some (y, true, p)) : PR q s y p := by
  have := tRL q s; rw [h] at this; exact of_decide_eq_true this
theorem tL (q s y p) (h : G q s = some (y, false, p)) : PL q s y p := by
  have := tRL q s; rw [h] at this; exact of_decide_eq_true this

theorem inv_step {c d : Cfg 16 12} (h : step G c = some d) (i : Inv c) (h0 : c.1 ≠ 14) (h1 : d.1 ≠ 14) : Inv d := by
  obtain ⟨y, m, p, e1, rfl⟩ := step_mv h
  obtain ⟨q, L, s, R⟩ := c
  obtain ⟨ir, il, ist, im, ij⟩ := i
  simp only at e1 ir il ist im ij h0
  rw [mv_fst] at h1
  cases m with
  | true =>
    obtain ⟨t1, t2, t3, t4⟩ := tR q s y p e1 h1 h0
    have hh : R.headD 0 ≠ 12 := by
      cases R with
      | nil => decide
      | cons x R => rintro rfl; exact ir (by simp)
    have h12 : q = 9 ∧ (s = 3 ∨ s = 4) ∧ y = s → 12 ∉ L :=
      fun h => (ij h.1).1 (h.2.1.elim .inl fun h => .inr (.inl h))
    show Inv (p, y :: L, R.headD 0, R.tail)
    refine ⟨fun h => ir (List.mem_of_mem_tail h), ⟨fun hy hL => ?_, il⟩, fun hm => ?_, fun h => absurd h hh, fun h => absurd h t1⟩
    · rcases t2 (ist (by simp [hL])) with h | h
      · exact h hy
      · exact h12 h hL
    · by_cases hq : JIM q
      · rcases t4 hq with h | h
        · exact h
        · exfalso
          have hm : 12 = R.headD 0 ∨ 12 = y ∨ 12 ∈ L := by simpa only [List.mem_cons] using hm
          rcases hm with hm | hm | hm
          · exact hh hm.symm
          · rw [h.2.2] at hm; rcases h.2.1 with h | h <;> rw [h] at hm <;> revert hm <;> decide
          · exact h12 h hm
      · exfalso
        have hm : 12 = R.headD 0 ∨ 12 = y ∨ 12 ∈ L := by simpa only [List.mem_cons] using hm
        have hn : 12 ∉ s :: L := fun h => hq (ist h)
        simp only [List.mem_cons, not_or] at hn
        rcases hm with hm | hm | hm
        · exact hh hm.symm
        · exact t3 hq (fun h => hn.1 h.symm) hm.symm
        · exact hn.2 hm
  | false =>
    obtain ⟨t1, t2, t3⟩ := tL q s y p e1 h1 h0
    have hy : 12 ≠ y := fun h => (t2 h.symm).2 (ist (by simp [(t2 h.symm).1]))
    show Inv (p, L.tail, L.headD 0, y :: R)
    refine ⟨?_, ?_, fun hm => t3 (ist ?_), fun _ => t1, fun _ => ?_⟩
    · show 12 ∉ y :: R
      simp only [List.mem_cons, not_or]; exact ⟨hy, ir⟩
    · cases L with
      | nil => trivial
      | cons x L => exact il.2
    · cases L with
      | nil => revert hm; show 12 ∈ [(0 : Fin 13)] → _; intro hm; exact absurd hm (by decide)
      | cons x L => exact List.mem_cons_of_mem _ hm
    · cases L with
      | nil => exact ⟨fun _ => List.not_mem_nil, trivial⟩
      | cons x L => exact il

theorem inv_uc (c : Cfg 16 11) : Inv (uc c) := by
  have h : ∀ L : List (Fin 12), 12 ∉ L.map up := by
    intro L h
    obtain ⟨x, _, hx⟩ := List.mem_map.1 h
    have : ∀ x, up x ≠ 12 := by decide
    exact this x hx
  have h2 : up c.2.2.1 ≠ 12 := by generalize c.2.2.1 = x; revert x; decide
  have h3 : 12 ∉ (uc c).2.2.1 :: (uc c).2.1 := by
    simp only [List.mem_cons, not_or]; exact ⟨fun e => h2 e.symm, h _⟩
  exact ⟨h _, good_of (h _), fun h => absurd h h3, fun h => absurd h h2, fun _ => good_of h3⟩
end M16x12
