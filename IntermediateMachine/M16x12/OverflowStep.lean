import IntermediateMachine.M16x12.Bridge
/-! From a canonical overflow at any clock value, the run is decided or reaches a canonical start (on half tapes). -/

namespace M16x12Over
open Relation
open M16x12Half (D ds Rd Pg Ovf Sta rul between finalRunStage stageX startRun tl dg ra one iR fa_dg use Bbd bd)
open M16x12Half.D
open M22x18 (Cell Cmd parse runGo cap text q0 suiv suiv_ok Reste Bon)

theorem text_two : ∀ n, 2 ≤ n → ∃ x w, text n = true :: x :: w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have t : text n = text (n / 2) ++ [n % 2 == 1] := by
      rw [text, Nat.digits_def' (by omega) (by omega)]; simp [text]
    rcases Nat.lt_or_ge (n / 2) 2 with h | h
    · have : n / 2 = 1 := by omega
      rw [this] at t
      exact ⟨n % 2 == 1, [], by rw [t]; simp [text]⟩
    · obtain ⟨x, w, e⟩ := ih (n / 2) (by omega) h
      exact ⟨x, w ++ [n % 2 == 1], by rw [t, e]; rfl⟩

theorem g_only {ρ n t} (hn : 2 ≤ n) (ht : 0 < t) (htc : t ≤ cap ρ) : ∃ e, Rd (Ovf ρ n 0 t) e ∧ ds e = none := by
  obtain ⟨k, hk, b0, hb0, a⟩ := startRun (ρ := ρ) (J := 0) (t := t) (n := n) (by omega)
  obtain ⟨x, w, hw⟩ := text_two n hn
  have q : q0 n 0 = [Cell.spec] := by unfold q0; rw [if_neg (by omega)]; rfl
  rw [q] at a
  have s1 : Rd (between ρ 8 k (text n) 0 t 0 0 [Cell.spec]) (Rt 1 (bd 8 k (rul ρ 1 t)) ((text n).map dg ++ [7])) :=
    (use ht htc _).trans (Bbd 8 (.inr rfl) k _ _)
  rw [hw] at s1 a
  generalize bd 8 k (rul ρ 1 t) = L at s1
  have s2 : Rd (Rt 1 L ((true :: x :: w).map dg ++ [7])) (Rt (bif x then 5 else 3) (ra x :: 4 :: L) (w.map dg ++ [7])) :=
    one (b := Rt 2 (4 :: L) ((x :: w).map dg ++ [7])) rfl (one (by cases x <;> rfl) .refl)
  have s3 : Rd (Rt (bif x then 5 else 3) (ra x :: 4 :: L) (w.map dg ++ [7]))
      (Rt (bif x then 5 else 3) ((w.map dg).reverse ++ ra x :: 4 :: L) [7]) :=
    iR _ _ (by cases x <;> exact fa_dg (by decide) (by decide) _) _ _
  have s4 : Rd (Rt (bif x then 5 else 3) ((w.map dg).reverse ++ ra x :: 4 :: L) [7])
      (Lt 8 (7 :: ((w.map dg).reverse ++ ra x :: 4 :: L)) [bif x then 4 else 3]) :=
    one (b := Rt (bif x then 6 else 4) (7 :: ((w.map dg).reverse ++ ra x :: 4 :: L)) []) (by cases x <;> rfl)
      (one (by cases x <;> rfl) .refl)
  exact ⟨_, one hb0 (a.trans (s1.trans (s2.trans (s3.trans s4)))), rfl⟩

theorem fullStage {ρ n J t} (hn : 1 ≤ n) (hρ : true ∈ ρ) (ht : t ≤ cap ρ) :
    (∃ e, Rd (Ovf ρ n J t) e ∧ (ds e = none ∨ Pg e)) ∨
    ∃ J' b, ds (Ovf ρ n J t) = some b ∧ Rd b (Ovf (suiv ρ t).1 n J' (suiv ρ t).2) := by
  by_cases hJ : 0 < t → 2 ≤ n → 1 ≤ J
  · have f := finalRunStage (ρ := ρ) (J := J) hn ht hJ
    cases hr : runGo (parse (text n)) (q0 n J) 0 0 t with
    | some z =>
      rw [hr] at f
      obtain ⟨e, f1, f2⟩ := f
      exact .inl ⟨e, f1, .inl f2⟩
    | none =>
      rw [hr] at f
      obtain ⟨J', -, -, -, b, hb, r1⟩ := f
      obtain ⟨o1, o2, o3⟩ := suiv_ok hρ ht
      have hlt : n < 2 ^ n := Nat.lt_two_pow_self
      have e := stageX (n := n) o3 o1 (2 ^ n - n - 1) n J' (by omega)
      by_cases hb' : ∀ y ∈ Reste n n, Bon ((suiv ρ t).1.findIdx id) (suiv ρ t).2 y
      · exact .inr ⟨_, b, hb, r1.trans (e.1 hb')⟩
      · simp only [not_forall] at hb'
        obtain ⟨y, hy, h⟩ := hb'
        obtain ⟨e1, g1, g2⟩ := e.2 ⟨y, hy, h⟩
        exact .inl ⟨e1, one hb (r1.trans g1), .inr g2⟩
  · simp only [not_forall, not_le] at hJ
    obtain ⟨h1, h2, h3⟩ := hJ
    obtain rfl : J = 0 := by omega
    obtain ⟨e, g1, g2⟩ := g_only (ρ := ρ) h2 h1 ht
    exact .inl ⟨e, g1, .inl g2⟩

theorem to_zero {n : ℕ} (hn : 1 ≤ n) : ∀ (k : ℕ) (ρ : List Bool) (J t : ℕ), true ∈ ρ → t ≤ cap ρ → cap ρ - t = k →
    (∃ e, Rd (Ovf ρ n J t) e ∧ (ds e = none ∨ Pg e)) ∨ ∃ ρ' J', true ∈ ρ' ∧ Rd (Ovf ρ n J t) (Ovf ρ' n J' 0) := by
  intro k
  induction k with
  | zero =>
    intro ρ J t hρ ht hk
    rcases Nat.eq_zero_or_pos t with rfl | h0
    · exact .inr ⟨ρ, J, hρ, .refl⟩
    · rcases fullStage (J := J) hn hρ ht with h | ⟨J', b, hb, r⟩
      · exact .inl h
      · have e : suiv ρ t = (ρ ++ [true, false], 0) := by unfold suiv; rw [if_neg (by omega)]
        rw [e] at r
        exact .inr ⟨_, J', by simp, one hb r⟩
  | succ k ih =>
    intro ρ J t hρ ht hk
    rcases Nat.eq_zero_or_pos t with rfl | h0
    · exact .inr ⟨ρ, J, hρ, .refl⟩
    · rcases fullStage (J := J) hn hρ ht with h | ⟨J', b, hb, r⟩
      · exact .inl h
      · have e : suiv ρ t = (ρ, t + 1) := by unfold suiv; rw [if_pos (by omega)]
        rw [e] at r
        rcases ih ρ J' (t + 1) hρ (by omega) (by omega) with ⟨e', g1, g2⟩ | ⟨ρ', J2, h1, g⟩
        · exact .inl ⟨e', one hb (r.trans g1), g2⟩
        · exact .inr ⟨ρ', J2, h1, one hb (r.trans g)⟩
end M16x12Over
