import IntermediateMachine.M22x18.Round
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic.Ring
/-! A complete run of a text = `runGo`; erasing; increment; overflow; conversion from unary to binary. -/
namespace M22x18
open D Relation

/-- edge: `#` (10) or `E` (11), then neutral cells p -/
def bd (e : Fin 18) (k : ℕ) (L : List (Fin 18)) : List (Fin 18) := List.replicate k 5 ++ e :: L

theorem rep_snoc (k : ℕ) (a : Fin 18) (R) : List.replicate k a ++ a :: R = a :: (List.replicate k a ++ R) := by
  rw [← List.cons_append, ← List.replicate_succ, List.replicate_succ', List.append_assoc]; rfl

theorem Zbd (e : Fin 18) (he : e = 10 ∨ e = 11) (k L R) : Lt 8 (bd e k L) R ⟶* Lt 8 L (e :: (List.replicate k 5 ++ R)) := by
  refine (iL 8 _ (fa_rep (by decide) k) _ _).trans (one ?_ .refl)
  rcases he with rfl | rfl <;> simp <;> rfl
theorem Rbd (e : Fin 18) (he : e = 10 ∨ e = 11) (k L R) : Rt 0 L (e :: (List.replicate k 5 ++ R)) ⟶* Rt 0 (bd e k L) R := by
  refine one (b := Rt 0 (e :: L) (List.replicate k 5 ++ R)) (by rcases he with rfl | rfl <;> rfl) ?_
  simpa [bd] using iR 0 _ (fa_rep (by decide) k) (e :: L) R

/-- between two rounds: Z on the ruler -/
def entre (ρ : List Bool) (e : Fin 18) (k : ℕ) (w : List Bool) (J t T u : ℕ) (q : List Cell) : D :=
  Lt 8 (rul ρ T t) (e :: (List.replicate k 5 ++ (w.map dg ++ tl J u q)))

/-- the special token never appears -/
theorem round_spec : ∀ (cs : List Cmd) (q : List Cell) (u : ℕ) (q' u'), round cs q u = some (q', u') → Cell.spec ∉ q → Cell.spec ∉ q'
  | [], q, u, q', u', h, hq => by simp only [round, Option.some.injEq, Prod.mk.injEq] at h; exact h.1 ▸ hq
  | _ :: _, [], _, _, _, h, _ => by simp [round] at h
  | Cmd.del :: cs, c :: q, u, q', u', h, hq => by
    have hq2 : Cell.spec ∉ q := fun h => hq (List.mem_cons_of_mem _ h)
    simp only [round] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1 ▸ hq2
    · exact round_spec cs _ _ _ _ h hq2
  | Cmd.app x :: cs, c :: q, u, q', u', h, hq => by
    simp only [round] at h
    refine round_spec cs _ _ _ _ h ?_
    split
    · simpa using hq
    · exact hq

/-- without a deletion, the front cell stays and each command adds one cell -/
theorem round_grow : ∀ (cs : List Cmd), Cmd.del ∉ cs → ∀ (c : Cell), c.one = true → ∀ (q : List Cell) (u : ℕ),
    ∃ q', round cs (c :: q) u = some (c :: q', u) ∧ q'.length = q.length + cs.length
  | [], _, c, _, q, u => ⟨q, rfl, rfl⟩
  | Cmd.del :: cs, h, _, _, _, _ => by simp at h
  | Cmd.app x :: cs, h, c, hc, q, u => by
    obtain ⟨q', h1, h2⟩ := round_grow cs (fun hm => h (List.mem_cons_of_mem _ hm)) c hc (q ++ [.bit x]) u
    refine ⟨q', by simpa [round, hc] using h1, by simp at h2 ⊢; omega⟩

/-- THE RUN of a text with `t` cells of fuel -/
theorem course (ρ) (e : Fin 18) (he : e = 10 ∨ e = 11) (k : ℕ) (w : List Bool) (J t : ℕ) (ht : t ≤ cap ρ) :
    ∀ (f T u : ℕ) (q : List Cell), T + f = t → Ok J u q →
      match runGo (parse w) q u T f with
      | some (T', d) => T < T' ∧ T' ≤ t ∧ entre ρ e k w J t T u q ⟶* Lt 13 (bd e k (rul ρ T' t)) (w.map dg ++ List.replicate (J + d) 12)
      | none => ∃ u' q', Ok J u' q' ∧ u ≤ u' ∧ (Cmd.del ∈ parse w → 0 < f → 0 < u') ∧ (f = 0 → q' = q) ∧
          entre ρ e k w J t T u q ⟶* entre ρ e k w J t t u' q' ∧ (Cell.spec ∉ q → Cell.spec ∉ q') ∧
          (Cmd.del ∉ parse w → ∀ c q1, q = c :: q1 → c.one = true → ∃ q2, q' = c :: q2 ∧ q1.length + f * (parse w).length ≤ q2.length)
  | 0, T, u, q, h, hq => by
    simp only [runGo]
    exact ⟨u, q, hq, le_rfl, by simp, by simp, by rw [show T = t by omega], id, fun _ c q1 e _ => ⟨q1, e, by omega⟩⟩
  | f + 1, T, u, q, h, hq => by
    have a : entre ρ e k w J t T u q ⟶* Rt 0 (bd e k (rul ρ (T + 1) t)) (w.map dg ++ tl J u q) :=
      (use (by omega) ht _).trans (Rbd e he k _ _)
    have r := tour (bd e k (rul ρ (T + 1) t)) J w [] q u hq
    simp only [runGo]
    cases hr : round (parse w) q u with
    | none =>
      rw [hr] at r
      exact ⟨by simp, by omega, a.trans (by simpa using r)⟩
    | some z =>
      obtain ⟨q', u'⟩ := z
      rw [hr] at r
      obtain ⟨r1, r2, r3, r4⟩ := r
      have b : entre ρ e k w J t T u q ⟶* entre ρ e k w J t (T + 1) u' q' :=
        a.trans (.trans (by simpa using r4) (Zbd e he k _ _))
      have ih := course ρ e he k w J t ht f (T + 1) u' q' (by omega) r1
      revert ih
      simp only
      cases runGo (parse w) q' u' (T + 1) f with
      | some z => rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, b.trans h3⟩
      | none =>
        rintro ⟨u2, q2, h1, h2, h3, _, h5, h6, h7⟩
        exact ⟨u2, q2, h1, by omega, fun hd _ => by have := r3 hd; omega, by simp, b.trans h5, fun hs => h6 (round_spec _ _ _ _ _ hr hs), fun hd c q1 e hc => by
          subst e
          obtain ⟨q3, e3, l3⟩ := round_grow _ hd c hc q1 u
          rw [hr] at e3
          simp only [Option.some.injEq, Prod.mk.injEq] at e3
          obtain ⟨q4, e4, l4⟩ := h7 hd c q3 e3.1 hc
          exact ⟨q4, e4, by rw [Nat.add_mul]; omega⟩⟩

/-! ### erasing the queue -/
def Eff (s : Fin 18) : Prop := s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16

theorem effT (w : List (Fin 18)) (h : ∀ s ∈ w, Eff s) (G : D) :
    ∀ a X, Lt 15 (a :: X) [] ⟶* G → Rt 12 (a :: X) w ⟶* G := by
  induction w with
  | nil => intro a X hG; exact one rfl hG
  | cons s w ih =>
    intro a X hG
    refine one (b := Rt 12 (0 :: a :: X) w) ?_ (ih (fun s hs => h s (by simp [hs])) 0 (a :: X) (one rfl hG))
    rcases h s (by simp) with rfl | rfl | rfl | rfl <;> rfl

theorem effQ (q : Fin 22) (hq : q = 10 ∨ q = 11) (w : List (Fin 18)) (h : ∀ s ∈ w, Eff s) (a X) :
    Rt q (a :: X) w ⟶* Lt 15 (a :: X) [] := by
  cases w with
  | nil => rcases hq with rfl | rfl <;> exact one rfl .refl
  | cons s w =>
    refine one (b := Rt 12 (0 :: a :: X) w) ?_ (effT w (fun s hs => h s (by simp [hs])) _ 0 (a :: X) (one rfl .refl))
    rcases hq with rfl | rfl <;> rcases h s (by simp) with rfl | rfl | rfl | rfl <;> rfl

/-- 1 if the special token is still in front -/
def sp : List Cell → ℕ
  | .spec :: _ => 1
  | _ => 0

theorem eff (F : List (Fin 18)) (hF : ∀ s ∈ F, idR 10 s) (J u : ℕ) (q : List Cell) (h1 : Cell.spec ∉ q.tail)
    (h2 : ∀ q', q = Cell.spec :: q' → J = 0 ∧ u = 0) (b L) :
    Rt 10 (b :: L) (F ++ tl J u q) ⟶* Lt 15 (List.replicate (J + sp q) 12 ++ (F.reverse ++ b :: L)) [] := by
  refine (iR 10 F hF _ _).trans ?_
  obtain ⟨a, X, e⟩ : ∃ a X, F.reverse ++ b :: L = a :: X := by
    cases h : F.reverse ++ b :: L with
    | nil => simp at h
    | cons a X => exact ⟨a, X, rfl⟩
  rw [e]
  by_cases hs : ∃ q', q = Cell.spec :: q'
  · obtain ⟨q', rfl⟩ := hs
    obtain ⟨rfl, rfl⟩ := h2 q' rfl
    exact one (b := Rt 12 (12 :: a :: X) (q'.map enc)) rfl
      (effT _ (fa_enc (by simp [Eff]) (by simp [Eff]) (by simp [Eff]) _ h1) _ _ _ .refl)
  · have hq : Cell.spec ∉ q := by
      cases q with
      | nil => simp
      | cons c q => intro h; rcases List.mem_cons.1 h with rfl | h
                    · exact hs ⟨q, rfl⟩
                    · exact h1 h
    have s0 : sp q = 0 := by
      rcases q with _ | ⟨(_ | _) | _ | _, q⟩ <;> first | rfl | exact absurd ⟨q, rfl⟩ hs
    have hr : ∀ s ∈ List.replicate u 13 ++ q.map enc, Eff s :=
      fa_app (fa_rep (by simp [Eff]) _) (fa_enc (by simp [Eff]) (by simp [Eff]) (by simp [Eff]) _ hq)
    rw [s0, tl, Nat.add_zero]
    cases J with
    | zero => exact effQ 10 (.inl rfl) _ hr a X
    | succ J =>
      refine one (b := Rt 11 (12 :: a :: X) (List.replicate J 12 ++ (List.replicate u 13 ++ q.map enc))) rfl ?_
      refine (iR 11 _ (fa_rep (by decide) J) _ _).trans ?_
      rw [List.reverse_replicate, rep_snoc]
      exact effQ 11 (.inr rfl) _ hr _ _

/-! ### the number: `pf n x` = field of `n` cells, lowest digit first, p = neutral -/
def pf : ℕ → ℕ → List (Fin 18)
  | 0, _ => []
  | n + 1, x => (if x = 0 then 5 else if x % 2 = 1 then 2 else 1) :: pf n (x / 2)

theorem pf_text : ∀ (n x : ℕ), x < 2 ^ n → ∃ k, (pf n x).reverse = List.replicate k 5 ++ (text x).map dg
  | 0, x, h => ⟨0, by simp at h; subst h; rfl⟩
  | n + 1, x, h => by
    obtain ⟨k, e⟩ := pf_text n (x / 2) (by rw [pow_succ] at h; omega)
    by_cases hx : x = 0
    · subst hx
      refine ⟨k + 1, ?_⟩
      simp only [pf, Nat.zero_div, ite_true, List.reverse_cons] at e ⊢
      have t0 : text 0 = [] := by simp [text]
      rw [e, t0, List.replicate_succ']; simp
    · refine ⟨k, ?_⟩
      have t : text x = text (x / 2) ++ [x % 2 == 1] := by
        rw [text, Nat.digits_def' (by omega) (by omega)]; simp [text]
      rw [pf, List.reverse_cons, e, t]
      rcases Nat.mod_two_eq_zero_or_one x with h2 | h2 <;> simp [hx, h2, dg]

theorem pf_mem (n x : ℕ) : ∀ s ∈ pf n x, s = 1 ∨ s = 2 ∨ s = 5 := by
  induction n generalizing x with
  | zero => simp [pf]
  | succ n ih =>
    intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · split
      · simp
      · split <;> simp
    · exact ih _ s hs

theorem pf_snoc : ∀ (n x : ℕ), x < 2 ^ n → pf (n + 1) x = pf n x ++ [5]
  | 0, x, h => by simp at h; subst h; rfl
  | n + 1, x, h => by
    rw [pf, pf_snoc n (x / 2) (by rw [pow_succ] at h; omega)]; rfl

/-- I adds 1 -/
theorem incr : ∀ (n x : ℕ) (L R), x + 1 < 2 ^ n → Lt 15 (pf n x ++ L) R ⟶* Lt 4 L ((pf n (x + 1)).reverse ++ R)
  | 0, x, L, R, h => by simp at h
  | n + 1, x, L, R, h => by
    rw [pow_succ] at h
    have mv : ∀ (y : ℕ) (R), Lt 4 (pf n y ++ L) R ⟶* Lt 4 L ((pf n y).reverse ++ R) := fun y R =>
      iL 4 _ (fun s hs => by rcases pf_mem n y s hs with rfl | rfl | rfl <;> decide) L R
    rcases Nat.mod_two_eq_zero_or_one x with h2 | h2
    · have e : (x + 1) / 2 = x / 2 := by omega
      have e1 : pf (n + 1) (x + 1) = 2 :: pf n (x / 2) := by rw [pf, e]; simp; omega
      rw [e1]
      refine one (b := Lt 4 (pf n (x / 2) ++ L) (2 :: R)) ?_ (by simpa using mv (x / 2) (2 :: R))
      by_cases hx : x = 0
      · subst hx; rfl
      · simp only [pf, hx, h2]; rfl
    · have e : (x + 1) / 2 = x / 2 + 1 := by omega
      have e1 : pf (n + 1) (x + 1) = 1 :: pf n (x / 2 + 1) := by rw [pf, e]; simp; omega
      have hx : x ≠ 0 := by rintro rfl; simp at h2
      rw [e1]
      refine one (b := Lt 15 (pf n (x / 2) ++ L) (1 :: R)) ?_ (by simpa using incr n (x / 2) L (1 :: R) (by omega))
      simp only [pf, hx, h2]; rfl

/-- I overflows -/
theorem over : ∀ (n x : ℕ) (L R), x + 1 = 2 ^ n → Lt 15 (pf n x ++ L) R ⟶* Lt 15 L (List.replicate n 1 ++ R)
  | 0, x, L, R, h => .refl
  | n + 1, x, L, R, h => by
    rw [pow_succ] at h
    have hx : x ≠ 0 := by rintro rfl; omega
    have h2 : x % 2 = 1 := by omega
    refine one (b := Lt 15 (pf n (x / 2) ++ L) (1 :: R)) (by simp only [pf, hx, h2]; rfl) ?_
    have := over n (x / 2) L (1 :: R) (by omega)
    rwa [rep_snoc, ← List.cons_append, ← List.replicate_succ] at this

/-- start of an X-run: the token is written, Z is at the edge -/
theorem lance (R : List (Fin 18)) (hR : ∀ s ∈ R, s = 1 ∨ s = 2 ∨ s = 5 ∨ s = 12) (L) :
    Lt 4 (10 :: L) R ⟶* Lt 8 L (10 :: (R ++ [16])) := by
  refine one (b := Rt 17 (10 :: L) R) rfl ?_
  have := iR 17 R (fun s hs => by rcases hR s hs with rfl | rfl | rfl | rfl <;> decide) (10 :: L) []
  rw [List.append_nil] at this
  refine this.trans (one rfl (one rfl (one (b := Lt 6 (R.reverse ++ 10 :: L) [16]) rfl ?_)))
  refine (iL 6 R.reverse (fun s hs => by rcases hR s (List.mem_reverse.1 hs) with rfl | rfl | rfl | rfl <;> decide) _ _).trans ?_
  rw [List.reverse_reverse]
  exact one rfl .refl

/-- conversion from unary to binary, once the special token is written -/
theorem conv (X Q) : ∀ (r v : ℕ), Lt 15 (pf (v + 1) v ++ (List.replicate r 3 ++ 11 :: X)) (17 :: Q) ⟶*
      Lt 4 (11 :: X) ((pf (v + r + 1) (v + r + 1)).reverse ++ 17 :: Q)
  | 0, v => incr (v + 1) v _ _ Nat.lt_two_pow_self
  | r + 1, v => by
    refine (incr (v + 1) v _ _ Nat.lt_two_pow_self).trans ?_
    refine one (b := Rt 17 (5 :: (List.replicate r 3 ++ 11 :: X)) ((pf (v + 1) (v + 1)).reverse ++ 17 :: Q)) rfl ?_
    refine (iR 17 _ (fun s hs => by rcases pf_mem _ _ s (List.mem_reverse.1 hs) with rfl | rfl | rfl <;> decide) _ _).trans ?_
    rw [List.reverse_reverse]
    refine one (b := Lt 15 (pf (v + 1) (v + 1) ++ 5 :: (List.replicate r 3 ++ 11 :: X)) (17 :: Q)) rfl ?_
    have := conv X Q r (v + 1)
    rw [pf_snoc (v + 1) (v + 1) Nat.lt_two_pow_self] at this
    rw [show v + (r + 1) + 1 = v + 1 + r + 1 by ring]
    simpa using this
end M22x18
