import IntermediateMachine.M16x12.Round
import IntermediateMachine.M22x18.Run
/-! A complete run of a text performs `M22x18.runGo`: erasing the queue, incrementing, overflow, conversion to binary. -/

namespace M16x12Half
open D Relation
open M22x18 (Cell Cmd parse round roundDel runGo cap text sp round_spec round_grow)

def bd (e : Fin 12) (k : ℕ) (L : List (Fin 12)) : List (Fin 12) := List.replicate k 11 ++ e :: L

theorem rep_snoc (k : ℕ) (a : Fin 12) (R) : List.replicate k a ++ a :: R = a :: (List.replicate k a ++ R) := by
  rw [← List.cons_append, ← List.replicate_succ, List.replicate_succ', List.append_assoc]; rfl

theorem Kbd (e : Fin 12) (he : e = 10 ∨ e = 8) (k L R) : Lt 10 (bd e k L) R ⟶* Lt 11 L (e :: (List.replicate k 11 ++ R)) := by
  refine (iL 10 _ (fa_rep (by decide) k) _ _).trans (one ?_ .refl)
  rcases he with rfl | rfl <;> simp <;> rfl
theorem Bbd (e : Fin 12) (he : e = 10 ∨ e = 8) (k L R) : Rt 1 L (e :: (List.replicate k 11 ++ R)) ⟶* Rt 1 (bd e k L) R := by
  refine one (b := Rt 1 (e :: L) (List.replicate k 11 ++ R)) (by rcases he with rfl | rfl <;> rfl) ?_
  simpa [bd] using iR 1 _ (fa_rep (by decide) k) (e :: L) R

def between (ρ : List Bool) (e : Fin 12) (k : ℕ) (w : List Bool) (J t T u : ℕ) (q : List Cell) : D :=
  Lt 11 (rul ρ T t) (e :: (List.replicate k 11 ++ (w.map dg ++ tl J u q)))

theorem fullRun (ρ) (e : Fin 12) (he : e = 10 ∨ e = 8) (k : ℕ) (w : List Bool) (J t : ℕ) (ht : t ≤ cap ρ) :
    ∀ (f T u : ℕ) (q : List Cell), T + f = t → Ok J u q →
      match runGo (parse w) q u T f with
      | some (T', d) => T < T' ∧ T' ≤ t ∧ between ρ e k w J t T u q ⟶* Lt 13 (bd e k (rul ρ T' t)) (w.map dg ++ List.replicate (J + d) 6)
      | none => ∃ u' q', Ok J u' q' ∧ u ≤ u' ∧ (Cmd.del ∈ parse w → 0 < f → 0 < u') ∧ (f = 0 → q' = q) ∧
          between ρ e k w J t T u q ⟶* between ρ e k w J t t u' q' ∧ (Cell.spec ∉ q → Cell.spec ∉ q') ∧
          (Cmd.del ∉ parse w → ∀ c q1, q = c :: q1 → c.one = true → ∃ q2, q' = c :: q2)
  | 0, T, u, q, h, hq => by
    simp only [runGo]
    exact ⟨u, q, hq, le_rfl, by simp, by simp, by rw [show T = t by omega], id, fun _ c q1 e _ => ⟨q1, e⟩⟩
  | f + 1, T, u, q, h, hq => by
    have a : between ρ e k w J t T u q ⟶* Rt 1 (bd e k (rul ρ (T + 1) t)) (w.map dg ++ tl J u q) :=
      (use (by omega) ht _).trans (Bbd e he k _ _)
    have r := fullSweep (bd e k (rul ρ (T + 1) t)) J w [] q u hq
    simp only [runGo]
    cases hr : round (parse w) q u with
    | none =>
      rw [hr] at r
      exact ⟨by simp, by omega, a.trans (by simpa using r)⟩
    | some z =>
      obtain ⟨q', u'⟩ := z
      rw [hr] at r
      obtain ⟨r1, r2, r3, r4⟩ := r
      have b : between ρ e k w J t T u q ⟶* between ρ e k w J t (T + 1) u' q' :=
        a.trans (.trans (by simpa using r4) (Kbd e he k _ _))
      have ih := fullRun ρ e he k w J t ht f (T + 1) u' q' (by omega) r1
      revert ih
      simp only
      cases runGo (parse w) q' u' (T + 1) f with
      | some z => rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, b.trans h3⟩
      | none =>
        rintro ⟨u2, q2, h1, h2, h3, _, h5, h6, h7⟩
        exact ⟨u2, q2, h1, by omega, fun hd _ => by have := r3 hd; omega, by simp, b.trans h5, fun hs => h6 (round_spec _ _ _ _ _ hr hs), fun hd c q1 e hc => by
          subst e
          obtain ⟨q3, e3, _⟩ := round_grow _ hd c hc q1 u
          rw [hr] at e3
          simp only [Option.some.injEq, Prod.mk.injEq] at e3
          exact h7 hd c q3 e3.1 hc⟩

def Eff (s : Fin 12) : Prop := s = 5 ∨ s = 3 ∨ s = 4 ∨ s = 9

theorem effT (w : List (Fin 12)) (h : ∀ s ∈ w, Eff s) (G : D) :
    ∀ a X, Lt 14 (a :: X) [] ⟶* G → Rt 12 (a :: X) w ⟶* G := by
  induction w with
  | nil => intro a X hG; exact one rfl hG
  | cons s w ih =>
    intro a X hG
    refine one (b := Rt 12 (0 :: a :: X) w) ?_ (ih (fun s hs => h s (by simp [hs])) 0 (a :: X) (one rfl hG))
    rcases h s (by simp) with rfl | rfl | rfl | rfl <;> rfl

theorem eff (F : List (Fin 12)) (hF : ∀ s ∈ F, idR 12 s) (J u : ℕ) (q : List Cell) (h1 : Cell.spec ∉ q.tail)
    (h2 : ∀ q', q = Cell.spec :: q' → J = 0 ∧ u = 0) (b L) :
    Rt 12 (b :: L) (F ++ tl J u q) ⟶* Lt 14 (List.replicate (J + sp q) 6 ++ (F.reverse ++ b :: L)) [] := by
  have e0 : F ++ tl J u q = (F ++ List.replicate J 6) ++ (List.replicate u 5 ++ q.map enc) := by simp [tl]
  rw [e0]
  refine (iR 12 _ (fa_app hF (fa_rep (by decide) J)) _ _).trans ?_
  have e1 : (F ++ List.replicate J 6).reverse ++ b :: L = List.replicate J 6 ++ (F.reverse ++ b :: L) := by simp
  rw [e1]
  obtain ⟨a, X, e⟩ : ∃ a X, List.replicate J 6 ++ (F.reverse ++ b :: L) = a :: X := by
    cases h : List.replicate J 6 ++ (F.reverse ++ b :: L) with
    | nil => simp at h
    | cons a X => exact ⟨a, X, rfl⟩
  by_cases hs : ∃ q', q = Cell.spec :: q'
  · obtain ⟨q', rfl⟩ := hs
    obtain ⟨rfl, rfl⟩ := h2 q' rfl
    rw [e]
    refine one (b := Rt 12 (6 :: a :: X) (q'.map enc)) rfl
      (effT _ (fa_enc (by simp [Eff]) (by simp [Eff]) (by simp [Eff]) _ h1) _ _ _ ?_)
    rw [← e]; exact .refl
  · have hq : Cell.spec ∉ q := by
      cases q with
      | nil => simp
      | cons c q => intro h; rcases List.mem_cons.1 h with rfl | h
                    · exact hs ⟨q, rfl⟩
                    · exact h1 h
    have s0 : sp q = 0 := by
      rcases q with _ | ⟨(_ | _) | _ | _, q⟩ <;> first | rfl | exact absurd ⟨q, rfl⟩ hs
    have hr : ∀ s ∈ List.replicate u 5 ++ q.map enc, Eff s :=
      fa_app (fa_rep (by simp [Eff]) _) (fa_enc (by simp [Eff]) (by simp [Eff]) (by simp [Eff]) _ hq)
    rw [s0, Nat.add_zero, e]
    exact effT _ hr _ a X .refl

def pf : ℕ → ℕ → List (Fin 12)
  | 0, _ => []
  | n + 1, x => (if x = 0 then 11 else if x % 2 = 1 then 2 else 1) :: pf n (x / 2)

theorem pf_text : ∀ (n x : ℕ), x < 2 ^ n → ∃ k, (pf n x).reverse = List.replicate k 11 ++ (text x).map dg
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

theorem pf_mem (n x : ℕ) : ∀ s ∈ pf n x, s = 1 ∨ s = 2 ∨ s = 11 := by
  induction n generalizing x with
  | zero => simp [pf]
  | succ n ih =>
    intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · split
      · simp
      · split <;> simp
    · exact ih _ s hs

theorem pf_snoc : ∀ (n x : ℕ), x < 2 ^ n → pf (n + 1) x = pf n x ++ [11]
  | 0, x, h => by simp at h; subst h; rfl
  | n + 1, x, h => by
    rw [pf, pf_snoc n (x / 2) (by rw [pow_succ] at h; omega)]; rfl

theorem incr : ∀ (n x : ℕ) (L R), x + 1 < 2 ^ n → Lt 14 (pf n x ++ L) R ⟶* Lt 4 L ((pf n (x + 1)).reverse ++ R)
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
      refine one (b := Lt 14 (pf n (x / 2) ++ L) (1 :: R)) ?_ (by simpa using incr n (x / 2) L (1 :: R) (by omega))
      simp only [pf, hx, h2]; rfl

theorem over : ∀ (n x : ℕ) (L R), x + 1 = 2 ^ n → Lt 14 (pf n x ++ L) R ⟶* Lt 14 L (List.replicate n 1 ++ R)
  | 0, x, L, R, h => .refl
  | n + 1, x, L, R, h => by
    rw [pow_succ] at h
    have hx : x ≠ 0 := by rintro rfl; omega
    have h2 : x % 2 = 1 := by omega
    refine one (b := Lt 14 (pf n (x / 2) ++ L) (1 :: R)) (by simp only [pf, hx, h2]; rfl) ?_
    have := over n (x / 2) L (1 :: R) (by omega)
    rwa [rep_snoc, ← List.cons_append, ← List.replicate_succ] at this

theorem launch (R : List (Fin 12)) (hR : ∀ s ∈ R, s = 1 ∨ s = 2 ∨ s = 11 ∨ s = 6) (L) :
    Lt 4 (10 :: L) R ⟶* Lt 11 L (10 :: (R ++ [9])) := by
  refine one (b := Rt 15 (10 :: L) R) rfl ?_
  have := iR 15 R (fun s hs => by rcases hR s hs with rfl | rfl | rfl | rfl <;> decide) (10 :: L) []
  rw [List.append_nil] at this
  refine this.trans (one (b := Lt 10 (R.reverse ++ 10 :: L) [9]) rfl ?_)
  refine (iL 10 R.reverse (fun s hs => by rcases hR s (List.mem_reverse.1 hs) with rfl | rfl | rfl | rfl <;> decide) _ _).trans ?_
  rw [List.reverse_reverse]
  exact one rfl .refl

theorem conv (X Q) : ∀ (r v : ℕ), Lt 14 (pf (v + 1) v ++ (List.replicate r 5 ++ 8 :: X)) (7 :: Q) ⟶*
      Lt 4 (8 :: X) ((pf (v + r + 1) (v + r + 1)).reverse ++ 7 :: Q)
  | 0, v => incr (v + 1) v _ _ Nat.lt_two_pow_self
  | r + 1, v => by
    refine (incr (v + 1) v _ _ Nat.lt_two_pow_self).trans ?_
    refine one (b := Rt 15 (11 :: (List.replicate r 5 ++ 8 :: X)) ((pf (v + 1) (v + 1)).reverse ++ 7 :: Q)) rfl ?_
    refine (iR 15 _ (fun s hs => by rcases pf_mem _ _ s (List.mem_reverse.1 hs) with rfl | rfl | rfl <;> decide) _ _).trans ?_
    rw [List.reverse_reverse]
    refine one (b := Lt 14 (pf (v + 1) (v + 1) ++ 11 :: (List.replicate r 5 ++ 8 :: X)) (7 :: Q)) rfl ?_
    have := conv X Q r (v + 1)
    rw [pf_snoc (v + 1) (v + 1) Nat.lt_two_pow_self] at this
    rw [show v + (r + 1) + 1 = v + 1 + r + 1 by ring]
    simpa using this
end M16x12Half
