import IntermediateMachine.M22x18.Term.OneRound
/-! A run of `t` rounds (`runGo`), controlled by the list `D`: `k` times `I`, then terms that do not halt. -/
namespace M22x18.Term
open A3.Term
open M22x18 (Cell Cmd parse round roundDel runGo haltsBy)

def Good (o : Cl) : Prop := ∀ x s, Fut (o, x :: s) (· = (x, s))
def Bad (o : Cl) : Prop := ∀ s, ¬ Halts (o, s)
/-- `X`: `k` good elements, then bad ones for ever. -/
def Dr : ℕ → Cl → Prop
  | 0, X => ∃ S : Cl → Prop, S X ∧ ∀ X, S X → ∀ k s, Fut (X, k :: s) fun B => ∃ o T, Bad o ∧ S T ∧ B = (k, o :: T :: s)
  | m + 1, X => ∀ k s, Fut (X, k :: s) fun B => ∃ o T, Good o ∧ Dr m T ∧ B = (k, o :: T :: s)
theorem Dr.out {m X} (h : Dr m X) (k s) : Fut (X, k :: s) fun B => ∃ o T, (0 < m → Good o) ∧ (m = 0 → Bad o) ∧ Dr (m - 1) T ∧
    B = (k, o :: T :: s) := by
  cases m with
  | zero =>
    obtain ⟨S, h1, h2⟩ := h
    exact (h2 X h1 k s).andThen fun _ ⟨o, T, a, b, c⟩ => fut_now ⟨o, T, fun h => absurd h (lt_irrefl 0), fun _ => a, ⟨S, b, h2⟩, c⟩
  | succ m =>
    exact (h k s).andThen fun _ ⟨o, T, a, b, c⟩ => fut_now ⟨o, T, fun _ => a, fun h => absurd h (Nat.succ_ne_zero m), b, c⟩

theorem bad_delta (e) : Bad (.mk p68 e) := by
  intro s
  refine no_halt (P := fun A => ∃ e e' , A = (.mk p87 (.mk l77 e :: e'), s)) ?_ ?_ (run 2 (.mk p68 e, s)) ⟨e, e, rfl⟩ ∘ ?_
  · rintro _ ⟨e, e', rfl⟩ ⟨b, e1, h⟩; cases h
  · rintro _ ⟨e, e', rfl⟩; exact ⟨2, _, _, rfl⟩
  · exact (Fut.halts_iff ⟨2, rfl⟩).1

section
variable {e h w t st r N D0 : Cl} {e7 : List Cl} {a6 a5 a4 a3 a2 : Cl} {eY : List Cl} {a0 : Cl}

/-- Environment of `cRun`. -/
abbrev ER (t st r N D0 : Cl) (e7 : List Cl) (a6 a5 a4 a3 a2 : Cl) (eY : List Cl) (a0 : Cl) : List Cl :=
  t :: st :: r :: N :: D0 :: E7 e7 a6 a5 a4 a3 a2 eY a0

/-- Result of a run that starts at round `T0` with `m` good elements. -/
def Fin2 (e h : Cl) (c m T0 : ℕ) (s : List Cl) (res : Option (ℕ × ℕ)) (B : St) : Prop :=
  match res with
  | none => B = (e, s)
  | some (T, u) => ∃ o A, DL RC (Toks (c + u)) A ∧ (T ≤ T0 + m → Good o) ∧ (T0 + m < T → Bad o) ∧ B = (h, o :: A :: s)

theorem runGo_gt {cs} : ∀ {f q u T0 T u'}, runGo cs q u T0 f = some (T, u') → T0 < T := by
  intro f
  induction f with
  | zero => intro q u T0 T u' h; cases h
  | succ f ih =>
    intro q u T0 T u' h
    rw [runGo] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
    · have := ih h; omega

theorem rounds {l c s} (hw : DL RB l w) : ∀ (f : ℕ) (cc : Cp) (m q u T0 D Q A), 
    IterC (.mk cK (e :: h :: w :: ER t st r N D0 e7 a6 a5 a4 a3 a2 eY a0)) (.mk cB (e :: h :: w :: ER t st r N D0 e7 a6 a5 a4 a3 a2 eY a0)) f cc →
    Dr m D → DL RC q Q → DL RC (Toks (c + u)) A →
    Fut (cc (D :: Q :: A :: s)) (Fin2 e h c m T0 s (runGo (parse l) q u T0 f)) := by
  intro f
  induction f with
  | zero =>
    intro cc m q u T0 D Q A hc hD hQ hA
    refine use_eq (hc _) ?_
    adv; exact fut_now rfl
  | succ f ih =>
    rintro cc m q u T0 D Q A ⟨X, hX, hc⟩ hD hQ hA
    refine use_eq (hc _) ?_
    adv; refine (hD.out _ _).andThen ?_
    rintro _ ⟨o, D', h1, h2, hD', rfl⟩
    adv until cY; refine (Y_rec _ _ _).andThen ?_
    rintro _ ⟨R, hR, rfl⟩
    refine (one_round c s l q u R _ Q A (LL.pre (fun s => by adv; exact fut_now rfl) (hw.fin
      (D' :: o :: D :: X :: e :: h :: w :: ER t st r N D0 e7 a6 a5 a4 a3 a2 eY a0))) hQ hA hR).andThen ?_
    intro B hB
    unfold Fin1 at hB
    rw [runGo]
    split at hB
    · rename_i hr
      obtain ⟨A', hA', rfl⟩ := hB
      rw [hr]
      exact fut_now ⟨o, A', hA', fun _ => h1 (by omega), fun _ => h2 (by omega), rfl⟩
    · rename_i q' u' hr
      obtain ⟨Q', A', hQ', hA', rfl⟩ := hB
      rw [hr]
      refine (ih _ _ q' u' (T0 + 1) D' Q' A' hX hD' hQ' hA').andThen ?_
      intro B hB
      refine fut_now ?_
      unfold Fin2 at hB ⊢
      dsimp only
      split at hB
      · exact hB
      · rename_i T u1 e1
        obtain ⟨o', A1, b1, b2, b3, b4⟩ := hB
        have := runGo_gt e1
        cases m with
        | zero => exact ⟨o', A1, b1, fun h => absurd h (by omega), fun _ => b3 (by omega), b4⟩
        | succ m => exact ⟨o', A1, b1, fun h => b2 (by omega), fun h => b3 (by omega), b4⟩

/-- `cRun`: the run of the text `l` on the queue `q`, with a budget of `f` rounds. -/
theorem run_rounds {l c s f m q D Q A} (hw : DL RB l w) (ht : Num f t) (hD : Dr m D) (hQ : DL RC q Q) (hA : DL RC (Toks c) A) :
    Fut (.mk cRun (ER t st r N D0 e7 a6 a5 a4 a3 a2 eY a0), w :: h :: e :: D :: Q :: A :: s)
      (Fin2 e h c m 0 s (haltsBy l q f)) := by
  adv
  exact rounds hw f _ m q 0 0 D Q A (ht _ _) hD hQ hA
end
end M22x18.Term
