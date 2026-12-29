import IntermediateMachine.M22x18.Term.Rounds
/-! The loop over the watched texts (`cJ`, once for each text), then the run of the row. -/
namespace M22x18.Term
open A3.Term
open M22x18 (Cell haltsBy)

theorem reaches {A B n} (h : run n A = B) : Fut A (· = B) := ⟨n, h⟩
/-- `c` begins with the texts `ls`. -/
def PP : List (List Bool) → Cp → Prop
  | [], _ => True
  | l :: ls, c => ∀ k s, Fut (c (k :: s)) fun B => ∃ h T, DL RB l h ∧ PP ls (fun s => (T, s)) ∧ B = (k, h :: T :: s)
/-- Deletions made by a watched text. -/
def eff (f : ℕ) (l : List Bool) : ℕ := ((haltsBy l [Cell.tok] f).map Prod.snd).getD 0

section
variable {t st r N D0 : Cl} {e7 : List Cl} {a6 a5 a4 a3 a2 : Cl} {eY : List Cl} {a0 : Cl}
/-- Environment of `cJ` and `cBase`. -/
abbrev EJ (t st r N D0 : Cl) (e7 : List Cl) (a6 a5 a4 a3 a2 : Cl) (eY : List Cl) (a0 : Cl) : List Cl :=
  .mk cRun (ER t st r N D0 e7 a6 a5 a4 a3 a2 eY a0) :: ER t st r N D0 e7 a6 a5 a4 a3 a2 eY a0

theorem cons_dl {c B e E} (hB : RC c B) (hE : ∀ z s, Fut (E, z :: s) (· = (.mk cCons e, B :: z :: s))) : DL RC [c] E :=
  fun z _ hr => LL.pre (fun s => hE z s) (ll_cons (e := e) hB hr)

theorem watched_loop {f m s} (ht : Num f t) (hD : Dr m D0) : ∀ (ls : List (List Bool)) (cc : Cp) (c : ℕ) (Lam S : Cl),
    IterC (.mk cJ (EJ t st r N D0 e7 a6 a5 a4 a3 a2 eY a0)) (.mk cBase (EJ t st r N D0 e7 a6 a5 a4 a3 a2 eY a0)) ls.length cc →
    PP ls (fun s => (Lam, s)) → DL RC (Toks c) S →
    ((∀ l ∈ ls, ∀ T u, haltsBy l [.tok] f = some (T, u) → T ≤ m) → Fut (cc (Lam :: S :: s)) fun B => ∃ L' S',
      DL RC (Toks (c + (ls.map (eff f)).sum)) S' ∧ B = (.mk cBase (EJ t st r N D0 e7 a6 a5 a4 a3 a2 eY a0), L' :: S' :: s)) ∧
    (¬ (∀ l ∈ ls, ∀ T u, haltsBy l [.tok] f = some (T, u) → T ≤ m) → ¬ Halts (cc (Lam :: S :: s))) := by
  intro ls
  induction ls with
  | nil =>
    intro cc c Lam S hc _ hS
    exact ⟨fun _ => (hc _).andThen fun _ h => fut_now ⟨Lam, S, hS, h⟩, fun h => absurd (fun _ h => by cases h) h⟩
  | cons l ls ih =>
    rintro cc c Lam S ⟨X, hX, hc⟩ hL hS
    -- up to the end of the run of `l`
    have key : Fut (cc (Lam :: S :: s)) fun B => ∃ W L', DL RB l W ∧ PP ls (fun s => (L', s)) ∧
        Fin2 (.mk p21 (L' :: W :: S :: Lam :: X :: EJ t st r N D0 e7 a6 a5 a4 a3 a2 eY a0))
          (.mk l29 (L' :: W :: S :: Lam :: X :: EJ t st r N D0 e7 a6 a5 a4 a3 a2 eY a0)) c m 0 s (haltsBy l [.tok] f) B := by
      refine use_eq (hc _) ?_
      adv; refine (hL _ _).andThen ?_
      rintro _ ⟨W, L', hW, hL', rfl⟩
      adv until cRun
      refine (run_rounds hW ht hD (cons_dl (e := e7) (rc_tok (L' :: W :: S :: Lam :: X :: EJ t st r N D0 e7 a6 a5 a4 a3 a2 eY a0)) fun z s => ?_) hS).andThen fun B hB => fut_now ⟨W, L', hW, hL', hB⟩
      adv until cCons; exact fut_now rfl
    obtain ⟨n0, W, L', hW, hL', hB⟩ := key
    unfold Fin2 at hB
    split at hB
    · rename_i e1
      have p : Fut (cc (Lam :: S :: s)) (· = (X, L' :: S :: s)) := use_eq (reaches hB) (by adv; exact fut_now rfl)
      obtain ⟨i1, i2⟩ := ih (fun s => (X, s)) c L' S hX hL' hS
      have e2 : eff f l = 0 := by simp [eff, e1]
      constructor
      · intro h
        rw [List.map_cons, List.sum_cons, e2, Nat.zero_add]
        exact use_eq p (i1 fun l hl => h l (List.mem_cons_of_mem _ hl))
      · intro h
        rw [Fut.halts_iff p]
        refine i2 fun h' => h fun l1 hl => ?_
        rcases List.mem_cons.1 hl with rfl | hl
        · intro T u e3; rw [e1] at e3; cases e3
        · exact h' l1 hl
    · rename_i T u e1
      obtain ⟨o, A, hA, h1, h2, hB⟩ := hB
      have p : Fut (cc (Lam :: S :: s)) (· = (o, .mk p19 (A :: o :: L' :: W :: S :: Lam :: X :: EJ t st r N D0 e7 a6 a5 a4 a3 a2 eY a0) :: s)) :=
        use_eq (reaches hB) (by adv; exact fut_now rfl)
      by_cases hT : T ≤ m
      · have p2 : Fut (cc (Lam :: S :: s)) (· = (X, L' :: A :: s)) :=
          use_eq p (use_eq (h1 (by omega) _ _) (by adv; exact fut_now rfl))
        obtain ⟨i1, i2⟩ := ih (fun s => (X, s)) (c + u) L' A hX hL' hA
        have e2 : eff f l = u := by simp [eff, e1]
        constructor
        · intro h
          rw [List.map_cons, List.sum_cons, e2, ← Nat.add_assoc]
          exact use_eq p2 (i1 fun l hl => h l (List.mem_cons_of_mem _ hl))
        · intro h
          rw [Fut.halts_iff p2]
          refine i2 fun h' => h fun l1 hl => ?_
          rcases List.mem_cons.1 hl with rfl | hl
          · intro T' u' e3; rw [e1] at e3; cases e3; exact hT
          · exact h' l1 hl
      · exact ⟨fun h => absurd (h l List.mem_cons_self T u e1) hT, fun _ => by
          rw [Fut.halts_iff p]; exact h2 (by omega) _⟩

/-- `cBase`: the row itself; either it halts (a weak head normal form is reached) or we pass to the next budget. -/
theorem row_step {f m c n Lam S} (ht : Num f t) (hD : Dr m D0) (hN : DL RB (M22x18.text n) N) (hS : DL RC (Toks c) S) :
    ((M22x18.finalRun n c f).isSome = true → Halts (.mk cBase (EJ t st r N D0 e7 a6 a5 a4 a3 a2 eY a0), [Lam, S])) ∧
    ((M22x18.finalRun n c f).isSome = false → Fut (.mk cBase (EJ t st r N D0 e7 a6 a5 a4 a3 a2 eY a0), [Lam, S])
      fun B => ∃ t', Num (f + 1) t' ∧ B = (st, [t'])) := by
  have key : Fut (.mk cBase (EJ t st r N D0 e7 a6 a5 a4 a3 a2 eY a0), [Lam, S])
      (Fin2 (.mk p28 (S :: Lam :: EJ t st r N D0 e7 a6 a5 a4 a3 a2 eY a0)) (.mk l31 (S :: Lam :: EJ t st r N D0 e7 a6 a5 a4 a3 a2 eY a0))
        0 m 0 [] (M22x18.finalRun n c f)) := by
    adv until cRun
    refine run_rounds hN ht hD (fun z r' hr => ?_) (DL.nil RC _)
    refine LL.pre (fun s => ?_) (ll_cons (e := e7) (rc_spec (z :: S :: Lam :: EJ t st r N D0 e7 a6 a5 a4 a3 a2 eY a0))
      (LL.pre (c := fun s => (.mk p17 (z :: S :: Lam :: EJ t st r N D0 e7 a6 a5 a4 a3 a2 eY a0), s)) (fun s => ?_) (hS z r' hr)))
    · adv until cCons; exact fut_now rfl
    · adv; exact fut_now rfl
  obtain ⟨n0, hB⟩ := key
  unfold Fin2 at hB
  constructor
  · intro h
    split at hB
    · rename_i e1; rw [e1] at h; cases h
    · obtain ⟨o, A, _, _, _, hB⟩ := hB
      refine Fut.halts ⟨n0, hB⟩ ⟨2, _, _, rfl⟩
  · intro h
    split at hB
    · refine use_eq (reaches hB) ?_
      adv
      refine fut_now ⟨_, fun g z => ⟨.mk p26 (z :: g :: S :: Lam :: EJ t st r N D0 e7 a6 a5 a4 a3 a2 eY a0), (ht g z).pre fun s => ?_, fun s => ?_⟩, rfl⟩
      · adv; exact fut_now rfl
      · adv; exact fut_now rfl
    · rename_i e1; rw [e1] at h; cases h
end
end M22x18.Term
