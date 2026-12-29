import IntermediateMachine.M22x18.Term.RowTexts
/-! One budget of the main loop (`budget_step`), and the start from the input `0^n 1 0^k` (`start`). -/
namespace M22x18.Term
open A3.Term
open M22x18 (Cell haltsBy text S Mprice finalRun)

theorem Rec.intro {f X} (h : ∀ s, Fut (X, s) fun B => ∃ X', Rec f X' ∧ B = (f, X' :: s)) : Rec f X := by
  refine ⟨fun Y => Rec f Y ∨ Y = X, .inr rfl, ?_⟩
  rintro Y (hY | rfl) s
  · exact (hY.out s).andThen fun _ ⟨X', a, b⟩ => fut_now ⟨X', .inl a, b⟩
  · exact (h s).andThen fun _ ⟨X', a, b⟩ => fut_now ⟨X', .inl a, b⟩

/-- The main loop at budget `f`; `n` is the row, `k` the number of zeros after the `1`. -/
def AtBudget (n k f : ℕ) (A : St) : Prop :=
  ∃ st t r N D0 e7 a6 a5 a4 a3 a2 eY a0, Rec (.mk cLoop (r :: N :: D0 :: E7 e7 a6 a5 a4 a3 a2 eY a0)) st ∧ Num f t ∧ Num n a3 ∧
    Dr k D0 ∧ DL RB (text n) N ∧ SL (E7 e7 a6 a5 a4 a3 a2 eY a0) n r ∧
    A = (.mk cLoop (r :: N :: D0 :: E7 e7 a6 a5 a4 a3 a2 eY a0), [st, t])

theorem budget_step {n k f A} (h : AtBudget n k f A) :
    (Mprice f n ≤ k → (finalRun n (S f n) f).isSome = true → Halts A) ∧
    (Mprice f n ≤ k → (finalRun n (S f n) f).isSome = false → Fut1 A (AtBudget n k (f + 1))) ∧
    (¬ Mprice f n ≤ k → ¬ Halts A) := by
  obtain ⟨st, t, r, N, D0, e7, a6, a5, a4, a3, a2, eY, a0, hst, ht, hn, hD, hN, hr, rfl⟩ := h
  -- the list of the `2^n` texts
  have hL : PP (texts n) fun s => (.mk p63 (t :: st :: r :: N :: D0 :: E7 e7 a6 a5 a4 a3 a2 eY a0), s) := by
    have hF : ∀ z s, Fut (.mk p62 (t :: st :: r :: N :: D0 :: E7 e7 a6 a5 a4 a3 a2 eY a0), z :: s)
        (· = (.mk cCons e7, .mk cI (t :: st :: r :: N :: D0 :: E7 e7 a6 a5 a4 a3 a2 eY a0) :: z :: s)) := fun z s => by
      adv until cCons; exact fut_now rfl
    have h1 := pp_iter hF (pp_sl (2 ^ n - 1 - n) n r hr) n _ (hn _ r)
    have h2 := pp_empty (Lam := .mk p60 (.mk p62 (t :: st :: r :: N :: D0 :: E7 e7 a6 a5 a4 a3 a2 eY a0) :: t :: st :: r :: N :: D0 ::
      E7 e7 a6 a5 a4 a3 a2 eY a0)) hF (h1.pre fun s => by adv; exact fut_now rfl)
    unfold texts
    rw [List.replicate_succ, List.cons_append]
    exact h2.pre fun s => by adv until p62; exact fut_now rfl
  -- `2^n` times `cJ`
  have hI := doubles n _ (hn (.mk cTwo (EJ t st r N D0 e7 a6 a5 a4 a3 a2 eY a0)) (.mk cJ (EJ t st r N D0 e7 a6 a5 a4 a3 a2 eY a0))) 0
    (.mk cBase (EJ t st r N D0 e7 a6 a5 a4 a3 a2 eY a0)) fun s => fut_now rfl
  rw [Nat.add_zero, ← texts_length n] at hI
  obtain ⟨h1, h2⟩ := watched_loop (s := []) ht hD _ _ 0 _ (.mk cI (t :: st :: r :: N :: D0 :: E7 e7 a6 a5 a4 a3 a2 eY a0)) hI hL (DL.nil RC _)
  rw [price_le_iff, sum_erasures, Nat.zero_add] at h1
  rw [price_le_iff] at h2
  have h0 : Fut (step (.mk cLoop (r :: N :: D0 :: E7 e7 a6 a5 a4 a3 a2 eY a0), [st, t])) (· = (a3, .mk cTwo (EJ t st r N D0 e7 a6 a5 a4 a3 a2 eY a0) ::
      .mk cJ (EJ t st r N D0 e7 a6 a5 a4 a3 a2 eY a0) :: .mk cBase (EJ t st r N D0 e7 a6 a5 a4 a3 a2 eY a0) ::
      .mk p63 (t :: st :: r :: N :: D0 :: E7 e7 a6 a5 a4 a3 a2 eY a0) :: .mk cI (t :: st :: r :: N :: D0 :: E7 e7 a6 a5 a4 a3 a2 eY a0) :: [])) := by
    adv; exact fut_now rfl
  have h0' : ∀ {P}, Fut (step (.mk cLoop (r :: N :: D0 :: E7 e7 a6 a5 a4 a3 a2 eY a0), [st, t])) P →
      Fut1 (.mk cLoop (r :: N :: D0 :: E7 e7 a6 a5 a4 a3 a2 eY a0), [st, t]) P := fun h => .of (fut_now rfl) h
  refine ⟨fun hp ha => ?_, fun hp ha => ?_, fun hp hh => ?_⟩
  · obtain ⟨i, L', S', hS', e⟩ := h1 hp
    refine Halts.of_step (Fut.halts h0 (Fut.halts (reaches e) ((row_step ht hD hN hS').1 ha)))
  · refine h0' (use_eq h0 ((h1 hp).andThen ?_))
    rintro _ ⟨L', S', hS', rfl⟩
    refine ((row_step ht hD hN hS').2 ha).andThen ?_
    rintro _ ⟨t', ht', rfl⟩
    refine (hst.out _).andThen ?_
    rintro _ ⟨st', hst', rfl⟩
    exact fut_now ⟨st', t', r, N, D0, e7, a6, a5, a4, a3, a2, eY, a0, hst', ht', hn, hD, hN, hr, rfl⟩
  · refine h2 hp ((Fut.halts_iff h0).1 ?_)
    obtain ⟨n, hh⟩ := hh
    exact ⟨n - 1, final_sub (m := 1) hh⟩

theorem Dr.red {X Y} (h : ∀ s, Fut (X, s) (· = (Y, s))) : ∀ {m}, Dr m Y → Dr m X
  | 0, ⟨P, h1, h2⟩ => by
    refine ⟨fun Z => P Z ∨ Z = X, .inr rfl, ?_⟩
    rintro Z (hZ | rfl) κ s
    · exact (h2 _ hZ κ s).andThen fun _ ⟨o, T, a, b, c⟩ => fut_now ⟨o, T, a, .inl b, c⟩
    · exact use_eq (h _) ((h2 _ h1 κ s).andThen fun _ ⟨o, T, a, b, c⟩ => fut_now ⟨o, T, a, .inl b, c⟩)
  | _ + 1, k => fun κ s => use_eq (h _) (k κ s)
/-- `D0`: `k` good elements, then bad ones. -/
theorem dr_input {k a6 a5 a4 a3 a2 eY a0 e7} (hk : Num k a5) : Dr k (.mk p71 (E7 e7 a6 a5 a4 a3 a2 eY a0)) := by
  have base : Dr 0 (.mk p70 (E7 e7 a6 a5 a4 a3 a2 eY a0)) := by
    refine ⟨Rec (.mk p69 (E7 e7 a6 a5 a4 a3 a2 eY a0)), .intro fun s => ?_, fun X hX κ s => ?_⟩
    · adv until cY; exact Y_rec _ _ _
    · refine (hX.out _).andThen ?_
      rintro _ ⟨X', hX', rfl⟩
      adv; exact fut_now ⟨_, _, bad_delta _, hX', rfl⟩
  have key : ∀ j X, IterC (.mk p66 (E7 e7 a6 a5 a4 a3 a2 eY a0)) (.mk p70 (E7 e7 a6 a5 a4 a3 a2 eY a0)) j (fun s => (X, s)) → Dr j X := by
    intro j
    induction j with
    | zero => intro X h; exact Dr.red h base
    | succ j ih =>
      rintro X ⟨Y, hY, hX⟩ κ s
      refine use_eq (hX _) ?_
      adv; exact fut_now ⟨_, _, fun x s => by adv; exact fut_now rfl, ih Y hY, rfl⟩
  exact key k _ ((hk _ _).pre fun s => by adv; exact fut_now rfl)

theorem start (n k : ℕ) : Fut (.mk mainTerm [], [.mk (listTerm (inputPair n k)) []]) (AtBudget n k 2) := by
  adv until cY; refine (Y_rec _ _ _).andThen ?_
  rintro _ ⟨R, hR, rfl⟩
  refine (count_to_one n hR (num_zero _) (ll_liste _ _)).andThen ?_
  rintro _ ⟨a3, a4, h3, h4, rfl⟩
  adv until cY; refine (Y_rec _ _ _).andThen ?_
  rintro _ ⟨R', hR', rfl⟩
  refine (count_to_end k hR' (num_zero _) h4).andThen ?_
  rintro _ ⟨a5, a6, h5, _, rfl⟩
  rw [Nat.zero_add] at h3 h5
  adv
  -- the list of the texts, advanced by `n`
  have hz : ∀ e7 a2 eY a0, TL (E7 e7 a6 a5 a4 a3 a2 eY a0) 0 fun s => (.mk p16 (E7 e7 a6 a5 a4 a3 a2 eY a0), s) := by
    intro e7 a2 eY a0 κ s
    adv; refine fut_now ⟨_, _, DL.nil RB _, .top (.intro fun s => ?_), rfl⟩
    adv until cY; exact Y_rec _ _ _
  refine (tl_iter (fun p X h => h.out) (hz _ _ _ _) n _ (h3 _ _) _ _).andThen ?_
  rintro _ ⟨N, r, hN, hr, rfl⟩
  rw [Nat.zero_add] at hN hr
  adv until cY; refine (Y_rec _ _ _).andThen ?_
  rintro _ ⟨st, hst, rfl⟩
  exact fut_now ⟨st, _, r, N, _, _, a6, a5, a4, a3, _, _, _, hst, num_two _, h3, dr_input h5, hN, hr, rfl⟩
end M22x18.Term
