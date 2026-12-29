import IntermediateMachine.M16x12.Word
/-! A complete stage with an arbitrary ruler word. -/

namespace M16x12Word
open Relation
open M16x12Half (D ds Rd Pg Ovf Sta rul bd Kbd Bbd tl dg ra enc Ok fullSweep pf pf_mem pf_text pf_snoc incr launch conv eff one iL iR swR fa_app fa_rep fa_dg
  rep_snoc push stageX q0_tail qq)
open M16x12Half.D
open M22x18 (Cell Cmd parse round roundDel runGo cap text sp q0 Reste Bon round_spec)

def between (W : List (Fin 12)) (e : Fin 12) (k : ℕ) (w : List Bool) (J u : ℕ) (q : List Cell) : D :=
  Lt 11 W (e :: (List.replicate k 11 ++ (w.map dg ++ tl J u q)))

theorem fullRun (e : Fin 12) (he : e = 10 ∨ e = 8) (k : ℕ) (w : List Bool) (J : ℕ) :
    ∀ (f : ℕ) (W : List (Fin 12)) (u : ℕ) (q : List Cell), RW W → fu W = f → Ok J u q →
      (∃ W' d, Mm W W' ∧ Rd (between W e k w J u q) (Lt 13 (bd e k W') (w.map dg ++ List.replicate (J + d) 6))) ∨
      ∃ W' u' q', Mm W W' ∧ fu W' = 0 ∧ Ok J u' q' ∧ Rd (between W e k w J u q) (between W' e k w J u' q')
  | 0, W, u, q, hW, h, hq => .inr ⟨W, u, q, .rfl' hW, h, hq, .refl⟩
  | f + 1, W, u, q, hW, h, hq => by
    obtain ⟨W1, m1, h1, r1⟩ := use W hW f h
    have a : Rd (between W e k w J u q) (Rt 1 (bd e k W1) (w.map dg ++ tl J u q)) := (r1 _).trans (Bbd e he k _ _)
    have r := fullSweep (bd e k W1) J w [] q u hq
    cases hr : round (parse w) q u with
    | none =>
      rw [hr] at r
      exact .inl ⟨W1, _, m1, a.trans (by simpa using r)⟩
    | some z =>
      obtain ⟨q', u'⟩ := z
      rw [hr] at r
      obtain ⟨o, -, -, r4⟩ := r
      have b : Rd (between W e k w J u q) (between W1 e k w J u' q') := a.trans (.trans (by simpa using r4) (Kbd e he k _ _))
      rcases fullRun e he k w J f W1 u' q' m1.1 h1 o with ⟨W2, d, m2, r2⟩ | ⟨W2, u2, q2, m2, h2, o2, r2⟩
      · exact .inl ⟨W2, d, m1.trans m2, b.trans r2⟩
      · exact .inr ⟨W2, u2, q2, m1.trans m2, h2, o2, b.trans r2⟩

def StaW (W : List (Fin 12)) (n x J : ℕ) : D := Lt 14 (List.replicate J 6 ++ (pf n x ++ 10 :: W)) []

def OvfW (W : List (Fin 12)) (n J : ℕ) : D := Rt 0 (8 :: W) (List.replicate n 1 ++ List.replicate J 6)

theorem staW_over {W n x J} (h : x + 1 = 2 ^ n) : Rd (StaW W n x J) (OvfW W n J) := by
  refine (iL 14 _ (fa_rep (by decide) J) _ _).trans ((M16x12Half.over n x _ _ h).trans (one ?_ .refl))
  simp; rfl

theorem toStaW {W n x J u} {q : List Cell} {k : ℕ} (hk : (pf n x).reverse = List.replicate k 11 ++ (text x).map dg)
    (h1 : Cell.spec ∉ q.tail) (h2 : ∀ q', q = Cell.spec :: q' → J = 0 ∧ u = 0) (s : Fin 16) (hs : s = 12 ∨ s = 8) :
    Rd (Rt s W (10 :: (List.replicate k 11 ++ ((text x).map dg ++ tl J u q)))) (StaW W n x (J + sp q)) := by
  refine one (b := Rt 12 (10 :: W) (List.replicate k 11 ++ ((text x).map dg ++ tl J u q))) (by rcases hs with rfl | rfl <;> rfl) ?_
  have := eff (List.replicate k 11 ++ (text x).map dg) (fa_app (fa_rep (by decide) _) (fa_dg (by decide) (by decide) _)) J u q h1 h2 10 W
  rw [← hk, List.reverse_reverse, hk, List.append_assoc] at this
  exact this

theorem staW_run {W n x J} (h : x + 1 < 2 ^ n) (hW : RW W) :
    DoneRun (StaW W n x J) ∨ ∃ W' J', Mm W W' ∧ Rd (StaW W n x J) (StaW W' n (x + 1) J') := by
  obtain ⟨k, hk⟩ := pf_text n (x + 1) h
  have a : Rd (StaW W n x J) (between W 10 k (text (x + 1)) J 0 [Cell.tok]) := by
    refine (iL 14 _ (fa_rep (by decide) J) _ _).trans ((incr n x _ _ h).trans ((launch _ ?_ _).trans ?_))
    · refine fa_app (fun s hs => ?_) ?_
      · rcases pf_mem n _ s (List.mem_reverse.1 hs) with rfl | rfl | rfl <;> simp
      · simp
    · rw [hk]; simp only [between, tl]; simp [enc]; exact .refl
  rcases fullRun 10 (.inl rfl) k (text (x + 1)) J _ W 0 [Cell.tok] hW rfl ⟨false, 1, [], rfl, fun _ => le_rfl, by simp⟩ with
    ⟨W1, d, m1, r1⟩ | ⟨W1, u, q, m1, h1, o, r1⟩
  · have c : Rd (StaW W n x J) (Lt 6 W1 (10 :: (List.replicate k 11 ++ ((text (x + 1)).map dg ++ List.replicate (J + d) 6)))) := by
      refine a.trans (r1.trans ((iL 13 _ (fa_rep (by decide) k) _ _).trans (one ?_ .refl)))
      simp; rfl
    rcases price W1 m1.1 with p | ⟨W2, m2, r2⟩
    · exact .inl (.pre c (p _ _ (.inr rfl)))
    · refine .inr ⟨W2, J + d, m1.trans m2, c.trans ((r2 _).trans ?_)⟩
      simpa [tl, sp] using toStaW (J := J + d) (u := 0) (q := []) hk (by simp) (by simp) 12 (.inl rfl)
  · obtain ⟨W2, m2, r2⟩ := rest W1 m1.1 h1
    exact .inr ⟨W2, _, m1.trans m2, a.trans (r1.trans ((r2 _).trans (toStaW hk o.sp o.s0 12 (.inl rfl))))⟩

theorem fullStageW {n} : ∀ (j x J : ℕ) (W : List (Fin 12)), RW W → x + j + 1 = 2 ^ n →
    DoneRun (StaW W n x J) ∨ ∃ W' J', Mm W W' ∧ Rd (StaW W n x J) (OvfW W' n J')
  | 0, x, J, W, hW, h => .inr ⟨W, J, .rfl' hW, staW_over h⟩
  | j + 1, x, J, W, hW, h => by
    rcases staW_run (n := n) (J := J) (show x + 1 < 2 ^ n by omega) hW with i | ⟨W1, J1, m1, r1⟩
    · exact .inl i
    · rcases fullStageW (n := n) j (x + 1) J1 W1 m1.1 (by omega) with i | ⟨W2, J2, m2, r2⟩
      · exact .inl (.pre r1 i)
      · exact .inr ⟨W2, J2, m1.trans m2, r1.trans r2⟩

theorem startRunW {W n J} (hn : 1 ≤ n) :
    ∃ k, (pf n n).reverse = List.replicate k 11 ++ (text n).map dg ∧ Rd (OvfW W n J) (between W 8 k (text n) 0 0 (q0 n J)) := by
  obtain ⟨k, hk⟩ := pf_text n n Nat.lt_two_pow_self
  refine ⟨k, hk, ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  refine one (b := Rt 0 (5 :: 8 :: W) (List.replicate r 1 ++ List.replicate J 6)) rfl ?_
  have s1 := swR 0 (fun s => if s = 1 then 5 else 9) (List.replicate r 1 ++ List.replicate J 6)
    (fa_app (fa_rep (by decide) _) (fa_rep (by decide) _)) (5 :: 8 :: W) []
  have e1 : ((List.replicate r (1 : Fin 12) ++ List.replicate J 6).map fun s => if s = 1 then (5 : Fin 12) else 9).reverse ++ 5 :: 8 :: W
      = List.replicate J 9 ++ 5 :: (List.replicate r 5 ++ 8 :: W) := by
    simp [rep_snoc]
  rw [List.append_nil, e1] at s1
  refine s1.trans (one (b := Lt 14 (List.replicate J 9 ++ 5 :: (List.replicate r 5 ++ 8 :: W)) [9]) rfl ?_)
  have s2 := iL 14 (List.replicate J 9) (fa_rep (by decide) _) (5 :: (List.replicate r 5 ++ 8 :: W)) [9]
  rw [List.reverse_replicate, ← List.replicate_succ'] at s2
  refine s2.trans (one (b := Lt 4 (List.replicate r 5 ++ 8 :: W) (2 :: List.replicate (J + 1) 9)) rfl ?_)
  cases r with
  | zero =>
    have hk' : k = 0 := by
      have := congrArg List.length hk
      simp [pf, text] at this; omega
    subst hk'
    refine one rfl ?_
    simp [between, tl, q0, text, enc, dg, push]
    exact .refl
  | succ r =>
    refine one (b := Rt 15 (11 :: (List.replicate r 5 ++ 8 :: W)) (2 :: List.replicate (J + 1) 9)) rfl ?_
    rw [List.replicate_succ]
    refine one rfl (one (b := Lt 14 (pf 2 1 ++ (List.replicate r 5 ++ 8 :: W)) (7 :: List.replicate J 9)) rfl ?_)
    refine (conv W (List.replicate J 9) r 1).trans ?_
    rw [show 1 + r + 1 = r + 1 + 1 by ring, hk]
    refine one rfl ?_
    simp [between, tl, q0, enc]
    exact .refl

theorem g_onlyW {W n} (hW : RW W) (hn : 2 ≤ n) {f} (hf : fu W = f + 1) : DoneRun (OvfW W n 0) := by
  obtain ⟨k, hk, a⟩ := startRunW (W := W) (J := 0) (n := n) (by omega)
  obtain ⟨x, w, hw⟩ := M16x12Over.text_two n hn
  obtain ⟨W1, -, -, r1⟩ := use W hW f hf
  have q : q0 n 0 = [Cell.spec] := by unfold q0; rw [ite_eq_right (by omega)]; rfl
  rw [q] at a
  have s1 : Rd (between W 8 k (text n) 0 0 [Cell.spec]) (Rt 1 (bd 8 k W1) ((text n).map dg ++ [7])) :=
    (r1 _).trans (Bbd 8 (.inr rfl) k _ _)
  rw [hw] at s1 a
  generalize bd 8 k W1 = L at s1
  have s2 : Rd (Rt 1 L ((true :: x :: w).map dg ++ [7])) (Rt (bif x then 5 else 3) (ra x :: 4 :: L) (w.map dg ++ [7])) :=
    one (b := Rt 2 (4 :: L) ((x :: w).map dg ++ [7])) rfl (one (by cases x <;> rfl) .refl)
  have s3 : Rd (Rt (bif x then 5 else 3) (ra x :: 4 :: L) (w.map dg ++ [7]))
      (Rt (bif x then 5 else 3) ((w.map dg).reverse ++ ra x :: 4 :: L) [7]) :=
    iR _ _ (by cases x <;> exact fa_dg (by decide) (by decide) _) _ _
  have s4 : Rd (Rt (bif x then 5 else 3) ((w.map dg).reverse ++ ra x :: 4 :: L) [7])
      (Lt 8 (7 :: ((w.map dg).reverse ++ ra x :: 4 :: L)) [bif x then 4 else 3]) :=
    one (b := Rt (bif x then 6 else 4) (7 :: ((w.map dg).reverse ++ ra x :: 4 :: L)) []) (by cases x <;> rfl)
      (one (by cases x <;> rfl) .refl)
  exact ⟨_, a.trans (s1.trans (s2.trans (s3.trans s4))), .inl rfl⟩

theorem finW {W n u} {q : List Cell} {k : ℕ} (hW : RW W) (hf : fu W = 0)
    (hk : (pf n n).reverse = List.replicate k 11 ++ (text n).map dg)
    (h1 : Cell.spec ∉ q.tail) (h2 : ∀ q', q = Cell.spec :: q' → (0 : ℕ) = 0 ∧ u = 0) :
    DoneRun (between W 8 k (text n) 0 u q) ∨
    (∃ W' J', RW W' ∧ W'.count 8 + 1 = W.count 8 ∧ Rd (between W 8 k (text n) 0 u q) (StaW W' n n J')) ∨
    ∃ ρ J', true ∈ ρ ∧ Rd (between W 8 k (text n) 0 u q) (Sta ρ n n J' 0) := by
  obtain ⟨W1, m1, r1⟩ := rest W hW hf
  have b : Rd (between W 8 k (text n) 0 u q) (Lt 9 W1 (10 :: (List.replicate k 11 ++ ((text n).map dg ++ tl 0 u q)))) :=
    (r1 _).trans (one rfl .refl)
  by_cases h8 : 8 ∈ W1
  · obtain ⟨W2, m2, e2, r2⟩ := tick W1 m1.1 h8
    exact .inr (.inl ⟨W2, _, m2, by rw [e2, m1.2], b.trans ((r2 _).trans (toStaW hk h1 h2 12 (.inl rfl)))⟩)
  · rcases turn W1 m1.1 h8 with i | ⟨ρ, hρ, r2⟩
    · exact .inl (.pre b (i _))
    · exact .inr (.inr ⟨ρ, _, hρ, b.trans ((r2 _).trans (toStaW hk h1 h2 8 (.inr rfl)))⟩)

theorem finalRunStageW {W n J} (hn : 1 ≤ n) (hW : RW W) :
    DoneRun (OvfW W n J) ∨ (∃ W' J', RW W' ∧ W'.count 8 + 1 = W.count 8 ∧ Rd (OvfW W n J) (StaW W' n n J')) ∨
    ∃ ρ J', true ∈ ρ ∧ Rd (OvfW W n J) (Sta ρ n n J' 0) := by
  obtain ⟨k, hk, a⟩ := startRunW (W := W) (J := J) hn
  have key : ∀ {W1 u q}, Mm W W1 → fu W1 = 0 → Cell.spec ∉ q.tail → (∀ q', q = Cell.spec :: q' → (0 : ℕ) = 0 ∧ u = 0) →
      Rd (OvfW W n J) (between W1 8 k (text n) 0 u q) →
      DoneRun (OvfW W n J) ∨ (∃ W' J', RW W' ∧ W'.count 8 + 1 = W.count 8 ∧ Rd (OvfW W n J) (StaW W' n n J')) ∨
        ∃ ρ J', true ∈ ρ ∧ Rd (OvfW W n J) (Sta ρ n n J' 0) := by
    intro W1 u q m1 hf h1 h2 r
    rcases finW m1.1 hf hk h1 h2 with i | ⟨W2, J', w2, c2, r2⟩ | ⟨ρ, J', hρ, r2⟩
    · exact .inl (.pre r i)
    · exact .inr (.inl ⟨W2, J', w2, by rw [c2, m1.2], r.trans r2⟩)
    · exact .inr (.inr ⟨ρ, J', hρ, r.trans r2⟩)
  cases hf : fu W with
  | zero => exact key (.rfl' hW) hf (q0_tail n J) (fun _ _ => ⟨rfl, rfl⟩) a
  | succ f =>
    by_cases hJ : 2 ≤ n → 1 ≤ J
    · have ok : Ok 0 0 (q0 n J) := by
        unfold q0; split
        · exact ⟨false, J + 1, [], by simp [qq], fun _ => by omega, by simp⟩
        · next h1 => exact ⟨true, J, [], by simp [qq], fun _ => hJ (by omega), fun _ => ⟨rfl, rfl⟩⟩
      rcases fullRun 8 (.inr rfl) k (text n) 0 _ W 0 (q0 n J) hW rfl ok with ⟨W1, d, m1, r1⟩ | ⟨W1, u, q, m1, h1, o, r1⟩
      · exact .inl ⟨_, a.trans (r1.trans (iL 13 _ (fa_rep (by decide) k) _ _)), .inl rfl⟩
      · exact key m1 h1 o.sp o.s0 (a.trans r1)
    · simp only [not_forall, not_le] at hJ
      obtain ⟨h2, h3⟩ := hJ
      obtain rfl : J = 0 := by omega
      exact .inl (g_onlyW hW h2 hf)

theorem to_canonical {n : ℕ} (hn : 1 ≤ n) : ∀ (i : ℕ) (W : List (Fin 12)) (J : ℕ), RW W → W.count 8 = i →
    DoneRun (OvfW W n J) ∨ ∃ ρ J', true ∈ ρ ∧ Rd (OvfW W n J) (Ovf ρ n J' 0) := by
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  intro i
  induction i with
  | zero =>
    intro W J hW hi
    rcases finalRunStageW (J := J) hn hW with h | ⟨W', J', -, c, -⟩ | ⟨ρ, J', hρ, r⟩
    · exact .inl h
    · omega
    · exact canon hlt hρ r
  | succ i ih =>
    intro W J hW hi
    rcases finalRunStageW (J := J) hn hW with h | ⟨W1, J1, w1, c1, r1⟩ | ⟨ρ, J', hρ, r⟩
    · exact .inl h
    · rcases fullStageW (n := n) (2 ^ n - n - 1) n J1 W1 w1 (by omega) with h | ⟨W2, J2, m2, r2⟩
      · exact .inl (.pre r1 h)
      · rcases ih W2 J2 m2.1 (by rw [m2.2]; omega) with h | ⟨ρ, J3, hρ, r3⟩
        · exact .inl (.pre (r1.trans r2) h)
        · exact .inr ⟨ρ, J3, hρ, r1.trans (r2.trans r3)⟩
    · exact canon hlt hρ r
where
  canon {n : ℕ} {d : D} (hlt : n < 2 ^ n) {ρ : List Bool} {J' : ℕ} (hρ : true ∈ ρ) (r : Rd d (Sta ρ n n J' 0)) :
      DoneRun d ∨ ∃ ρ J', true ∈ ρ ∧ Rd d (Ovf ρ n J' 0) := by
    have e := stageX (n := n) (Nat.zero_le (cap ρ)) hρ (2 ^ n - n - 1) n J' (by omega)
    by_cases hb : ∀ y ∈ Reste n n, Bon (ρ.findIdx id) 0 y
    · exact .inr ⟨_, _, hρ, r.trans (e.1 hb)⟩
    · simp only [not_forall] at hb
      obtain ⟨y, hy, h⟩ := hb
      obtain ⟨e1, g1, g2⟩ := e.2 ⟨y, hy, h⟩
      exact .inl ⟨e1, r.trans g1, .inr g2⟩
end M16x12Word
