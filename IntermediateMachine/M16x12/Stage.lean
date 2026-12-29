import IntermediateMachine.M16x12.Run
import IntermediateMachine.M22x18.Stage
/-! A complete stage: all the runs, then the final run, then the clock. -/

namespace M16x12Half
open D Relation
open M22x18 (Cell Cmd parse round roundDel runGo cap text sp xRun ajout Bon Reste reste_succ ones_no_del q0 suiv runGo_no_del)

def Sta (ρ : List Bool) (n x J t : ℕ) : D := Lt 14 (List.replicate J 6 ++ (pf n x ++ 10 :: rul ρ 0 t)) []

def Ovf (ρ : List Bool) (n J t : ℕ) : D := Rt 0 (8 :: rul ρ 0 t) (List.replicate n 1 ++ List.replicate J 6)

theorem sta_over {ρ n x J t} (h : x + 1 = 2 ^ n) : Sta ρ n x J t ⟶* Ovf ρ n J t := by
  refine (iL 14 _ (fa_rep (by decide) J) _ _).trans ((over n x _ _ h).trans (one ?_ .refl))
  simp; rfl

theorem toSta {ρ n x J u t} {q : List Cell} {k : ℕ} (hk : (pf n x).reverse = List.replicate k 11 ++ (text x).map dg)
    (h1 : Cell.spec ∉ q.tail) (h2 : ∀ q', q = Cell.spec :: q' → J = 0 ∧ u = 0) (s : Fin 16) (hs : s = 12 ∨ s = 8) :
    Rt s (rul ρ 0 t) (10 :: (List.replicate k 11 ++ ((text x).map dg ++ tl J u q))) ⟶* Sta ρ n x (J + sp q) t := by
  refine one (b := Rt 12 (10 :: rul ρ 0 t) (List.replicate k 11 ++ ((text x).map dg ++ tl J u q))) (by rcases hs with rfl | rfl <;> rfl) ?_
  have := eff (List.replicate k 11 ++ (text x).map dg) (fa_app (fa_rep (by decide) _) (fa_dg (by decide) (by decide) _)) J u q h1 h2 10 (rul ρ 0 t)
  rw [← hk, List.reverse_reverse, hk, List.append_assoc] at this
  exact this

theorem sta_run {ρ n x J t} (h : x + 1 < 2 ^ n) (ht : t ≤ cap ρ) (hρ : true ∈ ρ) :
    match xRun (x + 1) t with
    | none => Sta ρ n x J t ⟶* Sta ρ n (x + 1) J t
    | some (T, d) => (T < ρ.findIdx id → Sta ρ n x J t ⟶* Sta ρ n (x + 1) (J + d) t) ∧
        (ρ.findIdx id ≤ T → ∃ e, Sta ρ n x J t ⟶* e ∧ Pg e) := by
  obtain ⟨k, hk⟩ := pf_text n (x + 1) h
  have a : Sta ρ n x J t ⟶* between ρ 10 k (text (x + 1)) J t 0 0 [Cell.tok] := by
    refine (iL 14 _ (fa_rep (by decide) J) _ _).trans ((incr n x _ _ h).trans ((launch _ ?_ _).trans ?_))
    · refine fa_app (fun s hs => ?_) ?_
      · rcases pf_mem n _ s (List.mem_reverse.1 hs) with rfl | rfl | rfl <;> simp
      · simp
    · rw [hk]; simp only [between, tl]; simp [enc]; exact .refl
  have r := fullRun ρ 10 (.inl rfl) k (text (x + 1)) J t ht t 0 0 [Cell.tok] (by omega)
    ⟨false, 1, [], rfl, fun _ => le_rfl, by simp⟩
  have e : xRun (x + 1) t = runGo (parse (text (x + 1))) [Cell.tok] 0 0 t := rfl
  rw [e]
  cases hr : runGo (parse (text (x + 1))) [Cell.tok] 0 0 t with
  | none =>
    rw [hr] at r
    obtain ⟨u', q', ok, _, _, _, b, hs, _⟩ := r
    have s0 : sp q' = 0 := by
      have := hs (by simp)
      rcases q' with _ | ⟨(_ | _) | _ | _, q'⟩ <;> first | rfl | simp at this
    refine (a.trans b).trans ((rest ρ t ht _).trans ?_)
    simpa [s0] using toSta (J := J) hk ok.sp ok.s0 12 (.inl rfl)
  | some z =>
    obtain ⟨T, d⟩ := z
    rw [hr] at r
    obtain ⟨_, r2, r3⟩ := r
    have c : Sta ρ n x J t ⟶* Lt 6 (rul ρ T t) (10 :: (List.replicate k 11 ++ ((text (x + 1)).map dg ++ List.replicate (J + d) 6))) := by
      refine a.trans (r3.trans ((iL 13 _ (fa_rep (by decide) k) _ _).trans (one ?_ .refl)))
      simp; rfl
    constructor
    · intro hT
      refine c.trans ((price_ok ρ T t r2 hT hρ _).trans ?_)
      simpa [tl, sp] using toSta (J := J + d) (u := 0) (q := []) hk (by simp) (by simp) 12 (.inl rfl)
    · intro hT
      obtain ⟨e, h1, h2⟩ := price_bad ρ T t hT hρ (List.replicate k 11 ++ ((text (x + 1)).map dg ++ List.replicate (J + d) 6)) 10 (.inr rfl)
      exact ⟨e, c.trans h1, h2⟩

theorem stageX {ρ n t} (ht : t ≤ cap ρ) (hρ : true ∈ ρ) : ∀ (j x J : ℕ), x + j + 1 = 2 ^ n →
    ((∀ y ∈ Reste n x, Bon (ρ.findIdx id) t y) → Sta ρ n x J t ⟶* Ovf ρ n (J + ∑ y ∈ Reste n x, ajout t y) t) ∧
    ((∃ y ∈ Reste n x, ¬ Bon (ρ.findIdx id) t y) → ∃ e, Sta ρ n x J t ⟶* e ∧ Pg e)
  | 0, x, J, h => by
    have e : Reste n x = ∅ := by ext y; simp [Reste]; omega
    rw [e]; exact ⟨fun _ => by simpa using sta_over h, by simp⟩
  | j + 1, x, J, h => by
    have hx : x + 1 < 2 ^ n := by omega
    have r := sta_run (J := J) hx ht hρ
    have nin : x + 1 ∉ Reste n (x + 1) := by simp [Reste]
    rw [reste_succ hx, Finset.sum_insert nin]
    have go : Bon (ρ.findIdx id) t (x + 1) → Sta ρ n x J t ⟶* Sta ρ n (x + 1) (J + ajout t (x + 1)) t := by
      intro hb
      unfold ajout
      cases hr : xRun (x + 1) t with
      | none => rw [hr] at r; simpa using r
      | some z => rw [hr] at r; exact r.1 (hb _ _ hr)
    constructor
    · intro hb
      have h1 := (stageX (n := n) ht hρ j (x + 1) (J + ajout t (x + 1)) (by omega)).1 fun y hy => hb y (by simp [hy])
      rw [← Nat.add_assoc]
      exact (go (hb _ (by simp))).trans h1
    · rintro ⟨y, hy, hb⟩
      by_cases h1 : Bon (ρ.findIdx id) t (x + 1)
      · have : y ≠ x + 1 := by rintro rfl; exact hb h1
        obtain ⟨e, h2, h3⟩ := (stageX (n := n) ht hρ j (x + 1) (J + ajout t (x + 1)) (by omega)).2 ⟨y, by simpa [this] using hy, hb⟩
        exact ⟨e, (go h1).trans h2, h3⟩
      · simp only [Bon, not_forall] at h1
        obtain ⟨T, d, e, h1⟩ := h1
        rw [e] at r
        exact r.2 (by omega)

theorem startRun {ρ n J t} (hn : 1 ≤ n) :
    ∃ k, (pf n n).reverse = List.replicate k 11 ++ (text n).map dg ∧ (∃ b, ds (Ovf ρ n J t) = some b ∧
      b ⟶* between ρ 8 k (text n) 0 t 0 0 (q0 n J)) := by
  obtain ⟨k, hk⟩ := pf_text n n Nat.lt_two_pow_self
  refine ⟨k, hk, ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  refine ⟨Rt 0 (5 :: 8 :: rul ρ 0 t) (List.replicate r 1 ++ List.replicate J 6), rfl, ?_⟩
  have s1 := swR 0 (fun s => if s = 1 then 5 else 9) (List.replicate r 1 ++ List.replicate J 6)
    (fa_app (fa_rep (by decide) _) (fa_rep (by decide) _)) (5 :: 8 :: rul ρ 0 t) []
  have e1 : ((List.replicate r (1 : Fin 12) ++ List.replicate J 6).map fun s => if s = 1 then (5 : Fin 12) else 9).reverse ++ 5 :: 8 :: rul ρ 0 t
      = List.replicate J 9 ++ 5 :: (List.replicate r 5 ++ 8 :: rul ρ 0 t) := by
    simp [rep_snoc]
  rw [List.append_nil, e1] at s1
  refine s1.trans (one (b := Lt 14 (List.replicate J 9 ++ 5 :: (List.replicate r 5 ++ 8 :: rul ρ 0 t)) [9]) rfl ?_)
  have s2 := iL 14 (List.replicate J 9) (fa_rep (by decide) _) (5 :: (List.replicate r 5 ++ 8 :: rul ρ 0 t)) [9]
  rw [List.reverse_replicate, ← List.replicate_succ'] at s2
  refine s2.trans (one (b := Lt 4 (List.replicate r 5 ++ 8 :: rul ρ 0 t) (2 :: List.replicate (J + 1) 9)) rfl ?_)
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
    refine one (b := Rt 15 (11 :: (List.replicate r 5 ++ 8 :: rul ρ 0 t)) (2 :: List.replicate (J + 1) 9)) rfl ?_
    rw [List.replicate_succ]
    refine one rfl (one (b := Lt 14 (pf 2 1 ++ (List.replicate r 5 ++ 8 :: rul ρ 0 t)) (7 :: List.replicate J 9)) rfl ?_)
    refine (conv (rul ρ 0 t) (List.replicate J 9) r 1).trans ?_
    rw [show 1 + r + 1 = r + 1 + 1 by ring, hk]
    refine one rfl ?_
    simp [between, tl, q0, enc]
    exact .refl

theorem fin_fin {ρ n t u} {q : List Cell} {k : ℕ} (ht : t ≤ cap ρ) (hk : (pf n n).reverse = List.replicate k 11 ++ (text n).map dg)
    (h1 : Cell.spec ∉ q.tail) (h2 : ∀ q', q = Cell.spec :: q' → (0 : ℕ) = 0 ∧ u = 0) :
    between ρ 8 k (text n) 0 t t u q ⟶* Sta (suiv ρ t).1 n n (sp q) (suiv ρ t).2 := by
  refine (rest ρ t ht _).trans ?_
  have fin := fun (ρ' : List Bool) (t' : ℕ) => toSta (ρ := ρ') (t := t') (J := 0) hk h1 h2
  simp only [Nat.zero_add] at fin
  refine one (b := Lt 9 (rul ρ 0 t) (10 :: (List.replicate k 11 ++ ((text n).map dg ++ tl 0 u q)))) rfl ?_
  unfold suiv
  split
  · next h => exact (tick ρ t h _).trans (fin _ _ 12 (.inl rfl))
  · next h =>
    obtain rfl : t = cap ρ := by omega
    exact (turn ρ _).trans (fin _ _ 8 (.inr rfl))

theorem q0_tail (n J : ℕ) : Cell.spec ∉ (q0 n J).tail := by
  unfold q0; split
  · intro h; have := List.eq_of_mem_replicate (List.mem_of_mem_tail h); cases this
  · intro h; have := List.eq_of_mem_replicate h; cases this

theorem finalRunStage {ρ n J t} (hn : 1 ≤ n) (ht : t ≤ cap ρ) (hJ : 0 < t → 2 ≤ n → 1 ≤ J) :
    match runGo (parse (text n)) (q0 n J) 0 0 t with
    | some _ => ∃ e, Ovf ρ n J t ⟶* e ∧ ds e = none
    | none => ∃ J', (t = 0 → J' = sp (q0 n J)) ∧ (0 < t → Cmd.del ∈ parse (text n) → J' = 0) ∧
        (2 ≤ n → Cmd.del ∉ parse (text n) → J' = 1) ∧
        ∃ b, ds (Ovf ρ n J t) = some b ∧ b ⟶* Sta (suiv ρ t).1 n n J' (suiv ρ t).2 := by
  obtain ⟨k, hk, b0, hb0, a⟩ := startRun (ρ := ρ) (J := J) (t := t) hn
  have sp0 : 2 ≤ n → sp (q0 n J) = 1 := by
    intro h; unfold q0; rw [if_neg (by omega)]; rfl
  rcases Nat.eq_zero_or_pos t with rfl | htp
  · simp only [runGo]
    refine ⟨sp (q0 n J), fun _ => rfl, fun h => absurd h (lt_irrefl 0), fun h _ => sp0 h, b0, hb0, a.trans ?_⟩
    exact fin_fin ht hk (q0_tail n J) (fun _ _ => ⟨rfl, rfl⟩)
  · have ok : Ok 0 0 (q0 n J) := by
      unfold q0; split
      · exact ⟨false, J + 1, [], by simp [qq], fun _ => by omega, by simp⟩
      · next h1 => exact ⟨true, J, [], by simp [qq], fun _ => hJ htp (by omega), fun _ => ⟨rfl, rfl⟩⟩
    have r := fullRun ρ 8 (.inr rfl) k (text n) 0 t ht t 0 0 (q0 n J) (by omega) ok
    cases hr : runGo (parse (text n)) (q0 n J) 0 0 t with
    | some z =>
      rw [hr] at r
      obtain ⟨T, d⟩ := z
      obtain ⟨_, _, r3⟩ := r
      exact ⟨_, one hb0 (a.trans (r3.trans (iL 13 _ (fa_rep (by decide) k) _ _))), rfl⟩
    | none =>
      rw [hr] at r
      obtain ⟨u', q', ok', _, hd, h0, b, _, hg⟩ := r
      refine ⟨sp q', fun h => by omega, fun h h' => ?_, fun h h' => ?_, b0, hb0, a.trans (b.trans ?_)⟩
      · have := hd h' h
        rcases q' with _ | ⟨(_ | _) | _ | _, q'⟩ <;> first | rfl | (have := (ok'.s0 _ rfl).2; omega)
      · have e : q0 n J = Cell.spec :: List.replicate J Cell.tok := by unfold q0; rw [if_neg (by omega)]
        obtain ⟨q2, rfl⟩ := hg h' _ _ e rfl
        rfl
      · exact fin_fin ht hk ok'.sp ok'.s0
end M16x12Half
