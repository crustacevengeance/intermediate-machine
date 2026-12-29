import IntermediateMachine.M22x18.Run
import IntermediateMachine.M22x18.QueueLanguage
/-! A complete stage of the machine: all X-runs, then the final run, then the clock. -/
namespace M22x18
open D Relation

/-- the field contains `x`, `J` leftover cells, clock `t`, state I at the end -/
def Sta (ρ : List Bool) (n x J t : ℕ) : D := Lt 15 (List.replicate J 12 ++ (pf n x ++ 10 :: rul ρ 0 t)) []
/-- overflow: a canonical start when `t = 0` -/
def Ovf (ρ : List Bool) (n J t : ℕ) : D := Rt 9 (11 :: rul ρ 0 t) (List.replicate n 1 ++ List.replicate J 12)

theorem sta_over {ρ n x J t} (h : x + 1 = 2 ^ n) : Sta ρ n x J t ⟶* Ovf ρ n J t := by
  refine (iL 15 _ (fa_rep (by decide) J) _ _).trans ((over n x _ _ h).trans (one ?_ .refl))
  simp; rfl

/-- back to the text after a run: the edge is in front of the head -/
theorem toSta {ρ n x J u t} {q : List Cell} {k : ℕ} (hk : (pf n x).reverse = List.replicate k 5 ++ (text x).map dg)
    (h1 : Cell.spec ∉ q.tail) (h2 : ∀ q', q = Cell.spec :: q' → J = 0 ∧ u = 0) (s : Fin 22) (hs : s = 9 ∨ s = 21) :
    Rt s (rul ρ 0 t) (10 :: (List.replicate k 5 ++ ((text x).map dg ++ tl J u q))) ⟶* Sta ρ n x (J + sp q) t := by
  refine one (b := Rt 10 (10 :: rul ρ 0 t) (List.replicate k 5 ++ ((text x).map dg ++ tl J u q))) (by rcases hs with rfl | rfl <;> rfl) ?_
  have := eff (List.replicate k 5 ++ (text x).map dg) (fa_app (fa_rep (by decide) _) (fa_dg (by decide) (by decide) _)) J u q h1 h2 10 (rul ρ 0 t)
  rw [← hk, List.reverse_reverse, hk, List.append_assoc] at this
  exact this

/-- the tape is wide to the right of the edge: at least `t` cells, a single edge -/
def Large (e : D) (t : ℕ) : Prop := ∃ q ρ T t' b R, e = Lt q (rul ρ T t') (b :: R) ∧ (∀ s ∈ R, s ≠ 10 ∧ s ≠ 11) ∧ t ≤ R.length

theorem entre_large {ρ e k w J t T u} {c : Cell} {q : List Cell} {n : ℕ} (h : n ≤ q.length) : Large (entre ρ e k w J t T u (c :: q)) n := by
  refine ⟨8, ρ, T, t, e, _, rfl, ?_, by simp [tl]; omega⟩
  refine fa_app (fa_rep (by decide) _) (fa_app (fa_dg (by decide) (by decide) _) (fa_app (fa_rep (by decide) _) (fa_app (fa_rep (by decide) _) ?_)))
  intro s hs; obtain ⟨c, _, rfl⟩ := List.mem_map.1 hs
  rcases c with (_ | _) | _ | _ <;> decide

/-- one X-run -/
theorem sta_run {ρ n x J t} (h : x + 1 < 2 ^ n) (ht : t ≤ cap ρ) (hρ : true ∈ ρ) :
    match xRun (x + 1) t with
    | none => ∃ e, Sta ρ n x J t ⟶* e ∧ e ⟶* Sta ρ n (x + 1) J t ∧ (Cmd.del ∉ parse (text (x + 1)) → parse (text (x + 1)) ≠ [] → Large e t)
    | some (T, d) => (T < ρ.findIdx id → Sta ρ n x J t ⟶* Sta ρ n (x + 1) (J + d) t) ∧
        (ρ.findIdx id ≤ T → ∃ e, Sta ρ n x J t ⟶* e ∧ Pg e) := by
  obtain ⟨k, hk⟩ := pf_text n (x + 1) h
  have a : Sta ρ n x J t ⟶* entre ρ 10 k (text (x + 1)) J t 0 0 [Cell.tok] := by
    refine (iL 15 _ (fa_rep (by decide) J) _ _).trans ((incr n x _ _ h).trans ((lance _ ?_ _).trans ?_))
    · refine fa_app (fun s hs => ?_) ?_
      · rcases pf_mem n _ s (List.mem_reverse.1 hs) with rfl | rfl | rfl <;> simp
      · simp
    · rw [hk]; simp only [entre, tl]; simp [enc]; exact .refl
  have r := course ρ 10 (.inl rfl) k (text (x + 1)) J t ht t 0 0 [Cell.tok] (by omega)
    ⟨by simp, fun _ _ => ⟨_, _, rfl, .inl rfl⟩, fun q' e => by simp at e⟩
  have e : xRun (x + 1) t = runGo (parse (text (x + 1))) [Cell.tok] 0 0 t := rfl
  rw [e]
  cases hr : runGo (parse (text (x + 1))) [Cell.tok] 0 0 t with
  | none =>
    rw [hr] at r
    obtain ⟨u', q', ok, _, _, _, b, hs, hg⟩ := r
    have s0 : sp q' = 0 := by
      have := hs (by simp)
      rcases q' with _ | ⟨(_ | _) | _ | _, q'⟩ <;> first | rfl | simp at this
    refine ⟨_, a.trans b, (rest ρ t ht _).trans ?_, fun hd hne => ?_⟩
    · simpa [s0] using toSta (J := J) hk ok.sp ok.s0 9 (.inl rfl)
    · obtain ⟨q2, rfl, l⟩ := hg hd _ [] rfl rfl
      have := List.length_pos_of_ne_nil hne
      have := Nat.mul_le_mul_left t this
      exact entre_large (by simp at l; omega)
  | some z =>
    obtain ⟨T, d⟩ := z
    rw [hr] at r
    obtain ⟨_, r2, r3⟩ := r
    have c : Sta ρ n x J t ⟶* Lt 14 (rul ρ T t) (10 :: (List.replicate k 5 ++ ((text (x + 1)).map dg ++ List.replicate (J + d) 12))) := by
      refine a.trans (r3.trans ((iL 13 _ (fa_rep (by decide) k) _ _).trans (one ?_ .refl)))
      simp; rfl
    constructor
    · intro hT
      refine c.trans ((price_ok ρ T t r2 hT hρ _).trans ?_)
      simpa [tl, sp] using toSta (J := J + d) (u := 0) (q := []) hk (by simp) (by simp) 9 (.inl rfl)
    · intro hT
      obtain ⟨e, h1, h2⟩ := price_bad ρ T t hT hρ (List.replicate k 5 ++ ((text (x + 1)).map dg ++ List.replicate (J + d) 12)) 10 (.inr rfl)
      exact ⟨e, c.trans h1, h2⟩

/-- cost added by the text `x` -/
def ajout (t x : ℕ) : ℕ := ((xRun x t).map Prod.snd).getD 0
/-- the price test passes for `x` -/
def Bon (m t x : ℕ) : Prop := ∀ T d, xRun x t = some (T, d) → T < m
def Reste (n x : ℕ) : Finset ℕ := (Finset.range (2 ^ n)).filter (x < ·)

theorem reste_succ {n x} (h : x + 1 < 2 ^ n) : Reste n x = insert (x + 1) (Reste n (x + 1)) := by
  ext y; simp only [Reste, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]; omega

theorem text_ones : ∀ n, text (2 ^ n - 1) = List.replicate n true
  | 0 => by simp [text]
  | n + 1 => by
    have hp := Nat.two_pow_pos n
    have h : text (2 ^ (n + 1) - 1) = text (2 ^ n - 1) ++ [true] := by
      rw [text, Nat.digits_def' (by omega) (by rw [pow_succ]; omega), show (2 ^ (n + 1) - 1) % 2 = 1 by rw [pow_succ]; omega,
        show (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 by rw [pow_succ]; omega]
      simp [text]
    rw [h, text_ones n, List.replicate_succ']
theorem ones_no_del (n : ℕ) : Cmd.del ∉ parse (text (2 ^ n - 1)) := by
  rw [text_ones]; exact parse_no_del _ (by simp)
theorem ones_ne {n : ℕ} (h : 1 ≤ n) : parse (text (2 ^ n - 1)) ≠ [] := by
  rw [text_ones]
  rcases n with _ | _ | n
  · omega
  · simp [parse]
  · simp [List.replicate_succ, parse]

theorem etapeX {ρ n t} (ht : t ≤ cap ρ) (hρ : true ∈ ρ) : ∀ (j x J : ℕ), x + j + 1 = 2 ^ n →
    ((∀ y ∈ Reste n x, Bon (ρ.findIdx id) t y) → ∃ e, Sta ρ n x J t ⟶* e ∧ e ⟶* Ovf ρ n (J + ∑ y ∈ Reste n x, ajout t y) t ∧ (x + 1 < 2 ^ n → Large e t)) ∧
    ((∃ y ∈ Reste n x, ¬ Bon (ρ.findIdx id) t y) → ∃ e, Sta ρ n x J t ⟶* e ∧ Pg e)
  | 0, x, J, h => by
    have e : Reste n x = ∅ := by ext y; simp [Reste]; omega
    rw [e]; exact ⟨fun _ => ⟨_, .refl, by simpa using sta_over h, fun h' => by omega⟩, by simp⟩
  | j + 1, x, J, h => by
    have hx : x + 1 < 2 ^ n := by omega
    have r := sta_run (J := J) hx ht hρ
    have nin : x + 1 ∉ Reste n (x + 1) := by simp [Reste]
    rw [reste_succ hx, Finset.sum_insert nin]
    have go : Bon (ρ.findIdx id) t (x + 1) → Sta ρ n x J t ⟶* Sta ρ n (x + 1) (J + ajout t (x + 1)) t := by
      intro hb
      unfold ajout
      cases hr : xRun (x + 1) t with
      | none => rw [hr] at r; obtain ⟨e, h1, h2, _⟩ := r; simpa using h1.trans h2
      | some z => rw [hr] at r; exact r.1 (hb _ _ hr)
    constructor
    · intro hb
      obtain ⟨e, h1, h2, h3⟩ := (etapeX (n := n) ht hρ j (x + 1) (J + ajout t (x + 1)) (by omega)).1 fun y hy => hb y (by simp [hy])
      rw [← Nat.add_assoc]
      by_cases hl : x + 1 + 1 < 2 ^ n
      · exact ⟨e, (go (hb _ (by simp))).trans h1, h2, fun _ => h3 hl⟩
      · -- last run: the text 1...1 deletes nothing
        have e1 : x + 1 = 2 ^ n - 1 := by omega
        have nd : Cmd.del ∉ parse (text (x + 1)) := by rw [e1]; exact ones_no_del n
        have ne : parse (text (x + 1)) ≠ [] := by
          rw [e1]; exact ones_ne (by by_contra h0; obtain rfl : n = 0 := by omega
                                     simp at hx)
        have hr : xRun (x + 1) t = none := runGo_no_del _ nd t _ 0 0 (by simp)
        have g := go (hb _ (by simp))
        rw [hr] at r
        obtain ⟨e', r1, r2, r3⟩ := r
        have a0 : ajout t (x + 1) = 0 := by simp [ajout, hr]
        rw [a0, Nat.add_zero] at h1 h2 ⊢
        exact ⟨e', r1, r2.trans (h1.trans h2), fun _ => r3 nd ne⟩
    · rintro ⟨y, hy, hb⟩
      by_cases h1 : Bon (ρ.findIdx id) t (x + 1)
      · have : y ≠ x + 1 := by rintro rfl; exact hb h1
        obtain ⟨e, h2, h3⟩ := (etapeX (n := n) ht hρ j (x + 1) (J + ajout t (x + 1)) (by omega)).2 ⟨y, by simpa [this] using hy, hb⟩
        exact ⟨e, (go h1).trans h2, h3⟩
      · simp only [Bon, not_forall] at h1
        obtain ⟨T, d, e, h1⟩ := h1
        rw [e] at r
        exact r.2 (by omega)

/-- queue of the final run -/
def q0 (n J : ℕ) : List Cell := if n = 1 then List.replicate (J + 1) .tok else .spec :: List.replicate J .tok

theorem debut {ρ n J t} (hn : 1 ≤ n) :
    ∃ k, (pf n n).reverse = List.replicate k 5 ++ (text n).map dg ∧ (∃ b, dc (Ovf ρ n J t) = some b ∧
      b ⟶* entre ρ 11 k (text n) 0 t 0 0 (q0 n J)) := by
  obtain ⟨k, hk⟩ := pf_text n n Nat.lt_two_pow_self
  refine ⟨k, hk, ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  refine ⟨Rt 9 (3 :: 11 :: rul ρ 0 t) (List.replicate r 1 ++ List.replicate J 12), rfl, ?_⟩
  -- O marks the cells and changes h into j
  have s1 := swR 9 (fun s => if s = 1 then 3 else 16) (List.replicate r 1 ++ List.replicate J 12)
    (fa_app (fa_rep (by decide) _) (fa_rep (by decide) _)) (3 :: 11 :: rul ρ 0 t) []
  have e1 : ((List.replicate r (1 : Fin 18) ++ List.replicate J 12).map fun s => if s = 1 then (3 : Fin 18) else 16).reverse ++ 3 :: 11 :: rul ρ 0 t
      = List.replicate J 16 ++ 3 :: (List.replicate r 3 ++ 11 :: rul ρ 0 t) := by
    simp [rep_snoc]
  rw [List.append_nil, e1] at s1
  refine s1.trans (one rfl (one (b := Lt 15 (16 :: (List.replicate J 16 ++ 3 :: (List.replicate r 3 ++ 11 :: rul ρ 0 t))) []) rfl ?_))
  have s2 := iL 15 (List.replicate (J + 1) 16) (fa_rep (by decide) _) (3 :: (List.replicate r 3 ++ 11 :: rul ρ 0 t)) []
  rw [List.append_nil, List.reverse_replicate, List.replicate_succ, List.cons_append] at s2
  refine s2.trans (one (b := Lt 4 (List.replicate r 3 ++ 11 :: rul ρ 0 t) (2 :: 16 :: List.replicate J 16)) rfl ?_)
  cases r with
  | zero =>
    have hk' : k = 0 := by
      have := congrArg List.length hk
      simp [pf, text] at this; omega
    subst hk'
    refine one rfl ?_
    simp [entre, tl, q0, text, enc, List.replicate_succ, dg, push]
    exact .refl
  | succ r =>
    refine one (b := Rt 17 (5 :: (List.replicate r 3 ++ 11 :: rul ρ 0 t)) (2 :: 16 :: List.replicate J 16)) rfl ?_
    refine one rfl (one (b := Lt 15 (pf 2 1 ++ (List.replicate r 3 ++ 11 :: rul ρ 0 t)) (17 :: List.replicate J 16)) rfl ?_)
    refine (conv (rul ρ 0 t) (List.replicate J 16) r 1).trans ?_
    rw [show 1 + r + 1 = r + 1 + 1 by ring, hk]
    refine one rfl ?_
    simp [entre, tl, q0, enc]
    exact .refl

/-- the next clock -/
def suiv (ρ : List Bool) (t : ℕ) : List Bool × ℕ := if t < cap ρ then (ρ, t + 1) else (ρ ++ [true, false], 0)

theorem finale {ρ n J t} (hn : 1 ≤ n) (ht : t ≤ cap ρ) :
    match runGo (parse (text n)) (q0 n J) 0 0 t with
    | some _ => ∃ e, Ovf ρ n J t ⟶* e ∧ okd e = true ∧ ds e = none
    | none => ∃ J', (t = 0 → J' = sp (q0 n J)) ∧ (0 < t → Cmd.del ∈ parse (text n) → J' = 0) ∧
        ∃ b e, dc (Ovf ρ n J t) = some b ∧ b ⟶* e ∧ e ⟶* Sta (suiv ρ t).1 n n J' (suiv ρ t).2 ∧ (n = 1 → Large e t) := by
  obtain ⟨k, hk, b0, hb0, a⟩ := debut (ρ := ρ) (J := J) (t := t) hn
  have ok : Ok 0 0 (q0 n J) := by
    unfold q0; split
    · refine ⟨fun h => ?_, fun _ _ => ⟨_, _, List.replicate_succ, .inl rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
      have := List.eq_of_mem_replicate (List.mem_of_mem_tail h); cases this
    · refine ⟨fun h => ?_, fun _ _ => ⟨_, _, rfl, .inr rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
      have := List.eq_of_mem_replicate h; cases this
  have r := course ρ 11 (.inr rfl) k (text n) 0 t ht t 0 0 (q0 n J) (by omega) ok
  cases hr : runGo (parse (text n)) (q0 n J) 0 0 t with
  | some z =>
    rw [hr] at r
    obtain ⟨T, d⟩ := z
    obtain ⟨_, _, r3⟩ := r
    exact ⟨_, one hb0 (a.trans (r3.trans (iL 13 _ (fa_rep (by decide) k) _ _))), rfl, rfl⟩
  | none =>
    rw [hr] at r
    obtain ⟨u', q', ok', _, hd, h0, b, _, hg⟩ := r
    refine ⟨sp q', fun h => by rw [h0 h], fun h h' => ?_, b0, _, hb0, a.trans b, (rest ρ t ht _).trans ?_, fun h1 => ?_⟩
    · have := hd h' h
      rcases q' with _ | ⟨(_ | _) | _ | _, q'⟩ <;> first | rfl | (have := (ok'.s0 _ rfl).2; omega)
    · have fin := fun (ρ' : List Bool) (t' : ℕ) => toSta (ρ := ρ') (t := t') (J := 0) hk ok'.sp ok'.s0
      simp only [Nat.zero_add] at fin
      refine one (b := Lt 18 (rul ρ 0 t) (10 :: (List.replicate k 5 ++ ((text n).map dg ++ tl 0 u' q')))) rfl ?_
      unfold suiv
      split
      · next h => exact (tick ρ t h _).trans (fin _ _ 9 (.inl rfl))
      · next h =>
        obtain rfl : t = cap ρ := by omega
        exact (turn ρ _).trans (fin _ _ 21 (.inr rfl))
    · subst h1
      have nd : Cmd.del ∉ parse (text 1) := by simp [text, parse]
      have np : (parse (text 1)).length = 1 := by simp [text, parse]
      obtain ⟨q2, rfl, l⟩ := hg nd .tok (List.replicate J .tok) rfl rfl
      rw [np] at l
      exact entre_large (by omega)
end M22x18
