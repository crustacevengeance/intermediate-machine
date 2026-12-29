import IntermediateMachine.M22x18.SetA
import Mathlib.Tactic.Ring
/-! Facts about the queue language. -/
namespace M22x18
theorem haltsBy_eq_runGo (w : List Bool) (q : List Cell) (t : ℕ) : haltsBy w q t = runGo (parse w) q 0 0 t := rfl
@[simp] theorem Cell.one_bit (b : Bool) : (Cell.bit b).one = b := rfl
@[simp] theorem Cell.one_tok : Cell.tok.one = true := rfl
@[simp] theorem Cell.one_spec : Cell.spec.one = true := rfl

/-! ## 1. Unfolding lemmas for `runGo` -/

@[simp] theorem runGo_zero (cs : List Cmd) (q : List Cell) (u T : ℕ) : runGo cs q u T 0 = none := by
  simp [runGo]            -- fallback: `rfl`

theorem runGo_of_round_none {cs : List Cmd} {q : List Cell} {u T fuel : ℕ}
    (h : round cs q u = none) : runGo cs q u T (fuel + 1) = some (T + 1, roundDel cs q u) := by
  simp [runGo, h]         -- fallback: `rw [runGo]; simp [h]`  or  `unfold runGo; simp [h]`

theorem runGo_of_round_some {cs : List Cmd} {q q' : List Cell} {u u' T fuel : ℕ}
    (h : round cs q u = some (q', u')) : runGo cs q u T (fuel + 1) = runGo cs q' u' (T + 1) fuel := by
  simp [runGo, h]

theorem runGo_one_of_round_none {cs : List Cmd} {q : List Cell} {u T : ℕ}
    (h : round cs q u = none) : runGo cs q u T 1 = some (T + 1, roundDel cs q u) :=
  runGo_of_round_none (fuel := 0) h

/-! ## 2. A6: monotonicity of `haltsBy` in the fuel, and `1 ≤ T ≤ t` -/

theorem runGo_succ (cs : List Cmd) : ∀ (t : ℕ) (q : List Cell) (u T : ℕ) (r : ℕ × ℕ),
    runGo cs q u T t = some r → runGo cs q u T (t + 1) = some r := by
  intro t
  induction t with
  | zero => intro q u T r h; simp at h
  | succ t ih =>
    intro q u T r h
    cases hr : round cs q u with
    | none =>
      rw [runGo_of_round_none hr] at h
      rw [runGo_of_round_none hr]
      exact h
    | some p =>
      obtain ⟨q', u'⟩ := p
      rw [runGo_of_round_some hr] at h
      rw [runGo_of_round_some hr]
      exact ih q' u' (T + 1) r h

theorem runGo_add (cs : List Cmd) (d : ℕ) : ∀ (t : ℕ) (q : List Cell) (u T : ℕ) (r : ℕ × ℕ),
    runGo cs q u T t = some r → runGo cs q u T (t + d) = some r := by
  induction d with
  | zero => intro t q u T r h; exact h
  | succ d ih => intro t q u T r h; exact runGo_succ cs (t + d) q u T r (ih t q u T r h)

theorem haltsBy_mono (w : List Bool) (q : List Cell) {t t' : ℕ} (h : t ≤ t') {r : ℕ × ℕ}
    (hr : haltsBy w q t = some r) : haltsBy w q t' = some r := by
  obtain ⟨d, rfl⟩ : ∃ d, t' = t + d := ⟨t' - t, by omega⟩
  exact runGo_add (parse w) d t q 0 0 r hr

theorem runGo_T_le (cs : List Cmd) : ∀ (t : ℕ) (q : List Cell) (u T T' u' : ℕ),
    runGo cs q u T t = some (T', u') → T + 1 ≤ T' ∧ T' ≤ T + t := by
  intro t
  induction t with
  | zero => intro q u T T' u' h; simp at h
  | succ t ih =>
    intro q u T T' u' h
    cases hr : round cs q u with
    | none =>
      rw [runGo_of_round_none hr] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      omega
    | some p =>
      obtain ⟨q', u''⟩ := p
      rw [runGo_of_round_some hr] at h
      have := ih q' u'' (T + 1) T' u' h
      omega

theorem haltsBy_T_le (w : List Bool) (q : List Cell) (t T u : ℕ)
    (h : haltsBy w q t = some (T, u)) : 1 ≤ T ∧ T ≤ t := by
  have := runGo_T_le (parse w) t q 0 0 T u h
  omega

/-- a run that halts in round `T'` is already seen with fuel `T' - T` (converse of `runGo_add`;
used for axiom (W)) -/
theorem runGo_min (cs : List Cmd) : ∀ (t : ℕ) (q : List Cell) (u T T' u' : ℕ),
    runGo cs q u T t = some (T', u') → runGo cs q u T (T' - T) = some (T', u') := by
  intro t
  induction t with
  | zero => intro q u T T' u' h; simp at h
  | succ t ih =>
    intro q u T T' u' h
    cases hr : round cs q u with
    | none =>
      rw [runGo_of_round_none hr] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have e : T + 1 - T = 1 := by omega
      rw [e]
      exact runGo_one_of_round_none hr
    | some p =>
      obtain ⟨q', u''⟩ := p
      rw [runGo_of_round_some hr] at h
      have hb := runGo_T_le cs t q' u'' (T + 1) T' u' h
      have e : T' - T = (T' - (T + 1)) + 1 := by omega
      rw [e, runGo_of_round_some hr]
      exact ih q' u'' (T + 1) T' u' h

theorem haltsBy_min (w : List Bool) (q : List Cell) (t T u : ℕ)
    (h : haltsBy w q t = some (T, u)) : haltsBy w q T = some (T, u) := by
  have := runGo_min (parse w) t q 0 0 T u h
  simpa [haltsBy] using this

/-! ## 3. A5: Lemma 1(c), (d) -/

/-- a round that starts with the token **i** in front never halts -/
theorem round_tok : ∀ (cs : List Cmd) (q : List Cell) (u : ℕ),
    ∃ r, round cs (Cell.tok :: q) u = some r := by
  intro cs
  induction cs with
  | nil => intro q u; exact ⟨(Cell.tok :: q, u), by simp [round]⟩
  | cons c cs ih =>
    intro q u
    cases c with
    | del => exact ⟨(q, u + 1), by simp [round]⟩
    | app x =>
      obtain ⟨r, hr⟩ := ih (q ++ [Cell.bit x]) u
      exact ⟨r, by simp [round, hr]⟩

/-- a round that starts with **g i** in front never halts -/
theorem round_spec_tok : ∀ (cs : List Cmd) (q : List Cell) (u : ℕ),
    ∃ r, round cs (Cell.spec :: Cell.tok :: q) u = some r := by
  intro cs
  induction cs with
  | nil => intro q u; exact ⟨(Cell.spec :: Cell.tok :: q, u), by simp [round]⟩
  | cons c cs ih =>
    intro q u
    cases c with
    | del =>
      obtain ⟨r, hr⟩ := round_tok cs q (u + 1)
      exact ⟨r, by simp [round, hr]⟩
    | app x =>
      obtain ⟨r, hr⟩ := ih (q ++ [Cell.bit x]) u
      exact ⟨r, by simp [round, hr]⟩

/-- Lemma 1(c), X-run: no X-run of any text halts with T = 1 -/
theorem lemma1c_x (w : List Bool) : haltsBy w [Cell.tok] 1 = none := by
  obtain ⟨r, hr⟩ := round_tok (parse w) [] 0
  obtain ⟨q', u'⟩ := r
  exact (runGo_of_round_some (T := 0) (fuel := 0) hr).trans (runGo_zero _ _ _ _)
  -- (`0 + 1` and `1` are identified by `exact`.)  fallback: `simp [haltsBy, runGo, hr]`

/-- Lemma 1(c), final run on an input s ≥ 1 -/
theorem lemma1c_final (w : List Bool) (s : ℕ) (hs : 1 ≤ s) :
    haltsBy w (Cell.spec :: List.replicate s Cell.tok) 1 = none := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  obtain ⟨r, hr⟩ := round_spec_tok (parse w) (List.replicate k Cell.tok) 0
  obtain ⟨q', u'⟩ := r
  exact (runGo_of_round_some (T := 0) (fuel := 0) hr).trans (runGo_zero _ _ _ _)
  -- (`List.replicate (k + 1) Cell.tok` and `Cell.tok :: List.replicate k Cell.tok` are identified
  -- by `exact`.)  fallback: `simp [haltsBy, runGo, List.replicate_succ, hr]`

theorem parse_no_del : ∀ (w : List Bool), false ∉ w → Cmd.del ∉ parse w
  | [], _ => by simp [parse]
  | false :: w, h => by simp at h
  | [true], _ => by simp [parse]
  | true :: x :: w, h => by
      have ih := parse_no_del w
        (fun hmem => h (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)))
      simp [parse, ih]

/-- a round of append commands only keeps a nonempty queue nonempty and deletes nothing -/
theorem round_no_del : ∀ (cs : List Cmd), Cmd.del ∉ cs → ∀ (q : List Cell) (u : ℕ), q ≠ [] →
    ∃ q', q' ≠ [] ∧ round cs q u = some (q', u) := by
  intro cs
  induction cs with
  | nil => intro _ q u hq; exact ⟨q, hq, by simp [round]⟩
  | cons c cs ih =>
    intro h q u hq
    cases q with
    | nil => exact absurd rfl hq
    | cons a q =>
      cases c with
      | del => simp at h
      | app x =>
        have h' : Cmd.del ∉ cs := fun hm => h (List.mem_cons_of_mem _ hm)
        by_cases ha : a.one = true
        · obtain ⟨q', hq', hr⟩ := ih h' (a :: (q ++ [Cell.bit x])) u (by simp)
          exact ⟨q', hq', by simp [round, ha, hr]⟩
        · obtain ⟨q', hq', hr⟩ := ih h' (a :: q) u (by simp)
          exact ⟨q', hq', by simp [round, ha, hr]⟩

theorem runGo_no_del (cs : List Cmd) (hcs : Cmd.del ∉ cs) : ∀ (t : ℕ) (q : List Cell) (u T : ℕ),
    q ≠ [] → runGo cs q u T t = none := by
  intro t
  induction t with
  | zero => intro q u T _; simp
  | succ t ih =>
    intro q u T hq
    obtain ⟨q', hq', hr⟩ := round_no_del cs hcs q u hq
    rw [runGo_of_round_some hr]
    exact ih q' u (T + 1) hq'

/-- Lemma 1(d): a text without a delete command never halts (from a nonempty queue) -/
theorem lemma1d (w : List Bool) (hw : false ∉ w) (q : List Cell) (hq : q ≠ []) (t : ℕ) :
    haltsBy w q t = none :=
  runGo_no_del (parse w) (parse_no_del w hw) t q 0 0 hq

theorem M_mono (n : ℕ) : Monotone fun t => Mprice t n := by
  intro t t' h
  show Mprice t n ≤ Mprice t' n
  unfold Mprice
  apply Finset.sup_mono_fun
  intro x _
  cases hx : xRun x t with
  | none => simp
  | some r =>
    have h2 : xRun x t' = some r := haltsBy_mono (text x) [Cell.tok] h hx
    simp [h2]

/-- the instance of Lemma 2(d) on lists: the X-run of the text `1 0 0 0 0^k` halts with
T = 2, u = 2 -/
theorem parse_replicate_false (k : ℕ) :
    parse (List.replicate k false) = List.replicate k Cmd.del := by
  induction k with
  | zero => simp [parse]
  | succ k ih => simp [List.replicate_succ, parse, ih]

theorem haltsBy_one_zeros (k : ℕ) :
    haltsBy (true :: false :: false :: false :: List.replicate k false) [Cell.tok] 2
      = some (2, 2) := by
  have hp : parse (true :: false :: false :: false :: List.replicate k false)
      = Cmd.app false :: Cmd.del :: Cmd.del :: List.replicate k Cmd.del := by
    simp [parse, parse_replicate_false]
  have h1 : round (Cmd.app false :: Cmd.del :: Cmd.del :: List.replicate k Cmd.del)
      [Cell.tok] 0 = some ([Cell.bit false], 1) := by
    simp [round]
  have h2 : round (Cmd.app false :: Cmd.del :: Cmd.del :: List.replicate k Cmd.del)
      [Cell.bit false] 1 = none := by
    simp [round]
  have h3 : roundDel (Cmd.app false :: Cmd.del :: Cmd.del :: List.replicate k Cmd.del)
      [Cell.bit false] 1 = 2 := by
    simp [roundDel]
  rw [haltsBy_eq_runGo, hp]
  exact (runGo_of_round_some (T := 0) (fuel := 1) h1).trans
    ((runGo_of_round_none (T := 0 + 1) (fuel := 0) h2).trans (by simp [h3]))
  -- fallback for the last line: `simp [runGo, h1, h2, h3]`

theorem text_two_pow (m : ℕ) : text (2 ^ m) = true :: List.replicate m false := by
  induction m with
  | zero => simp [text]
  | succ m ih =>
    have h : text (2 ^ (m + 1)) = text (2 ^ m) ++ [false] := by
      rw [text, Nat.digits_def' (by omega) (by positivity), pow_succ, Nat.mul_mod_left, Nat.mul_div_cancel _ (by omega)]
      simp [text]
    rw [h, ih, List.replicate_succ']; rfl

theorem price_two (n t : ℕ) (hn : 4 ≤ n) (ht : 2 ≤ t) : 0 < Mprice t n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have hk : k < 2 ^ k := Nat.lt_two_pow_self
  have hx : 2 ^ (k + 3) ∈ X (k + 4) := by
    simp only [X, Finset.mem_filter, Finset.mem_range]
    constructor
    · exact Nat.pow_lt_pow_right (by omega) (by omega)
    · rw [pow_add]; omega
  have h2 : xRun (2 ^ (k + 3)) 2 = some (2, 2) := by
    unfold xRun; rw [text_two_pow]; exact haltsBy_one_zeros k
  have h3 : xRun (2 ^ (k + 3)) t = some (2, 2) := haltsBy_mono _ _ ht h2
  have := Finset.le_sup (s := X (k + 4)) (f := fun y => ((xRun y t).map Prod.fst).getD 0) hx
  simp only [h3] at this
  exact lt_of_lt_of_le (by decide) this
end M22x18
