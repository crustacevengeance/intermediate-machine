import IntermediateMachine.M22x18.PhaseSystem
import IntermediateMachine.M22x18.QueueLanguage
/-! Part A, generic piece: blocks, rounds, cyclic tag system. -/
namespace M22x18

def blk (A : List Bool) : List Cmd := A.map Cmd.app ++ [Cmd.del]

theorem parse_blk (A : List Bool) (w : List Bool) :
    parse ((A.flatMap fun x => [true, x]) ++ false :: w) = A.map Cmd.app ++ Cmd.del :: parse w := by
  induction A with
  | nil => simp [parse]
  | cons x A ih => simp [parse, ih]

theorem parse_bloc (As : List (List Bool)) : parse (bloc As) = As.flatMap blk := by
  induction As with
  | nil => simp [bloc, parse]
  | cons A As ih =>
    have e : bloc (A :: As) = (A.flatMap fun x => [true, x]) ++ false :: bloc As := by simp [bloc]
    rw [e, parse_blk, ih]; simp [blk]

theorem round_app (A : List Bool) (cs : List Cmd) (c : Cell) : ∀ (q : List Cell) (u : ℕ),
    round (A.map Cmd.app ++ cs) (c :: q) u
      = round cs (c :: (q ++ if c.one then A.map Cell.bit else [])) u := by
  induction A with
  | nil => intro q u; simp
  | cons x A ih =>
    intro q u
    by_cases hc : c.one = true
    · simp [round, hc, ih]
    · simp [round, hc, ih]

theorem round_blk_tok (A : List Bool) (cs : List Cmd) (q : List Cell) (u : ℕ) :
    round (blk A ++ cs) (Cell.tok :: q) u = some (q ++ A.map Cell.bit, u + 1) := by
  rw [blk, List.append_assoc, round_app]; simp [round]

theorem round_blk_spec (A : List Bool) (cs : List Cmd) (q : List Cell) (u : ℕ) :
    round (blk A ++ cs) (Cell.spec :: q) u = round cs (q ++ A.map Cell.bit) (u + 1) := by
  rw [blk, List.append_assoc, round_app]; simp [round]

theorem round_blk_bit (A : List Bool) (cs : List Cmd) (c : Bool) (q : List Cell) (u : ℕ) :
    round (blk A ++ cs) (Cell.bit c :: q) u
      = round cs (q ++ if c then A.map Cell.bit else []) (u + 1) := by
  rw [blk, List.append_assoc, round_app]; cases c <;> simp [round]

theorem round_blk_nil (A : List Bool) (cs : List Cmd) (u : ℕ) :
    round (blk A ++ cs) [] u = none := by
  cases A <;> simp [blk, round]

/-- `n` blocks starting at slot `p` -/
def tr (f : ℕ → List Bool) : ℕ → ℕ → List Bool → Option (List Bool)
  | 0, _, q => some q
  | _ + 1, _, [] => none
  | n + 1, p, c :: q => tr f n (p + 1) (q ++ if c then f p else [])

theorem round_tr (f : ℕ → List Bool) : ∀ (n p : ℕ) (q : List Bool) (u : ℕ),
    round (((List.range' p n).map f).flatMap blk) (q.map Cell.bit) u
      = (tr f n p q).map (fun q' => (q'.map Cell.bit, u + n)) := by
  intro n
  induction n with
  | zero => intro p q u; simp [round, tr]
  | succ n ih =>
    intro p q u
    cases q with
    | nil =>
      rw [List.range'_succ, List.map_cons, List.flatMap_cons]
      simp [round_blk_nil, tr]
    | cons c q =>
      rw [List.range'_succ, List.map_cons, List.flatMap_cons, List.map_cons, round_blk_bit]
      have e : q.map Cell.bit ++ (if c then (f p).map Cell.bit else [])
          = (q ++ if c then f p else []).map Cell.bit := by cases c <;> simp
      rw [e, ih]
      simp only [tr]
      have e2 : u + 1 + n = u + (n + 1) := by omega
      rw [e2]

/-- cyclic tag system, unbounded slot counter -/
def ct (f : ℕ → List Bool) : List Bool × ℕ → List Bool × ℕ
  | ([], p) => ([], p)
  | (c :: q, p) => (q ++ (if c then f p else []), p + 1)

def CH (f : ℕ → List Bool) (q : List Bool) (p : ℕ) : Prop := ∃ n, ((ct f)^[n] (q, p)).1 = []

theorem ct_nil (f : ℕ → List Bool) (p : ℕ) : ∀ n, (ct f)^[n] ([], p) = ([], p) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

theorem ct_stay (f : ℕ → List Bool) (x : List Bool × ℕ) (i d : ℕ) (h : ((ct f)^[i] x).1 = []) :
    ((ct f)^[d + i] x).1 = [] := by
  rw [Function.iterate_add_apply]
  rcases hx : (ct f)^[i] x with ⟨a, b⟩
  rw [hx] at h
  simp only at h
  subst h
  rw [ct_nil]

theorem tr_none (f : ℕ → List Bool) : ∀ (n p : ℕ) (q : List Bool), tr f n p q = none →
    ∃ i, i < n ∧ ((ct f)^[i] (q, p)).1 = [] := by
  intro n
  induction n with
  | zero => intro p q h; simp [tr] at h
  | succ n ih =>
    intro p q h
    cases q with
    | nil => exact ⟨0, by omega, rfl⟩
    | cons c q =>
      simp only [tr] at h
      obtain ⟨i, hi, he⟩ := ih _ _ h
      exact ⟨i + 1, by omega, by rw [Function.iterate_succ_apply]; exact he⟩

theorem tr_some (f : ℕ → List Bool) : ∀ (n p : ℕ) (q q' : List Bool), tr f n p q = some q' →
    (ct f)^[n] (q, p) = (q', p + n) ∧ ∀ i, i < n → ((ct f)^[i] (q, p)).1 ≠ [] := by
  intro n
  induction n with
  | zero => intro p q q' h; simp [tr] at h; subst h; exact ⟨rfl, fun i hi => by omega⟩
  | succ n ih =>
    intro p q q' h
    cases q with
    | nil => simp [tr] at h
    | cons c q =>
      simp only [tr] at h
      obtain ⟨h1, h2⟩ := ih _ _ _ h
      refine ⟨?_, ?_⟩
      · rw [Function.iterate_succ_apply]
        show (ct f)^[n] (q ++ (if c then f p else []), p + 1) = _
        rw [h1]
        have e : p + 1 + n = p + (n + 1) := by omega
        rw [e]
      · intro i hi
        cases i with
        | zero => simp
        | succ i =>
          rw [Function.iterate_succ_apply]
          exact h2 i (by omega)

theorem ct_shift (f : ℕ → List Bool) (K : ℕ) (hf : ∀ p, f (p + K) = f p) : ∀ (n : ℕ) (q : List Bool) (p : ℕ),
    (ct f)^[n] (q, p + K) = (((ct f)^[n] (q, p)).1, ((ct f)^[n] (q, p)).2 + K) := by
  intro n
  induction n with
  | zero => intro q p; rfl
  | succ n ih =>
    intro q p
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    cases q with
    | nil => exact ih [] p
    | cons c q =>
      show (ct f)^[n] (q ++ (if c then f (p + K) else []), p + K + 1) = _
      have e : p + K + 1 = p + 1 + K := by omega
      rw [hf, e]
      exact ih _ _

theorem CH_shift (f : ℕ → List Bool) (K : ℕ) (hf : ∀ p, f (p + K) = f p) (q : List Bool) (p : ℕ) :
    CH f q (p + K) ↔ CH f q p := by
  unfold CH
  constructor
  · rintro ⟨n, hn⟩; rw [ct_shift f K hf] at hn; exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩; exact ⟨n, by rw [ct_shift f K hf]; exact hn⟩

def RH (cs : List Cmd) (q : List Cell) (u T : ℕ) : Prop := ∃ t, (runGo cs q u T t).isSome

theorem RH_of_round_some {cs : List Cmd} {q q' : List Cell} {u u' : ℕ} (T : ℕ)
    (h : round cs q u = some (q', u')) : RH cs q u T ↔ RH cs q' u' (T + 1) := by
  constructor
  · rintro ⟨t, ht⟩
    cases t with
    | zero => simp at ht
    | succ t => rw [runGo_of_round_some h] at ht; exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t + 1, by rw [runGo_of_round_some h]; exact ht⟩

theorem RH_to_CH (f : ℕ → List Bool) (K : ℕ) (hf : ∀ p, f (p + K) = f p) :
    ∀ (t : ℕ) (q : List Bool) (u T : ℕ),
    (runGo (((List.range' 0 K).map f).flatMap blk) (q.map Cell.bit) u T t).isSome → CH f q 0 := by
  intro t
  induction t with
  | zero => intro q u T h; simp at h
  | succ t ih =>
    intro q u T h
    cases htr : tr f K 0 q with
    | none =>
      obtain ⟨i, _, hi⟩ := tr_none f K 0 q htr
      exact ⟨i, hi⟩
    | some q' =>
      have hr : round (((List.range' 0 K).map f).flatMap blk) (q.map Cell.bit) u
          = some (q'.map Cell.bit, u + K) := by rw [round_tr, htr]; rfl
      rw [runGo_of_round_some hr] at h
      have h1 := ih q' (u + K) (T + 1) h
      rw [← CH_shift f K hf] at h1
      obtain ⟨n, hn⟩ := h1
      obtain ⟨h2, _⟩ := tr_some f K 0 q q' htr
      exact ⟨n + K, by rw [Function.iterate_add_apply, h2]; exact hn⟩

theorem CH_to_RH (f : ℕ → List Bool) (K : ℕ) (hK : 0 < K) (hf : ∀ p, f (p + K) = f p) :
    ∀ (n : ℕ) (q : List Bool) (u T : ℕ), ((ct f)^[n] (q, 0)).1 = [] →
    RH (((List.range' 0 K).map f).flatMap blk) (q.map Cell.bit) u T := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q u T h
    cases htr : tr f K 0 q with
    | none =>
      have hr : round (((List.range' 0 K).map f).flatMap blk) (q.map Cell.bit) u = none := by
        rw [round_tr, htr]; rfl
      exact ⟨1, by rw [runGo_one_of_round_none hr]; rfl⟩
    | some q' =>
      have hr : round (((List.range' 0 K).map f).flatMap blk) (q.map Cell.bit) u
          = some (q'.map Cell.bit, u + K) := by rw [round_tr, htr]; rfl
      obtain ⟨h2, h3⟩ := tr_some f K 0 q q' htr
      have hn : K ≤ n := by
        by_contra hlt
        exact h3 n (by omega) h
      have e : n = (n - K) + K := by omega
      rw [e, Function.iterate_add_apply, h2, ct_shift f K hf] at h
      exact (RH_of_round_some T hr).2 (ih (n - K) (by omega) q' (u + K) (T + 1) h)

theorem RH_iff_CH (f : ℕ → List Bool) (K : ℕ) (hK : 0 < K) (hf : ∀ p, f (p + K) = f p)
    (q : List Bool) (u T : ℕ) :
    RH (((List.range' 0 K).map f).flatMap blk) (q.map Cell.bit) u T ↔ CH f q 0 :=
  ⟨fun ⟨t, ht⟩ => RH_to_CH f K hf t q u T ht, fun ⟨n, hn⟩ => CH_to_RH f K hK hf n q u T hn⟩

end M22x18
