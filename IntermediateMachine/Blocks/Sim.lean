import IntermediateMachine.Blocks.Local
/-! The finite checks and what they give: simulation of `M` by `N` block by block, and settling of every
configuration of `N`. -/
namespace IntermediateMachine.Blocks
open Function

variable {a b n k : ℕ}

/-- all words of length `m` -/
def words (k : ℕ) : ℕ → List (List (Fin (k + 1)))
  | 0 => [[]]
  | m + 1 => (words k m).flatMap fun w => (List.finRange (k + 1)).map fun x => x :: w

theorem mem_words : ∀ (m : ℕ) (w : List (Fin (k + 1))), w.length = m → w ∈ words k m
  | 0, w, h => by simp [List.length_eq_zero_iff.1 h, words]
  | m + 1, x :: w, h => by
    simp only [words, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    exact ⟨w, mem_words m w (by simpa using h), x, rfl⟩

section code
variable (M : TM a b) (N : TM n k) (B F : ℕ) (dec : List (Fin (k + 1)) → Fin (b + 1))
  (ent : Fin a → Bool → Option (Fin n))


/-- Check 1 for one case: the run of `N` in the block simulates the step of `M` -/
def ok1 (q : Fin a) (w : List (Fin (k + 1))) (r : LR (Fin (k + 1)) (Fin n)) : Bool :=
  match M q (dec w), r with
  | none, .halt => true
  | some (y, d, q'), .exit d' w' z' => d' == d && dec w' == y && ent q' (!d) == some z'
  | _, _ => false

/-- Check 1 (finite): every entry of every block simulates one step of `M` -/
def check1 : Bool :=
  (List.finRange a).all fun q => [false, true].all fun side =>
    match ent q side with
    | none => true
    | some z => (words k B).all fun w => ok1 M dec ent q w (lrun N B F z w (posN B side))

/-- `N` in configuration `y` represents `M` in configuration `x` -/
def Rel (x : FC (Fin a) (Fin (b + 1))) (y : FC (Fin n) (Fin (k + 1))) : Prop :=
  ∃ o : ℤ, ∃ side : Bool, ent x.q side = some y.q ∧ y.p = o + B * x.p + (posN B side : ℕ) ∧
    ∀ j : ℤ, dec (blk B y.T (o + B * j)) = x.T j

variable {M N B F dec ent}

theorem check1_spec (h : check1 M N B F dec ent = true) {q : Fin a} {side : Bool} {z : Fin n}
    (he : ent q side = some z) (w : List (Fin (k + 1))) (hw : w.length = B) :
    ok1 M dec ent q w (lrun N B F z w (posN B side)) = true := by
  unfold check1 at h
  rw [List.all_eq_true] at h
  have h1 := h q (List.mem_finRange q)
  rw [List.all_eq_true] at h1
  have h2 := h1 side (by cases side <;> simp)
  rw [he] at h2
  simp only at h2
  rw [List.all_eq_true] at h2
  exact h2 w (mem_words B w hw)

theorem sim (hB : 0 < B) (h1 : check1 M N B F dec ent = true) {x y} (r : Rel B dec ent x y) :
    (fstep M x = none → Hal (fstep N) y) ∧
    (∀ x', fstep M x = some x' → ∃ t y', 1 ≤ t ∧ Reach (fstep N) t y y' ∧ Rel B dec ent x' y') := by
  obtain ⟨o, side, he, hp, hd⟩ := r
  obtain ⟨yq, yp, yT⟩ := y
  obtain ⟨xq, xp, xT⟩ := x
  simp only at he hp hd
  subst hp
  have hpos : posN B side < B := by unfold posN; split <;> omega
  have hsp := lrun_spec N B F yq (posN B side) (o + B * xp) yT hpos
  have hok := check1_spec h1 he (blk B yT (o + B * xp)) (blk_length _ _ _)
  have hdw : dec (blk B yT (o + B * xp)) = xT xp := hd xp
  unfold ok1 at hok
  rw [hdw] at hok
  generalize lrun N B F yq (blk B yT (o + B * xp)) (posN B side) = r at hsp hok
  cases hM : M xq (xT xp) with
  | none =>
    rw [hM] at hok
    cases r with
    | halt =>
      obtain ⟨t, y', _, hr, hs⟩ := hsp
      refine ⟨fun _ => ⟨t + 0, hr.halts (.stop hs)⟩, fun x' hx => ?_⟩
      simp [fstep, hM] at hx
    | exit => simp at hok
    | stuck => simp at hok
  | some v =>
    obtain ⟨yy, d, q'⟩ := v
    rw [hM] at hok
    cases r with
    | halt => simp at hok
    | stuck => simp at hok
    | exit d' w' z' =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨rfl, hw'⟩, hz'⟩ := hok
      obtain ⟨t, T', ht1, _, hr, hb, hout⟩ := hsp
      refine ⟨fun hx => by simp [fstep, hM] at hx, fun x' hx => ?_⟩
      simp only [fstep, hM, Option.map_some, Option.some.injEq] at hx
      subst hx
      refine ⟨t, _, ht1, hr, o, !d', hz', ?_, fun j => ?_⟩
      · cases d' <;> simp [posN, Int.mul_add, Int.mul_sub] <;> omega
      · simp only
        by_cases hj : j = xp
        · subst hj; rw [update_self, hb, hw']
        · rw [update_of_ne hj, ← hd j]
          congr 1
          refine blk_congr fun i h1 h2 => hout i ?_
          rcases lt_or_gt_of_ne hj with h | h
          · left
            have : (B : ℤ) * (j + 1) ≤ B * xp := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
            rw [Int.mul_add, Int.mul_one] at this
            omega
          · right
            have : (B : ℤ) * (xp + 1) ≤ B * j := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
            rw [Int.mul_add, Int.mul_one] at this
            omega

theorem rel_hal (hB : 0 < B) (h1 : check1 M N B F dec ent = true) {x y} (r : Rel B dec ent x y) :
    Hal (fstep M) x ↔ Hal (fstep N) y := by
  constructor
  · rintro ⟨m, h⟩
    induction m generalizing x y with
    | zero => cases h with | stop h => exact (sim hB h1 r).1 h
    | succ m ih =>
      cases h with
      | next s h =>
        obtain ⟨t, y', _, hr, r'⟩ := (sim hB h1 r).2 _ s
        exact hr.hal_iff.2 (ih r' h)
  · rintro ⟨m, h⟩
    induction m using Nat.strong_induction_on generalizing x y with
    | _ m ih =>
      cases hx : fstep M x with
      | none => exact ⟨0, .stop hx⟩
      | some x' =>
        obtain ⟨t, y', ht, hr, r'⟩ := (sim hB h1 r).2 _ hx
        obtain ⟨m', e, h'⟩ := hr.of_halts h
        obtain ⟨m'', h''⟩ := ih m' (by omega) r' h'
        exact ⟨m'' + 1, .next hx h''⟩

/-! ### Check 2: every configuration of `N` halts or reaches an entry state. -/
variable (N B F) in
/-- one case of check 2 -/
def ok2 (back : Fin n → Option (Fin a × Bool)) (cert : Fin n → ℕ × ℕ) (z : Fin n) (r : LR (Fin (k + 1)) (Fin n)) : Bool :=
  match r with
  | .halt => true
  | .exit _ _ z' => (back z').isSome || decide ((cert z').1 < (cert z).1)
  | .stuck => false

variable (N B F) in
/-- Check 2 (finite): every state is an entry state, or from a fixed cell of a block every block content
leads to a halt, an entry state or a state of lower rank -/
def check2 (back : Fin n → Option (Fin a × Bool)) (cert : Fin n → ℕ × ℕ) : Bool :=
  (List.finRange n).all fun z => (back z).isSome ||
    (decide ((cert z).2 < B) && (words k B).all fun w => ok2 back cert z (lrun N B F z w (cert z).2))

theorem settle {back : Fin n → Option (Fin a × Bool)} {cert : Fin n → ℕ × ℕ}
    (h2 : check2 N B F back cert = true) : ∀ r (y : FC (Fin n) (Fin (k + 1))), (cert y.q).1 = r →
    ∃ t y', t ≤ (r + 1) * F ∧ Reach (fstep N) t y y' ∧ (fstep N y' = none ∨ (back y'.q).isSome) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro y hr
    unfold check2 at h2
    rw [List.all_eq_true] at h2
    have hz := h2 y.q (List.mem_finRange _)
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hz
    rcases hz with hz | ⟨hp, hw⟩
    · exact ⟨0, y, by omega, .zero, .inr hz⟩
    · obtain ⟨yq, yp, yT⟩ := y
      simp only at hp hw hr ⊢
      set p := (cert yq).2
      have hsp := lrun_spec N B F yq p (yp - p) yT hp
      have hok := hw _ (mem_words B _ (blk_length B yT (yp - p)))
      have e : yp - (p : ℤ) + p = yp := by omega
      generalize lrun N B F yq (blk B yT (yp - p)) p = res at hsp hok
      cases res with
      | halt =>
        obtain ⟨t, y', ht, hr', hs⟩ := hsp
        rw [e] at hr'
        exact ⟨t, y', by rw [Nat.succ_mul]; omega, hr', .inl hs⟩
      | stuck => simp [ok2] at hok
      | exit d w' z' =>
        obtain ⟨t, T', _, ht, hr', _, _⟩ := hsp
        rw [e] at hr'
        simp only [ok2, Bool.or_eq_true, decide_eq_true_eq] at hok
        rcases hok with hok | hok
        · exact ⟨t, _, by rw [Nat.succ_mul]; omega, hr', .inr hok⟩
        · obtain ⟨t', y'', ht', hr'', hf⟩ := ih _ (hr ▸ hok) (FC.mk z' _ T') rfl
          refine ⟨t + t', y'', ?_, hr'.trans hr'', hf⟩
          have h3 : ((cert z').1 + 1) * F ≤ r * F := Nat.mul_le_mul_right _ (by omega)
          dsimp only at ht'; rw [Nat.succ_mul]; omega
end code

end IntermediateMachine.Blocks
