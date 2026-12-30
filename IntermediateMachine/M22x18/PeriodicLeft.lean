import IntermediateMachine.M22x18.Lemma2
import IntermediateMachine.M22x18.Degree
import IntermediateMachine.M22x18.Universality
import IntermediateMachine.M20x18.Table
import IntermediateMachine.M20x18.Reductions
import IntermediateMachine.Degree.ManyOne
/-! PERIODIC ON THE LEFT: the 22 x 18 machine on the tapes `...iiii # 0^n`. There is no mark `*`, so every price is small enough:
the machine reaches all the stages, and it halts iff program `n` acts at some stage. This set of numbers `n` has degree `0'`. -/
namespace M22x18
open IntermediateMachine

/-- state N, tape `...iiii # 0^n`, head on the `i` next to `#` (symbols: i = 6, # = 10, 0 = 1; state N = 21).
The word `[6]` is repeated on the left (see `stepP` in `M20x18/Table.lean`), blanks on the right. -/
def startLeft (n : ℕ) : Cfg 22 17 := (21, [], 6, 10 :: List.replicate n 1)
/-- the numbers `n` such that the machine halts from `...iiii # 0^n` -/
def HaltLeft : Set ℕ := {n | HaltsP [6] [] M (startLeft n)}

/-- `HaltLeft` is c.e. and Turing equivalent to the halting problem `K`: its degree is `0'`.
Proved as `IntermediateMachine.machine22x18_periodic_left`. -/
def StatementPeriodicLeft : Prop := REPred (· ∈ HaltLeft) ∧ TuringReducible (chi HaltLeft) (chi K) ∧
  TuringReducible (chi K) (chi HaltLeft)

namespace Pl
open D Relation

/-! ### tapes as functions; the clean runs on finite tapes that never create a mark are runs on the periodic tape -/
def lf (L : List (Fin 18)) (i : ℕ) : Fin 18 := L.getD i 6
def rf (R : List (Fin 18)) (i : ℕ) : Fin 18 := R.getD i 0
def cns (y : Fin 18) (f : ℕ → Fin 18) : ℕ → Fin 18 | 0 => y | i + 1 => f i
abbrev Str := Fin 22 × (ℕ → Fin 18) × Fin 18 × (ℕ → Fin 18)
def sst (c : Str) : Option Str := match M c.1 c.2.2.1 with
  | none => none
  | some (y, true, q) => some (q, cns y c.2.1, c.2.2.2 0, fun i => c.2.2.2 (i + 1))
  | some (y, false, q) => some (q, fun i => c.2.1 (i + 1), c.2.1 0, cns y c.2.2.2)
def vP (c : Cfg 22 17) : Str := (c.1, lf c.2.1, c.2.2.1, rf c.2.2.2)
def vD : D → Str
  | Rt q L R => (q, lf L, rf R 0, fun i => rf R (i + 1))
  | Lt q L R => (q, fun i => lf L (i + 1), lf L 0, rf R)

theorem lf_cons (y L) : lf (y :: L) = cns y (lf L) := by funext i; cases i <;> rfl
theorem rf_cons (y R) : rf (y :: R) = cns y (rf R) := by funext i; cases i <;> rfl
theorem rf_push (y R) : rf (push y R) = cns y (rf R) := by
  unfold push; split
  · funext i; cases i <;> rfl
  · exact rf_cons _ _
theorem lf_push {y L} (h : y ≠ 0 ∨ L ≠ []) : lf (push y L) = cns y (lf L) := by
  unfold push; split
  · simp at h
  · exact lf_cons _ _
theorem rf_tail (R) : rf R.tail = fun i => rf R (i + 1) := by funext i; cases R <;> rfl
theorem lf_tail (L) : lf L.tail = fun i => lf L (i + 1) := by funext i; cases L <;> rfl
theorem rf_hd (R) : rf R 0 = hd R := by cases R <;> rfl

theorem vP_step (c : Cfg 22 17) : (stepP [6] [] M c).map vP = sst (vP c) := by
  obtain ⟨q, L, s, R⟩ := c
  simp only [stepP, sst, vP]
  rcases M q s with _ | ⟨y, _ | _, q'⟩
  · rfl
  · have e := rf_cons y R
    cases L <;> exact congrArg (fun z => some (q', _, _, z)) e
  · have e := lf_cons y L
    cases R <;> exact congrArg (fun z => some (q', z, _, _)) e

def nine : D → Prop
  | Rt _ L R => 9 ∈ L ∨ 9 ∈ R
  | Lt _ L R => 9 ∈ L ∨ 9 ∈ R
def Inv : D → Prop
  | Rt q L _ => (q ≠ 8 ∧ q ≠ 18 ∧ q ≠ 19 ∧ q ≠ 20) ∧ ((q = 10 ∨ q = 11 ∨ q = 12) → L ≠ []) ∧ L.getLast? ≠ some 0
  | Lt q L _ => (q ≠ 10 ∧ q ≠ 11 ∧ q ≠ 12 ∧ q ≠ 19 ∧ q ≠ 20) ∧ L.getLast? ≠ some 0

theorem mem_push {a y : Fin 18} {L} (ha : a ≠ 0) : a ∈ push y L ↔ a = y ∨ a ∈ L := by
  unfold push; split
  · simp [ha]
  · simp
theorem tab9 : ∀ q : Fin 22, ∀ z ∈ M q 9, z.1 = 9 := by decide +kernel
theorem mem_split {a : Fin 18} {L : List (Fin 18)} (_ha : a ≠ 0) (h : a ∈ L) : hd L = a ∨ a ∈ L.tail := by
  cases L with
  | nil => simp at h
  | cons s L => rcases List.mem_cons.1 h with rfl | h
                · exact .inl rfl
                · exact .inr h
/-- a mark is never erased -/
theorem nine_step {d d' : D} (h : ds d = some d') (h9 : nine d) : nine d' := by
  have n9 : (9 : Fin 18) ≠ 0 := by decide
  cases d with
  | Rt q L R =>
    simp only [ds] at h
    have t := tab9 q
    rcases e : M q (hd R) with _ | ⟨y, _ | _, q'⟩ <;> rw [e] at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    all_goals
      subst h
      simp only [nine, mem_push n9] at h9 ⊢
      rcases h9 with h9 | h9
      · simp [h9]
      · rcases mem_split n9 h9 with h | h
        · rw [h] at e; have := t _ e; simp only at this; simp [this]
        · simp [h]
  | Lt q L R =>
    simp only [ds] at h
    have t := tab9 q
    rcases e : M q (hd L) with _ | ⟨y, _ | _, q'⟩ <;> rw [e] at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    all_goals
      subst h
      simp only [nine, mem_push n9] at h9 ⊢
      rcases h9 with h9 | h9
      · rcases mem_split n9 h9 with h | h
        · rw [h] at e; have := t _ e; simp only at this; simp [this]
        · simp [h]
      · simp [h9]

/-- what the table does with these states -/
theorem tabR1 : ∀ (q : Fin 22) (s : Fin 18), ∀ z ∈ M q s, z.2.1 = true →
    (z.2.2 ≠ 8 ∧ z.2.2 ≠ 18 ∧ z.2.2 ≠ 19 ∧ z.2.2 ≠ 20) := by
  have h : ∀ (q : Fin 22) (s : Fin 18), (M q s).all (fun z => !z.2.1 ||
      (!(z.2.2 == 8) && (!(z.2.2 == 18) && (!(z.2.2 == 19) && !(z.2.2 == 20))))) = true := by decide +kernel
  intro q s z hz h1
  have := h q s
  rw [Option.mem_def.1 hz] at this
  simpa [h1] using this
theorem tabR2 : ∀ (q : Fin 22) (s : Fin 18), ∀ z ∈ M q s, z.2.1 = true → z.1 = 0 →
    (q = 8 ∧ s = 0) ∨ q = 20 ∨ q = 10 ∨ q = 11 ∨ q = 12 := by
  have h : ∀ (q : Fin 22) (s : Fin 18), (M q s).all (fun z => !(z.2.1 && z.1 == 0) ||
      ((q == 8 && s == 0) || (q == 20 || (q == 10 || (q == 11 || q == 12))))) = true := by decide +kernel
  intro q s z hz h1 h2
  have := h q s
  rw [Option.mem_def.1 hz] at this
  simpa [h1, h2] using this
theorem tabL : ∀ (q : Fin 22) (s : Fin 18), ∀ z ∈ M q s, z.2.1 = false →
    (z.2.2 ≠ 10 ∧ z.2.2 ≠ 11 ∧ z.2.2 ≠ 12) ∧ (z.2.2 = 19 → z.1 = 9) ∧ (z.2.2 = 20 → q = 19) := by
  have h : ∀ (q : Fin 22) (s : Fin 18), (M q s).all (fun z => z.2.1 ||
      ((!(z.2.2 == 10) && (!(z.2.2 == 11) && !(z.2.2 == 12))) && ((!(z.2.2 == 19) || z.1 == 9) && (!(z.2.2 == 20) || q == 19)))) = true := by
    decide +kernel
  intro q s z hz h1
  have := h q s
  rw [Option.mem_def.1 hz] at this
  simpa [h1, ← imp_iff_not_or] using this

theorem last_push {y : Fin 18} {L} (h : y ≠ 0 ∨ L ≠ []) (hl : L.getLast? ≠ some 0) :
    push y L ≠ [] ∧ (push y L).getLast? ≠ some 0 := by
  have e : push y L = y :: L := by
    unfold push; split
    · simp at h
    · rfl
  rw [e]
  refine ⟨by simp, ?_⟩
  cases L with
  | nil => simpa using h
  | cons a L => rwa [List.getLast?_cons_cons]
theorem last_tail {L : List (Fin 18)} (hl : L.getLast? ≠ some 0) : L.tail.getLast? ≠ some 0 := by
  cases L with
  | nil => simp
  | cons a L => cases L with
    | nil => simp
    | cons b L => rwa [List.getLast?_cons_cons] at hl

theorem vD_step {d d' : D} (hi : Inv d) (h : dc d = some d') (h9 : ¬ nine d') : sst (vD d) = some (vD d') ∧ Inv d' := by
  have hs := dc_ds h
  have ok : okd d = true := by
    unfold dc at h; split at h
    · assumption
    · cases h
  have n9 : (9 : Fin 18) ≠ 0 := by decide
  cases d with
  | Rt q L R =>
    obtain ⟨i1, i2, i3⟩ := hi
    simp only [ds] at hs
    simp only [sst, vD, rf_hd]
    rcases e : M q (hd R) with _ | ⟨y, _ | _, q'⟩ <;> rw [e] at hs <;> simp only [Option.some.injEq, reduceCtorEq] at hs
    · subst hs
      obtain ⟨t1, t2, t3⟩ := tabL q _ _ e rfl
      refine ⟨by simp only [rf_push, rf_tail], ⟨t1.1, t1.2.1, t1.2.2, fun h => ?_, fun h => i1.2.2.1 (t3 h)⟩, i3⟩
      exact h9 (by simp only [nine, mem_push n9]; exact .inr (.inl (t2 h).symm))
    · subst hs
      have t1 := tabR1 q _ _ e rfl
      have t3 := tabR2 q _ _ e rfl
      have hy : y ≠ 0 ∨ L ≠ [] := by
        by_cases h0 : y = 0
        · rcases t3 h0 with h | h | h
          · exact absurd h.1 i1.1
          · exact absurd h i1.2.2.2
          · exact .inr (i2 h)
        · exact .inl h0
      obtain ⟨p1, p2⟩ := last_push hy i3
      refine ⟨by simp only [lf_push hy, rf_tail, ← rf_hd], t1, fun _ => p1, p2⟩
  | Lt q L R =>
    obtain ⟨i1, i3⟩ := hi
    cases L with
    | nil =>
      simp only [okd, Bool.or_eq_true, beq_iff_eq] at ok
      rcases ok with ((rfl | rfl) | rfl) | rfl
      · obtain rfl : Rt 9 [] R = d' := Option.some.inj hs
        refine ⟨?_, by simp [Inv]⟩
        have : cns 6 (fun i => lf [] (i + 1)) = lf [] := by funext i; cases i <;> rfl
        exact congrArg (fun z => some ((9 : Fin 22), z, rf R 0, fun i => rf R (i + 1))) this
      · obtain rfl : Lt 19 [] (push 9 R) = d' := Option.some.inj hs
        exact absurd (by simp [nine, mem_push n9]) h9
      · simp at i1
      · simp at i1
    | cons s L =>
      simp only [ds, hd_cons, List.tail_cons] at hs
      have e0 : lf (s :: L) 0 = s := rfl
      simp only [sst, vD, e0]
      rcases e : M q s with _ | ⟨y, _ | _, q'⟩ <;> rw [e] at hs <;> simp only [Option.some.injEq, reduceCtorEq] at hs
      · subst hs
        obtain ⟨t1, t2, t3⟩ := tabL q _ _ e rfl
        refine ⟨by simp only [rf_push]; rfl, ⟨t1.1, t1.2.1, t1.2.2, fun h => ?_, fun h => i1.2.2.2.1 (t3 h)⟩, last_tail i3⟩
        exact h9 (by simp only [nine, mem_push n9]; exact .inr (.inl (t2 h).symm))
      · subst hs
        have t1 := tabR1 q _ _ e rfl
        have t3 := tabR2 q _ _ e rfl
        have hy : y ≠ 0 ∨ L ≠ [] := by
          by_cases h0 : y = 0
          · rcases t3 h0 with ⟨_, rfl⟩ | h | h | h | h
            · right; rintro rfl; simp at i3
            · exact absurd h i1.2.2.2.2
            · exact absurd h i1.1
            · exact absurd h i1.2.1
            · exact absurd h i1.2.2.1
          · exact .inl h0
        obtain ⟨p1, p2⟩ := last_push hy (last_tail i3)
        exact ⟨by simp only [lf_push hy]; rfl, t1, fun _ => p1, p2⟩

/-- `k` steps on the periodic tape -/
inductive Go : ℕ → Cfg 22 17 → Cfg 22 17 → Prop
  | refl (c) : Go 0 c c
  | head {k c d e} : stepP [6] [] M c = some d → Go k d e → Go (k + 1) c e
theorem Go.halts {k c d} (h : Go k c d) (hd : HaltsP [6] [] M d) : HaltsP [6] [] M c := by
  induction h with
  | refl => exact hd
  | head e _ ih => obtain ⟨n, hn⟩ := ih hd; exact ⟨n + 1, .next e hn⟩
theorem Go.back {k c d} (h : Go k c d) : ∀ {N}, HaltsIn (stepP [6] [] M) N c → ∃ N', N = N' + k ∧ HaltsIn (stepP [6] [] M) N' d := by
  induction h with
  | refl => intro N h; exact ⟨N, rfl, h⟩
  | head e _ ih =>
    intro N h
    cases h with
    | stop e' => rw [e] at e'; cases e'
    | next e' h => rw [e] at e'; cases e'; obtain ⟨N', rfl, h'⟩ := ih h; exact ⟨N', rfl, h'⟩

theorem step_exists {c : Cfg 22 17} {x : Str} (h : sst (vP c) = some x) : ∃ c', stepP [6] [] M c = some c' ∧ vP c' = x := by
  rw [← vP_step] at h
  cases e : stepP [6] [] M c with
  | none => rw [e] at h; cases h
  | some c' => rw [e] at h; exact ⟨c', rfl, Option.some.inj h⟩

theorem nine_path {a b : D} (h : a ⟶* b) (h9 : nine a) : nine b := by
  induction h with
  | refl => exact h9
  | tail _ e ih => exact nine_step (dc_ds e) ih

/-- THE TRANSFER -/
theorem path {a b : D} (h : a ⟶* b) (h9 : ¬ nine b) : ∀ c, Inv a → vP c = vD a → ¬ nine a ∧ Inv b ∧ ∃ k c', Go k c c' ∧ vP c' = vD b := by
  induction h using ReflTransGen.head_induction_on with
  | refl => intro c hi hc; exact ⟨h9, hi, 0, c, .refl c, hc⟩
  | @head a d e r ih =>
    intro c hi hc
    have hd9 : ¬ nine d := fun h => h9 (nine_path r h)
    obtain ⟨s, hi'⟩ := vD_step hi e hd9
    rw [← hc] at s
    obtain ⟨c', s1, s2⟩ := step_exists s
    obtain ⟨_, i, k, c2, g, v⟩ := ih c' hi' s2
    exact ⟨fun h => hd9 (nine_step (dc_ds e) h), i, k + 1, c2, .head s1 g, v⟩

/-! ### the ruler without mark -/
def rp (c : ℕ) : List Bool := List.replicate c false
theorem cap_rp (c) : cap (rp c) = c := by
  induction c with
  | zero => rfl
  | succ c ih => rw [rp, List.replicate_succ, cap]; exact congrArg (· + 1) ih
theorem rul_mem : ∀ (c T t : ℕ), ∀ s ∈ rul (rp c) T t, s = 6 ∨ s = 7 ∨ s = 8
  | 0, _, _ => by simp [rp, rul]
  | c + 1, T, t => by
    have ih := rul_mem c
    rw [rp, List.replicate_succ]
    rcases T with _ | T
    · rcases t with _ | t
      · intro s hs; rcases List.mem_cons.1 hs with rfl | hs
        · simp
        · exact ih _ _ s hs
      · intro s hs; rcases List.mem_cons.1 hs with rfl | hs
        · simp
        · exact ih _ _ s hs
    · intro s hs; rcases List.mem_cons.1 hs with rfl | hs
      · simp
      · exact ih _ _ s hs
theorem lf_rul : ∀ (c t : ℕ), t ≤ c → lf (rul (rp c) 0 t) = fun i => if i < t then 7 else 6
  | 0, t, h => by obtain rfl : t = 0 := by omega
                  funext i; simp [rp, rul, lf]
  | c + 1, t, h => by
    rw [rp, List.replicate_succ]
    rcases t with _ | t
    · have := lf_rul c 0 (by omega)
      rw [rul, lf_cons]; funext i; cases i with
      | zero => rfl
      | succ i => exact congrFun this i
    · have := lf_rul c t (by omega)
      rw [rul, lf_cons]; funext i; cases i with
      | zero => simp [cns]
      | succ i => refine (congrFun this i).trans ?_; simp

theorem price (T t : ℕ) (hT : T ≤ t) : ∀ (c : ℕ), T < c → ∀ R, Lt 14 (rul (rp c) T t) R ⟶* Rt 9 (rul (rp c) 0 t) R := by
  induction T generalizing t with
  | zero =>
    intro c hc R
    obtain ⟨c, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
    cases t <;> exact one rfl .refl
  | succ T ih =>
    intro c hc R
    obtain ⟨c, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    refine one (b := Lt 14 (rul (rp c) T t) (8 :: R)) rfl ?_
    exact (ih t (by omega) c (by omega) _).trans (one rfl .refl)

theorem sta_run' {c n x J t} (h : x + 1 < 2 ^ n) (ht : t < c) : Sta (rp c) n x J t ⟶* Sta (rp c) n (x + 1) (J + ajout t (x + 1)) t := by
  have ht' : t ≤ cap (rp c) := by rw [cap_rp]; omega
  obtain ⟨k, hk⟩ := pf_text n (x + 1) h
  have a : Sta (rp c) n x J t ⟶* entre (rp c) 10 k (text (x + 1)) J t 0 0 [Cell.tok] := by
    refine (iL 15 _ (fa_rep (by decide) J) _ _).trans ((incr n x _ _ h).trans ((lance _ ?_ _).trans ?_))
    · refine fa_app (fun s hs => ?_) ?_
      · rcases pf_mem n _ s (List.mem_reverse.1 hs) with rfl | rfl | rfl <;> simp
      · simp
    · rw [hk]; simp only [entre, tl]; simp [enc]; exact .refl
  have r := course (rp c) 10 (.inl rfl) k (text (x + 1)) J t ht' t 0 0 [Cell.tok] (by omega)
    ⟨by simp, fun _ _ => ⟨_, _, rfl, .inl rfl⟩, fun q' e => by simp at e⟩
  have e : xRun (x + 1) t = runGo (parse (text (x + 1))) [Cell.tok] 0 0 t := rfl
  unfold ajout
  rw [e]
  cases hr : runGo (parse (text (x + 1))) [Cell.tok] 0 0 t with
  | none =>
    rw [hr] at r
    obtain ⟨u', q', ok, _, _, _, b, hs, _⟩ := r
    have s0 : sp q' = 0 := by
      have := hs (by simp)
      rcases q' with _ | ⟨(_ | _) | _ | _, q'⟩ <;> first | rfl | simp at this
    refine a.trans (b.trans ((rest (rp c) t ht' _).trans ?_))
    simpa [s0] using toSta (J := J) hk ok.sp ok.s0 9 (.inl rfl)
  | some z =>
    obtain ⟨T, d⟩ := z
    rw [hr] at r
    obtain ⟨_, r2, r3⟩ := r
    have c' : Sta (rp c) n x J t ⟶* Lt 14 (rul (rp c) T t) (10 :: (List.replicate k 5 ++ ((text (x + 1)).map dg ++ List.replicate (J + d) 12))) := by
      refine a.trans (r3.trans ((iL 13 _ (fa_rep (by decide) k) _ _).trans (one ?_ .refl)))
      simp; rfl
    refine c'.trans ((price T t r2 c (by omega) _).trans ?_)
    simpa [tl, sp] using toSta (J := J + d) (u := 0) (q := []) hk (by simp) (by simp) 9 (.inl rfl)

theorem etapeX' {c n t} (ht : t < c) : ∀ (j x J : ℕ), x + j + 1 = 2 ^ n →
    Sta (rp c) n x J t ⟶* Ovf (rp c) n (J + ∑ y ∈ Reste n x, ajout t y) t
  | 0, x, J, h => by
    have e : Reste n x = ∅ := by ext y; simp [Reste]; omega
    rw [e]; simpa using sta_over h
  | j + 1, x, J, h => by
    have hx : x + 1 < 2 ^ n := by omega
    have nin : x + 1 ∉ Reste n (x + 1) := by simp [Reste]
    rw [reste_succ hx, Finset.sum_insert nin, ← Nat.add_assoc]
    exact (sta_run' hx ht).trans (etapeX' ht j (x + 1) _ (by omega))

/-- a stage that is not the last one -/
theorem etape {c n t J} (hn : 1 ≤ n) (ht : t + 1 < c) (hJ : JO n t J) (ha : ¬ acts n t) :
    ∃ J', JO n (t + 1) J' ∧ ∃ b, dc (Ovf (rp c) n (J + S t n) t) = some b ∧ b ⟶* Ovf (rp c) n (J' + S (t + 1) n) (t + 1) := by
  have f := finale (ρ := rp c) (J := J + S t n) hn (t := t) (by rw [cap_rp]; omega)
  have hnone : runGo (parse (text n)) (q0 n (J + S t n)) 0 0 t = none := by
    rw [← fin_iff hn hJ] at ha; simpa using ha
  rw [hnone] at f
  obtain ⟨J', h1, h2, b, e0, hb, r0, r1, _⟩ := f
  have es : suiv (rp c) t = (rp c, t + 1) := by unfold suiv; rw [cap_rp, ite_eq_left (by omega)]
  rw [es] at r1
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  refine ⟨J', fun hn2 => ⟨fun h => ?_, fun h hd => h2 (by omega) hd⟩, b, hb, r0.trans (r1.trans (etapeX' ht (2 ^ n - n - 1) n J' (by omega)))⟩
  rw [h1 (by omega), q0, ite_eq_right (by omega)]; rfl

/-- the last stage -/
theorem dernier {c n t J} (hn : 1 ≤ n) (ht : t < c) (hJ : JO n t J) (ha : acts n t) :
    ∃ L R, Ovf (rp c) n (J + S t n) t ⟶* Lt 13 (11 :: L) R ∧ ¬ nine (Lt 13 (11 :: L) R) := by
  obtain ⟨k, hk, b0, hb0, a⟩ := debut (ρ := rp c) (J := J + S t n) (t := t) hn
  have ok : Ok 0 0 (q0 n (J + S t n)) := by
    unfold q0; split
    · refine ⟨fun h => ?_, fun _ _ => ⟨_, _, List.replicate_succ, .inl rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
      have := List.eq_of_mem_replicate (List.mem_of_mem_tail h); cases this
    · refine ⟨fun h => ?_, fun _ _ => ⟨_, _, rfl, .inr rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
      have := List.eq_of_mem_replicate h; cases this
  have r := course (rp c) 11 (.inr rfl) k (text n) 0 t (by rw [cap_rp]; omega) t 0 0 _ (by omega) ok
  obtain ⟨⟨T, d⟩, hz⟩ := Option.isSome_iff_exists.1 ((fin_iff hn hJ).2 ha)
  rw [hz] at r
  obtain ⟨_, _, r3⟩ := r
  refine ⟨_, _, one hb0 (a.trans (r3.trans (iL 13 _ (fa_rep (by decide) k) _ _))), ?_⟩
  rintro (h | h)
  · rcases List.mem_cons.1 h with h | h
    · revert h; decide
    · rcases rul_mem _ _ _ _ h with h | h | h <;> revert h <;> decide
  · have : ∀ s ∈ (List.replicate k (5 : Fin 18)).reverse ++ ((text n).map dg ++ List.replicate (0 + d) 12), s ≠ 9 := by
      rw [List.reverse_replicate]
      exact fa_app (fa_rep (by decide) _) (fa_app (fa_dg (by decide) (by decide) _) (fa_rep (by decide) _))
    exact this _ h rfl

/-! ### the beginning: a field with digits 0 in front -/
def pz : ℕ → ℕ → List (Fin 18)
  | 0, _ => []
  | n + 1, x => (if x % 2 = 1 then 2 else 1) :: pz n (x / 2)
theorem pz_mem (n x : ℕ) : ∀ s ∈ pz n x, s = 1 ∨ s = 2 := by
  induction n generalizing x with
  | zero => simp [pz]
  | succ n ih =>
    intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · split <;> simp
    · exact ih _ s hs
theorem pz_zero : ∀ n, pz n 0 = List.replicate n 1
  | 0 => rfl
  | n + 1 => by rw [pz, Nat.zero_div, pz_zero n]; rfl
theorem incr0 : ∀ (n x : ℕ) (L R), x + 1 < 2 ^ n → Lt 15 (pz n x ++ L) R ⟶* Lt 4 L ((pz n (x + 1)).reverse ++ R)
  | 0, x, L, R, h => by simp at h
  | n + 1, x, L, R, h => by
    rw [pow_succ] at h
    rcases Nat.mod_two_eq_zero_or_one x with h2 | h2
    · have e : (x + 1) / 2 = x / 2 := by omega
      have e1 : pz (n + 1) (x + 1) = 2 :: pz n (x / 2) := by rw [pz, e, ite_eq_left (by omega)]
      have e2 : pz (n + 1) x = 1 :: pz n (x / 2) := by rw [pz, ite_eq_right (by omega)]
      rw [e1, e2]
      refine one (b := Lt 4 (pz n (x / 2) ++ L) (2 :: R)) rfl ?_
      simpa using iL 4 _ (fun s hs => by rcases pz_mem n (x / 2) s hs with rfl | rfl <;> decide) L (2 :: R)
    · have e : (x + 1) / 2 = x / 2 + 1 := by omega
      have e1 : pz (n + 1) (x + 1) = 1 :: pz n (x / 2 + 1) := by rw [pz, e, ite_eq_right (by omega)]
      have e2 : pz (n + 1) x = 2 :: pz n (x / 2) := by rw [pz, ite_eq_left h2]
      rw [e1, e2]
      refine one (b := Lt 15 (pz n (x / 2) ++ L) (1 :: R)) rfl (by simpa using incr0 n (x / 2) L (1 :: R) (by omega))
theorem over0 : ∀ (n x : ℕ) (L R), x + 1 = 2 ^ n → Lt 15 (pz n x ++ L) R ⟶* Lt 15 L (List.replicate n 1 ++ R)
  | 0, x, L, R, h => .refl
  | n + 1, x, L, R, h => by
    rw [pow_succ] at h
    have e2 : pz (n + 1) x = 2 :: pz n (x / 2) := by rw [pz, ite_eq_left (by omega)]
    rw [e2]
    refine one (b := Lt 15 (pz n (x / 2) ++ L) (1 :: R)) rfl ?_
    have := over0 n (x / 2) L (1 :: R) (by omega)
    rwa [rep_snoc, ← List.cons_append, ← List.replicate_succ] at this
theorem loop0 (ρ : List Bool) (n : ℕ) : ∀ (j x : ℕ), x + j + 1 = 2 ^ n → Lt 15 (pz n x ++ 10 :: rul ρ 0 0) [] ⟶* Ovf ρ n 0 0
  | 0, x, h => (over0 n x _ _ h).trans (one rfl .refl)
  | j + 1, x, h => by
    refine .trans ?_ (loop0 ρ n j (x + 1) (by omega))
    have m1 : ∀ s ∈ (pz n (x + 1)).reverse, s = 1 ∨ s = 2 := fun s hs => pz_mem _ _ s (List.mem_reverse.1 hs)
    refine (incr0 n x _ _ (by omega)).trans ?_
    rw [List.append_nil]
    refine (lance _ (fun s hs => by rcases m1 s hs with h | h <;> simp [h]) _).trans ?_
    refine (rest ρ 0 (Nat.zero_le _) _).trans (one (b := Rt 10 (10 :: rul ρ 0 0) ((pz n (x + 1)).reverse ++ [16])) rfl ?_)
    have := eff (pz n (x + 1)).reverse (fun s hs => by rcases m1 s hs with rfl | rfl <;> decide) 0 0 [.tok] (by simp) (by simp) 10 (rul ρ 0 0)
    simpa [tl, enc, sp] using this
theorem debut0 (ρ : List Bool) (n : ℕ) : Rt 21 (rul ρ 0 0) (10 :: List.replicate n 1) ⟶* Ovf ρ n 0 0 := by
  refine one (b := Rt 10 (10 :: rul ρ 0 0) (List.replicate n 1)) rfl ?_
  have := iR 10 (List.replicate n 1) (fa_rep (by decide) n) (10 :: rul ρ 0 0) []
  rw [List.append_nil, List.reverse_replicate] at this
  refine this.trans (one (b := Lt 15 (List.replicate n 1 ++ 10 :: rul ρ 0 0) []) rfl ?_)
  rw [← pz_zero]
  exact loop0 ρ n (2 ^ n - 1) 0 (by have := Nat.two_pow_pos n; omega)

/-! ### the halting criterion -/
theorem inv_ovf (c n J t) : Inv (Ovf (rp c) n J t) := by
  refine ⟨by decide, fun _ => by simp, fun h => ?_⟩
  rcases List.mem_cons.1 (List.mem_of_getLast? h) with h | h
  · revert h; decide
  · rcases rul_mem _ _ _ _ h with h | h | h <;> revert h <;> decide
theorem nine_ovf (c n J t) : ¬ nine (Ovf (rp c) n J t) := by
  rintro (h | h)
  · rcases List.mem_cons.1 h with h | h
    · revert h; decide
    · rcases rul_mem _ _ _ _ h with h | h | h <;> revert h <;> decide
  · exact fa_app (P := (· ≠ 9)) (fa_rep (by decide) n) (fa_rep (by decide) J) _ h rfl
theorem vD_ovf {c c' t : ℕ} (h : t ≤ c) (h' : t ≤ c') (n J) : vD (Ovf (rp c) n J t) = vD (Ovf (rp c') n J t) := by
  simp only [Ovf, vD, lf_cons, lf_rul c t h, lf_rul c' t h']

theorem fini {n t J} (hn : 1 ≤ n) (hJ : JO n t J) (ha : acts n t) (x : Cfg 22 17)
    (hx : vP x = vD (Ovf (rp (t + 2)) n (J + S t n) t)) : HaltsP [6] [] M x := by
  obtain ⟨L, R, h1, h2⟩ := dernier (c := t + 2) hn (by omega) hJ ha
  obtain ⟨_, _, k, y, g, v⟩ := path h1 h2 x (inv_ovf _ _ _ _) hx
  refine g.halts ⟨0, .stop ?_⟩
  have : sst (vP y) = none := by rw [v]; rfl
  rw [← vP_step] at this
  simpa using this
theorem suite {n t J} (hn : 1 ≤ n) (hJ : JO n t J) (ha : ¬ acts n t) (x : Cfg 22 17)
    (hx : vP x = vD (Ovf (rp (t + 2)) n (J + S t n) t)) :
    ∃ J', JO n (t + 1) J' ∧ ∃ k y, Go (k + 1) x y ∧ vP y = vD (Ovf (rp (t + 1 + 2)) n (J' + S (t + 1) n) (t + 1)) := by
  obtain ⟨J', j, b, hb, r⟩ := etape (c := t + 2) hn (by omega) hJ ha
  refine ⟨J', j, ?_⟩
  have n9 := nine_ovf (t + 2) n (J' + S (t + 1) n) (t + 1)
  have b9 : ¬ nine b := fun h => n9 (nine_path r h)
  obtain ⟨s, i⟩ := vD_step (inv_ovf _ _ _ _) hb b9
  rw [← hx] at s
  obtain ⟨z, z1, z2⟩ := step_exists s
  obtain ⟨_, _, k, y, g, v⟩ := path r n9 z i z2
  exact ⟨k, y, .head z1 g, v.trans (vD_ovf (by omega) (by omega) _ _)⟩

theorem ovf_iff {n : ℕ} (hn : 1 ≤ n) (x : Cfg 22 17) (hx : vP x = vD (Ovf (rp 2) n 0 0)) : HaltsP [6] [] M x ↔ ∃ t, acts n t := by
  have j0 : JO n 0 0 := fun _ => ⟨by simp, by simp⟩
  have hx' : vP x = vD (Ovf (rp (0 + 2)) n (0 + S 0 n) 0) := by rw [S_zero]; exact hx
  constructor
  · rintro ⟨N, hN⟩
    by_contra hna
    push Not at hna
    have key : ∀ N t J x, JO n t J → vP x = vD (Ovf (rp (t + 2)) n (J + S t n) t) → ¬ HaltsIn (stepP [6] [] M) N x := by
      intro N
      induction N using Nat.strong_induction_on with
      | _ N ih =>
        intro t J x hJ hx h
        obtain ⟨J', j, k, y, g, v⟩ := suite hn hJ (hna t) x hx
        obtain ⟨N', e, h'⟩ := g.back h
        exact ih N' (by omega) _ _ _ j v h'
    exact key N 0 0 x j0 hx' hN
  · rintro ⟨t1, h1⟩
    have key : ∀ d t J x, t + d = t1 → JO n t J → vP x = vD (Ovf (rp (t + 2)) n (J + S t n) t) → HaltsP [6] [] M x := by
      intro d
      induction d with
      | zero => intro t J x e hJ hx; obtain rfl : t = t1 := by omega
                exact fini hn hJ h1 x hx
      | succ d ih =>
        intro t J x e hJ hx
        by_cases ha : acts n t
        · exact fini hn hJ ha x hx
        · obtain ⟨J', j, k, y, g, v⟩ := suite hn hJ ha x hx
          exact g.halts (ih _ _ _ (by omega) j v)
    exact key t1 0 0 x (by omega) j0 hx'

/-- the same tape with the head `p` cells further to the left -/
def startAt (n p : ℕ) : Cfg 22 17 := (21, [], 6, List.replicate p 6 ++ 10 :: List.replicate n 1)
/-- THE CRITERION: from `...iiii # 0^n`, state N, head on any `i`, the machine halts iff program `n` halts at some stage. -/
theorem start_iff {n : ℕ} (hn : 1 ≤ n) (p : ℕ) : HaltsP [6] [] M (startAt n p) ↔ ∃ t, acts n t := by
  have e : ∀ c, List.replicate c 6 ++ rul (rp 2) 0 0 = rul (rp (c + 2)) 0 0 := by
    intro c
    induction c with
    | zero => rfl
    | succ c ih => rw [List.replicate_succ, List.cons_append, ih, show c + 1 + 2 = (c + 2) + 1 by omega]; rfl
  have r : Rt 21 (rul (rp 2) 0 0) (List.replicate (p + 1) 6 ++ 10 :: List.replicate n 1) ⟶* Ovf (rp (p + 1 + 2)) n 0 0 := by
    refine (iR 21 _ (fa_rep (by decide) (p + 1)) _ _).trans ?_
    rw [List.reverse_replicate, e]; exact debut0 _ n
  have i : Inv (Rt 21 (rul (rp 2) 0 0) (List.replicate (p + 1) 6 ++ 10 :: List.replicate n 1)) := by
    refine ⟨by decide, by decide, by decide⟩
  have v : vP (startAt n p) = vD (Rt 21 (rul (rp 2) 0 0) (List.replicate (p + 1) 6 ++ 10 :: List.replicate n 1)) := by
    simp only [vP, vD, startAt, lf_rul 2 0 (by omega), List.replicate_succ, List.cons_append]
    refine congrArg _ (Prod.ext ?_ rfl)
    funext i; simp [lf]
  obtain ⟨_, _, k, y, g, hy⟩ := path r (nine_ovf _ _ _ _) _ i v
  rw [vD_ovf (c' := 2) (by omega) (by omega)] at hy
  rw [← ovf_iff hn y hy]
  exact ⟨fun ⟨N, h⟩ => by obtain ⟨N', _, h'⟩ := g.back h; exact ⟨N', h'⟩, g.halts⟩
theorem mem_iff {n : ℕ} (hn : 1 ≤ n) : n ∈ HaltLeft ↔ ∃ t, acts n t := start_iff hn 0

/-! ### degrees -/
theorem haltLeft_re : REPred (· ∈ HaltLeft) := by
  let f : ℕ → ℕ → Bool := fun n N => !(stepP [6] [] M (Fb.itP [6] [] M N (startLeft n))).isSome
  have rep : Primrec fun m : ℕ => List.replicate m (1 : Fin 18) :=
    (Primrec.list_map Primrec.list_range (Primrec.const 1).to₂).of_eq fun m => by simp
  have hs : Primrec startLeft := (Primrec.const _).pair ((Primrec.const _).pair ((Primrec.const _).pair
    (Primrec.list_cons.comp (Primrec.const _) rep)))
  have pit : Primrec fun z : ℕ × ℕ => Fb.itP [6] [] M z.2 (startLeft z.1) :=
    Primrec.nat_iterate Primrec.snd (hs.comp Primrec.fst)
      ((Primrec.option_getD.comp ((Fb.stepP_prim [6] [] M).comp Primrec.snd) Primrec.snd).to₂)
  have hf : Primrec₂ f := Primrec.not.comp (Primrec.option_isSome.comp ((Fb.stepP_prim [6] [] M).comp pit))
  refine (PB.re_exists_bool hf.to_comp).of_eq fun n => ?_
  constructor
  · rintro ⟨N, h⟩
    refine (Fb.halts_itP [6] [] M N _).1 ⟨0, .stop ?_⟩
    simpa [f] using h
  · rintro ⟨N, h⟩
    refine ⟨N, ?_⟩
    have key : ∀ N c, HaltsIn (stepP [6] [] M) N c → stepP [6] [] M (Fb.itP [6] [] M N c) = none := by
      intro N c h
      induction h with
      | stop e => exact e
      | @next N c d e _ ih =>
        have : Fb.itP [6] [] M (N + 1) c = Fb.itP [6] [] M N d := by
          unfold Fb.itP; rw [Function.iterate_succ_apply]; simp only [e, Option.getD_some]
        rw [this]; exact ih
    simp [f, key N _ h]

/-- even many-one: the halting problem reduces to `HaltLeft` -/
theorem K_le : (· ∈ IntermediateMachine.K) ≤₀ (· ∈ HaltLeft) := by
  let R : List.Vector ℕ 2 × ℕ × ℕ → Prop := fun q => PoC.halts q.1.head.unpair.1 q.1.head.unpair.2 q.2.2
  have hR : PrimrecPred R := by
    have h : Primrec fun q : List.Vector ℕ 2 × ℕ × ℕ => q.1.head.unpair := Primrec.unpair.comp (Primrec.vector_head.comp Primrec.fst)
    exact PoC.halts_prim.comp (((Primrec.fst.comp h).pair (Primrec.snd.comp h)).pair (Primrec.snd.comp Primrec.snd))
  obtain ⟨w, C, hw, hhead, hlen, -, hfin⟩ := univ 2 R hR
  let y : ℕ → List.Vector ℕ 2 := fun e => ⟨[e, 3], rfl⟩
  have hy : Primrec y := Primrec.vector_toList_iff.1 (Primrec.list_cons.comp Primrec.id (Primrec.const [3]))
  let g : ℕ → ℕ := fun e => PB.num (w false (y e))
  have hg : Primrec g := PB.num_prim.comp ((hw false).comp hy)
  refine ⟨g, hg.to_comp, fun e => ?_⟩
  obtain ⟨gt, h2, _⟩ := PB.num_spec (hhead false (y e))
  have g4 : 4 ≤ g e := by
    have h3 : 3 ≤ (w false (y e)).length := by
      have := (hlen false (y e)).1
      have e1 : (y e).toList.sum = e + 3 := by simp [y, List.Vector.toList]
      omega
    have : 2 ^ 2 ≤ 2 ^ ((w false (y e)).length - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    show 4 ≤ PB.num (w false (y e))
    omega
  have hK : ∀ s, 1 ≤ s → ((∃ t, (finalRun (g e) s t).isSome) ↔ e ∈ IntermediateMachine.K) := by
    intro s hs
    have := hfin (y e) s hs
    unfold finalRun
    rw [show text (g e) = w false (y e) from gt, this]
    show (∃ t, PoC.halts e.unpair.1 e.unpair.2 t) ↔ _
    exact (PoC.dom_iff _ _).symm
  show e ∈ IntermediateMachine.K ↔ g e ∈ HaltLeft
  rw [mem_iff (by omega)]
  obtain ⟨t0, ht0, hlim⟩ := PB.limit (g e)
  constructor
  · intro h
    obtain ⟨t, ht⟩ := (hK (S t0 (g e)) (PB.S_pos g4 ht0)).2 h
    refine ⟨max t t0, ?_⟩
    have hi : inp (max t t0) (g e) = S t0 (g e) := by
      have : max t t0 ≠ 1 := by have := le_max_right t t0; omega
      unfold inp
      rw [ite_eq_right this]
      exact PB.S_congr (hlim _ (le_max_right t t0))
    show (finalRun (g e) (inp (max t t0) (g e)) (max t t0)).isSome
    rw [hi]
    exact PB.finalRun_mono (le_max_left t t0) ht
  · rintro ⟨t, ht⟩
    have t2 := (acts_ge ht).2
    have hi : inp t (g e) = S t (g e) := ite_eq_right (by omega)
    have ht' : (finalRun (g e) (inp t (g e)) t).isSome := ht
    rw [hi] at ht'
    exact (hK _ (PB.S_pos g4 t2)).1 ⟨t, ht'⟩
end Pl
end M22x18

/-- On the tapes `...iiii # 0^n`, the halting problem of the 22 x 18 machine is c.e. and has the degree of the halting problem. -/
theorem IntermediateMachine.machine22x18_periodic_left : M22x18.StatementPeriodicLeft :=
  ⟨M22x18.Pl.haltLeft_re, RecursiveIn.iff_nat.2 (PoC.re_le_K M22x18.Pl.haltLeft_re), ExplicitSet.turing_of_m M22x18.Pl.K_le⟩
