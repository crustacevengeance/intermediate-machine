import IntermediateMachine.H0.KTrivial.Loop
import IntermediateMachine.H0.Basic
import IntermediateMachine.H0.Primrec
import IntermediateMachine.H0.Degree
import IntermediateMachine.H0.Watchers
/-! The bits read by a run, and the measure of the words on which the run reads a given sequence, stops, and does not stop
too early. -/
namespace H0.KT
open StateTransition Relation
open A3.Term (rowNumber)

/-- On the word `w`, the first bits read by `R` in the run from `s` are `σ`. -/
inductive Rd : State → List Bool → List Bool → Prop
  | nil (s w) : Rd s w []
  | free {s s' w σ} : micro s = .free s' → Rd s' w σ → Rd s w σ
  | tick {s s' b w σ} : micro s = .tick s' → Rd s' w σ → Rd s (b :: w) σ
  | read {s s0 s1 b w σ} : micro s = .read s0 s1 → Rd (cond b s1 s0) w σ → Rd s (b :: w) (b :: σ)

theorem Rd.append {s w σ} (h : Rd s w σ) (u : List Bool) : Rd s (w ++ u) σ := by
  induction h with
  | nil => exact .nil _ _
  | free h _ ih => exact .free h ih
  | tick h _ ih => exact .tick h ih
  | read h _ ih => exact .read h ih

theorem Rd.comparable {s w σ} (h : Rd s w σ) : ∀ {τ}, Rd s w τ → σ <+: τ ∨ τ <+: σ := by
  induction h with
  | nil => exact fun _ => .inl List.nil_prefix
  | free h _ ih =>
    intro τ k
    cases k with
    | nil => exact .inr List.nil_prefix
    | free h' k => rw [h] at h'; cases h'; exact ih k
    | tick h' k | read h' k => rw [h] at h'; cases h'
  | tick h _ ih =>
    intro τ k
    cases k with
    | nil => exact .inr List.nil_prefix
    | tick h' k => rw [h] at h'; cases h'; exact ih k
    | free h' k | read h' k => rw [h] at h'; cases h'
  | read h _ ih =>
    intro τ k
    cases k with
    | nil => exact .inr List.nil_prefix
    | read h' k => rw [h] at h'; cases h'; simpa [List.cons_prefix_cons] using ih k
    | free h' k | tick h' k => rw [h] at h'; cases h'

/-- The run from `s` stops on `w`, not before `n` bits, and the bits that it reads begin with `σ`. -/
def G (s : State) (n : ℕ) (σ w : List Bool) : Prop := Halts s w ∧ (∀ m < n, ¬ Halts s (w.take m)) ∧ Rd s w σ

theorem G.append {s n σ w} (h : G s n σ w) (u : List Bool) : G s n σ (w ++ u) := by
  refine ⟨h.1.append u, fun m hm => ?_, h.2.2.append u⟩
  have hw : n ≤ w.length := by
    by_contra hc
    exact h.2.1 w.length (by omega) (by rw [List.take_length]; exact h.1)
  rw [List.take_append_of_le_length (by omega)]; exact h.2.1 m hm

theorem not_halts_take_succ {s} {f : Bool → State} (h : ∀ b w, Halts s (b :: w) ↔ Halts (f b) w) (h0 : ¬ Halts s [])
    {n b w} (k : ∀ m < n, ¬ Halts (f b) (w.take m)) : ∀ m < n + 1, ¬ Halts s ((b :: w).take m) := by
  intro m hm
  cases m with
  | zero => simpa using h0
  | succ m => rw [List.take_succ_cons, h]; exact k m (by omega)

/-- For every large length, the measure of `G` is at least `2^-r`. -/
def Dens (s : State) (r n : ℕ) (σ : List Bool) : Prop := ∃ t0, ∀ t ≥ t0, 2 ^ t ≤ 2 ^ r * cnt t (G s n σ)

theorem Dens.stop {s} (h : micro s = .stop) : Dens s 0 0 [] :=
  ⟨0, fun t _ => by rw [cnt_true fun v _ => ⟨.stop h, by simp, .nil _ _⟩]; simp⟩

theorem Dens.free {s s' r n σ} (h : micro s = .free s') : Dens s' r n σ → Dens s r n σ := fun ⟨t0, k⟩ =>
  ⟨t0, fun t ht => (k t ht).trans (Nat.mul_le_mul_left _ (cnt_mono fun v _ g =>
    ⟨.free h g.1, fun m hm => by rw [halts_free h]; exact g.2.1 m hm, .free h g.2.2⟩))⟩

theorem G.tick {s s' n σ b w} (h : micro s = .tick s') (g : G s' n σ w) : G s (n + 1) σ (b :: w) :=
  ⟨.tick h g.1, not_halts_take_succ (f := fun _ => s') (fun b w => by rw [halts_tick h]; simp)
    (by rw [halts_tick h]; simp) g.2.1, .tick h g.2.2⟩
theorem G.read {s s0 s1 n σ b w} (h : micro s = .read s0 s1) (g : G (cond b s1 s0) n σ w) : G s (n + 1) (b :: σ) (b :: w) :=
  ⟨.read h g.1, not_halts_take_succ (f := fun b => cond b s1 s0) (fun b w => by rw [halts_read h]; simp)
    (by rw [halts_read h]; simp) g.2.1, .read h g.2.2⟩
theorem G.mono {s n n' σ w} (h : n' ≤ n) (g : G s n σ w) : G s n' σ w := ⟨g.1, fun m hm => g.2.1 m (by omega), g.2.2⟩
theorem G.short {s n σ w} (g : G s n σ w) : G s n [] w := ⟨g.1, g.2.1, .nil _ _⟩

theorem Dens.tick {s s' r n σ} (h : micro s = .tick s') : Dens s' r n σ → Dens s r n σ := fun ⟨t0, k⟩ => by
  refine ⟨t0 + 1, fun t ht => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  have h1 := k t (by omega)
  have h2 : ∀ b, cnt t (G s' n σ) ≤ cnt t (fun v => G s n σ (b :: v)) := fun b =>
    cnt_mono fun v _ g => (g.tick h).mono (by omega)
  have h3 := h2 false; have h4 := h2 true
  rw [cnt, pow_succ]
  nlinarith [Nat.mul_le_mul_left (2 ^ r) h3, Nat.mul_le_mul_left (2 ^ r) h4]

theorem Dens.rn {s s' r n σ} (h : Rn s s') (k : Dens s' r n σ) : Dens s r n σ := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact k
  | head h _ ih =>
    simp only [nu, Option.mem_def] at h
    split at h
    · rename_i h1; cases h; exact .free h1 ih
    · rename_i h1; cases h; exact .tick h1 ih
    · cases h

theorem Dens.read {s s0 s1 r n σ} (b : Bool) (h : micro s = .read s0 s1) :
    Dens (cond b s1 s0) r n σ → Dens s (r + 1) (n + 1) (b :: σ) := fun ⟨t0, k⟩ => by
  refine ⟨t0 + 1, fun t ht => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  have h1 := k t (by omega)
  have h2 : cnt t (G (cond b s1 s0) n σ) ≤ cnt t (fun v => G s (n + 1) (b :: σ) (b :: v)) :=
    cnt_mono fun v _ g => g.read h
  have h3 : cnt t (fun v => G s (n + 1) (b :: σ) (b :: v)) ≤ cnt (t + 1) (G s (n + 1) (b :: σ)) := by
    rw [cnt]; cases b <;> omega
  have := Nat.mul_le_mul_left (2 ^ r) (h2.trans h3)
  rw [pow_succ, pow_succ]; nlinarith

theorem Dens.read2 {s s0 s1 n} (h : micro s = .read s0 s1) (h0 : Dens s0 0 n []) (h1 : Dens s1 0 n []) :
    Dens s 0 (n + 1) [] := by
  obtain ⟨t0, k0⟩ := h0
  obtain ⟨t1, k1⟩ := h1
  refine ⟨max t0 t1 + 1, fun t ht => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  have e0 := k0 t (by omega)
  have e1 := k1 t (by omega)
  have f0 : cnt t (G s0 n []) ≤ cnt t (fun v => G s (n + 1) [] (false :: v)) := cnt_mono fun v _ g =>
    (G.read (b := false) h g).short
  have f1 : cnt t (G s1 n []) ≤ cnt t (fun v => G s (n + 1) [] (true :: v)) := cnt_mono fun v _ g =>
    (G.read (b := true) h g).short
  rw [cnt, pow_succ]; omega

/-! ### The program with a test -/
theorem rowNumber_snoc (h : List Bool) (b : Bool) : rowNumber (h ++ [b]) = 2 * rowNumber h + b.toNat := by
  unfold rowNumber; rw [List.foldl_append]; rfl

open Classical in
/-- The code `c` computes the test `tst` on the bits read. -/
def Tests (c : Turing.ToPartrec.Code) (tst : List Bool → Prop) : Prop :=
  ∀ h, [if tst h then 0 else rowNumber h + 1] ∈ c.eval [rowNumber h]

theorem loop_dens {c tst} (hc : Tests c tst) {σ : List Bool} {n K : ℕ}
    (H1 : ∀ h, tst h → (h <+: σ ∨ σ <+: h) → σ <+: h ∧ n ≤ h.length)
    (H2 : ∀ h, K ≤ h.length → σ <+: h → tst h) :
    ∀ j h s, K + σ.length ≤ h.length + j → (h <+: σ ∨ σ <+: h) → Loop (cmp c) (rowNumber h) s →
      Dens s (σ.length - h.length) (n - h.length) (σ.drop h.length) := by
  intro j
  induction j with
  | zero =>
    intro h s hl hcomp hs
    have h1 : σ <+: h := by
      rcases hcomp with k | k
      · rw [k.eq_of_length (by have := k.length_le; omega)]
      · exact k
    have ht := H2 h (by omega) h1
    obtain ⟨s', r1, r2⟩ := round c hs (hc h)
    refine .rn r1 ?_
    rcases r2 with ⟨_, rfl⟩ | ⟨m, A, B, e, _⟩
    · have := (H1 h ht hcomp).2
      rw [List.drop_eq_nil_of_le h1.length_le, Nat.sub_eq_zero_of_le h1.length_le, Nat.sub_eq_zero_of_le this]
      exact .stop rfl
    · simp [ht] at e
  | succ j ih =>
    intro h s hl hcomp hs
    obtain ⟨s', r1, r2⟩ := round c hs (hc h)
    refine .rn r1 ?_
    by_cases ht : tst h
    · obtain ⟨h1, h2⟩ := H1 h ht hcomp
      rcases r2 with ⟨_, rfl⟩ | ⟨m, A, B, e, _⟩
      · rw [List.drop_eq_nil_of_le h1.length_le, Nat.sub_eq_zero_of_le h1.length_le, Nat.sub_eq_zero_of_le h2]
        exact .stop rfl
      · simp [ht] at e
    · rcases r2 with ⟨e, _⟩ | ⟨m, A, B, e, rfl, hA, hB⟩
      · simp [ht] at e
      · obtain rfl : rowNumber h = m := by simpa [ht] using e
        have child : ∀ b, (h ++ [b] <+: σ ∨ σ <+: h ++ [b]) → Dens (cond b (B, []) (A, []))
            (σ.length - (h.length + 1)) (n - (h.length + 1)) (σ.drop (h.length + 1)) := by
          intro b hb
          have := fun s => ih (h ++ [b]) s (by simp; omega) hb
          simp only [List.length_append, List.length_singleton, rowNumber_snoc] at this
          cases b
          · obtain ⟨s0, q1, q2⟩ := hA; exact .rn q1 (this s0 q2)
          · obtain ⟨s0, q1, q2⟩ := hB; exact .rn q1 (this s0 q2)
        have weak : ∀ {s r σ}, Dens s r (n - (h.length + 1) + 1) σ → Dens s r (n - h.length) σ := fun ⟨t0, k⟩ =>
          ⟨t0, fun t ht => (k t ht).trans (Nat.mul_le_mul_left _ (cnt_mono fun v _ g => g.mono (by omega)))⟩
        by_cases hlt : h.length < σ.length
        · have h1 : h <+: σ := by
            rcases hcomp with k | k
            · exact k
            · have := k.length_le; omega
          obtain ⟨τ, rfl⟩ := h1
          cases τ with
          | nil => simp at hlt
          | cons b τ =>
            have := Dens.read (s := (.R, [A, B])) b rfl (child b (.inl ⟨τ, by simp⟩))
            have e1 : (h ++ b :: τ).drop (h.length + 1) = τ := by
              rw [show h ++ b :: τ = (h ++ [b]) ++ τ by simp]
              exact List.drop_left' (by simp)
            rw [e1] at this
            rw [List.drop_left, show (h ++ b :: τ).length - h.length = (h ++ b :: τ).length - (h.length + 1) + 1 by
              simp; omega]
            exact weak this
        · have h1 : σ <+: h := by
            rcases hcomp with k | k
            · rw [k.eq_of_length (by have := k.length_le; omega)]
            · exact k
          have c0 := child false (.inr (h1.trans (List.prefix_append _ _)))
          have c1 := child true (.inr (h1.trans (List.prefix_append _ _)))
          rw [List.drop_eq_nil_of_le (by omega), Nat.sub_eq_zero_of_le (by omega)] at c0 c1 ⊢
          exact weak (.read2 rfl c0 c1)

/-- The program. -/
def prog (c : Turing.ToPartrec.Code) : Tm := lP (cmp c)
/-- Its first state. -/
def st (c : Turing.ToPartrec.Code) : State := (prog c, [.R])

theorem prog_dens {c tst} (hc : Tests c tst) {σ : List Bool} {n K : ℕ}
    (H1 : ∀ h, tst h → (h <+: σ ∨ σ <+: h) → σ <+: h ∧ n ≤ h.length)
    (H2 : ∀ h, K ≤ h.length → σ <+: h → tst h) : Dens (st c) σ.length n σ := by
  obtain ⟨s, h1, h2⟩ := lP_start (cmp c)
  exact .rn h1 (by simpa using loop_dens hc H1 H2 (K + σ.length) [] s (by simp) (.inl List.nil_prefix) h2)

/-! ### Sums -/
theorem cnt_or (n) (P Q : List Bool → Prop) (h : ∀ v, P v → ¬ Q v) : cnt n P + cnt n Q ≤ cnt n (fun v => P v ∨ Q v) := by
  induction n generalizing P Q with
  | zero => have := h []; unfold cnt; by_cases P [] <;> by_cases Q [] <;> simp_all
  | succ n ih =>
    have h0 := ih (fun v => P (false :: v)) (fun v => Q (false :: v)) fun v => h _
    have h1 := ih (fun v => P (true :: v)) (fun v => Q (true :: v)) fun v => h _
    simp only [cnt]; omega

theorem cnt_sum (t : ℕ) (s : State) (N : List Bool → ℕ) (S : Finset (List Bool))
    (hS : ∀ σ ∈ S, ∀ τ ∈ S, σ <+: τ → σ = τ) :
    ∑ σ ∈ S, cnt t (G s (N σ) σ) ≤ cnt t (fun v => ∃ σ ∈ S, G s (N σ) σ v) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    refine (Nat.add_le_add_left (ih fun σ h τ k => hS σ (by simp [h]) τ (by simp [k])) _).trans
      ((cnt_or _ _ _ ?_).trans (cnt_mono ?_))
    · rintro v g ⟨σ, hσ, g'⟩
      have : a = σ := by
        rcases g.2.2.comparable g'.2.2 with k | k
        · exact hS _ (by simp) _ (by simp [hσ]) k
        · exact (hS _ (by simp [hσ]) _ (by simp) k).symm
      exact ha (this ▸ hσ)
    · rintro v _ (g | ⟨σ, hσ, g⟩)
      · exact ⟨a, by simp, g⟩
      · exact ⟨σ, by simp [hσ], g⟩

theorem noR_prog (c) : NoR (prog c) := by
  simp [prog, lP, lB, lX, SC, CN, I, Do, Du, DL, NoR, noR_cmp c]

theorem cnt_G_late (c) (N : List Bool → ℕ) (S : Finset (List Bool)) (m t : ℕ) (hm : ∀ σ ∈ S, m < N σ) :
    cnt t (fun v => ∃ σ ∈ S, G (st c) (N σ) σ v) ≤ late m ((text (prog c)).length + t) := by
  refine le_trans (cnt_mono ?_) (cnt_prefix (text (prog c)) t fun v => E v ∧ ¬ E (v.take m))
  rintro v _ ⟨σ, hσ, g⟩
  refine ⟨(E_text _ (noR_prog c) _).2 g.1, fun k => g.2.1 m (hm σ hσ) ((E_text _ (noR_prog c) _).1 ?_)⟩
  have := k.append (((text (prog c)) ++ v.take m).drop m)
  rwa [show (text (prog c) ++ v).take m = (text (prog c) ++ v.take m).take m by
    simp [List.take_append, List.take_take], List.take_append_drop] at this
end H0.KT
