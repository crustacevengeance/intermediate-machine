import IntermediateMachine.H0.KTrivial.Compiler
import IntermediateMachine.H0.Programs
/-! A program for the machine `H0` that reads bits with `R`, one in each round. It keeps the number `1 b₁ ... b_i` (binary)
of the bits read. In each round the code `c` is run on this number `n`: if it returns `0`, the program stops; if it
returns `m + 1`, the program reads a bit `b` and goes on with `2 m + b`. -/
namespace H0.KT
open StateTransition Relation Turing.ToPartrec

/-- `\x r L. L K K K (\p. r (x x r (Do p)) (x x r (Du p)))` -/
def lX : Tm := .S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.S ⬝ (.S ⬝ (.S ⬝ I ⬝ (.K ⬝ .K)) ⬝ (.K ⬝ .K)) ⬝ (.K ⬝ .K)))))) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ .K))) ⬝ (.S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ .S))) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ .K))) ⬝ (.S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ .S))) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ .K))) ⬝ (.S ⬝ I ⬝ I)))) ⬝ (.K ⬝ (.K ⬝ Do)))))) ⬝ (.S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ .S))) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ .K))) ⬝ (.S ⬝ I ⬝ I)))) ⬝ (.K ⬝ (.K ⬝ Du)))))
/-- `\x r n. C (lX x r) (CN n K)` -/
def lB (C : Tm) : Tm := .S ⬝ (.S ⬝ (.K ⬝ .S) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ .S))) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ .K))) ⬝ (.S ⬝ (.K ⬝ (.S ⬝ (.K ⬝ C))) ⬝ lX)))) ⬝ (.K ⬝ (.K ⬝ (.S ⬝ CN ⬝ (.K ⬝ .K))))
/-- `\r. lB lB r (SC K)` -/
def lP (C : Tm) : Tm := .S ⬝ (lB C ⬝ lB C) ⬝ (.K ⬝ (SC ⬝ .K))

/-- Beginning of a round with the number `n`. -/
def Loop (C : Tm) (n : ℕ) (s : State) : Prop :=
  ∃ x x' r N, s = (x, [x', r, N]) ∧ Le x (lB C) ∧ Le x' (lB C) ∧ Le r .R ∧ RepN n N

/-- End of the computation of a round. -/
def Q (C : Tm) (w : List ℕ) (s : State) : Prop :=
  (w.headI = 0 ∧ s = (.K, [])) ∨ ∃ m A B, w.headI = m + 1 ∧ s = (.R, [A, B]) ∧
    Fut (A, []) (Loop C (2 * m)) ∧ Fut (B, []) (Loop C (2 * m + 1))

theorem Q_blocked (C : Tm) : ∀ v s, Q C v s → nu s = none := by
  rintro v s (⟨_, rfl⟩ | ⟨m, A, B, _, rfl, _⟩) <;> rfl

theorem lP_start (C : Tm) : Fut (lP C, [.R]) (Loop C 1) := by
  unfold lP; skh
  exact halt ⟨_, _, _, _, rfl, fun s => by skh, fun s => by skh, fun s => by skh,
    repN_succ (N := .K) (fun s => by skh) repN_zero⟩

theorem rep_Do' {X p n} (h : ∀ s, Rn (X, s) (Do, p :: s)) (hp : RepN n p) : RepN (2 * n) X :=
  rep_double _ hp .rfl fun s => r_trans (h s) (by unfold Do; skh)
theorem rep_Du' {X p n} (h : ∀ s, Rn (X, s) (Du, p :: s)) (hp : RepN n p) : RepN (2 * n + 1) X := by
  refine repN_succ (N := ?N0) ?h ?r
  case h => intro s; refine r_trans (h s) ?_; unfold Du; skh
  exact rep_double _ hp .rfl fun s => by skh

theorem round (c : Code) {n s w} (h : Loop (cmp c) n s) (hw : w ∈ c.eval [n]) : Fut s (Q (cmp c) w) := by
  obtain ⟨x, x', r, N, rfl, hx, hx', hr, hN⟩ := h
  refine .trans (hx _) ?_
  unfold lB; skh
  refine cmp_run (Q_blocked _) c ?_ (repL_cons (N := ?N9) (V := ?V9) ?e9 ?f9 ?g9) hw
  case e9 => intro s; skh
  · intro v L hL
    unfold lX; skh
    refine head_use hL (fun s => by skh) (fun s => by skh) (fun h0 => ?_) fun m p h1 hp => ?_
    · skh; exact halt (.inl ⟨h0, rfl⟩)
    · skh
      refine .trans (r_trans (by skh) (hr _)) (halt (.inr ⟨m, _, _, h1, rfl, ?_, ?_⟩))
      · skh
        refine halt ⟨_, _, _, _, rfl, ?_, ?_, ?_, rep_Do' (p := p) ?_ hp⟩
        · exact fun s => r_trans (by skh) (hx' s)
        · exact fun s => r_trans (by skh) (hx' s)
        · exact fun s => r_trans (by skh) (hr s)
        · exact fun s => by skh
      · skh
        refine halt ⟨_, _, _, _, rfl, ?_, ?_, ?_, rep_Du' (p := p) ?_ hp⟩
        · exact fun s => r_trans (by skh) (hx' s)
        · exact fun s => r_trans (by skh) (hx' s)
        · exact fun s => r_trans (by skh) (hr s)
        · exact fun s => by skh
  · exact hN.le fun s => by skh
  · exact repL_nil.le fun s => by skh
end H0.KT
