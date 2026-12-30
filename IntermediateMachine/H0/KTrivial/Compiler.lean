import IntermediateMachine.H0.Compiler
/-! The compiler of `H0/Compiler.lean`, with an arbitrary final continuation. The proofs are the same; only the case of
the empty continuation changes: when the code returns `v`, the state satisfies `Q v`. -/
namespace H0.KT
open StateTransition Relation Turing.ToPartrec

/- `Q v`: what must hold when the code has returned the list `v` (a blocked state). -/
variable (Q : List ℕ → State → Prop)

/-- `Y` represents the continuation `cons₂ ns k`, where `P` = "represents `k`" -/
def Rep2 (P : Tm → Prop) (ns : List ℕ) (Y : Tm) : Prop :=
  ∀ v L, RepL v L → Fut1 (Y, [L]) fun B => ∃ X' L', P X' ∧ RepL (ns.headI :: v) L' ∧ B = (X', [L'])

def RepK : Cont → Tm → Prop
  | .halt, X => ∀ v L, RepL v L → Fut1 (X, [L]) (Q v)
  | .cons₁ g as k, X => ∀ v L, RepL v L → Fut1 (X, [L]) fun B =>
      ∃ Y A, Rep2 (RepK k) v Y ∧ RepL as A ∧ B = (cmp g, [Y, A])
  | .cons₂ ns k, Y => Rep2 (RepK k) ns Y
  | .comp f k, X => ∀ v L, RepL v L → Fut1 (X, [L]) fun B =>
      ∃ X' L', RepK k X' ∧ RepL v L' ∧ B = (cmp f, [X', L'])
  | .fix f k, X => ∀ L, Fut1 (X, [L]) fun B =>
      ∃ x g k', Le x TH ∧ Le g (cmp f) ∧ RepK k k' ∧ B = (TH, [x, g, k', L])

variable {Q} in
theorem RepK.le {k X Y} (h : Le X Y) (hY : RepK Q k Y) : RepK Q k X := by
  cases k with
  | halt => exact fun v L hL => .trans (h _) (hY v L hL)
  | cons₁ g as k => exact fun v L hL => .trans (h _) (hY v L hL)
  | cons₂ ns k => exact fun v L hL => .trans (h _) (hY v L hL)
  | comp f k => exact fun v L hL => .trans (h _) (hY v L hL)
  | fix f k => exact fun L => .trans (h _) (hY L)

/-- the simulation relation -/
def Tr : Cfg → State → Prop
  | .halt v, s => Q v s
  | .ret k v, s => ∃ X L, RepK Q k X ∧ RepL v L ∧ s = (X, [L])


theorem norm (c : Code) : ∀ k v X L, RepK Q k X → RepL v L → Fut (cmp c, [X, L]) (Tr Q (stepNormal c k v)) := by
  induction c with
  | zero' =>
    intro k v X L hX hL
    simp only [cmp, cZ, stepNormal]; skh
    exact halt ⟨_, _, hX, repL_cons (fun s => by skh) repN_zero hL, rfl⟩
  | succ =>
    intro k v X L hX hL
    simp only [cmp, cS, stepNormal]; skh
    refine halt ⟨_, _, hX, repL_cons (N := ?N1a) (V := ?V1a) ?e1 ?f1 ?g1, rfl⟩
    case e1 => intro s; skh
    · refine repN_succ (N := ?N1) ?h4 ?h5
      case h4 => intro s; skh
      exact rep_head hL (a := .K ⬝ .K ⬝ L) (b := .K ⬝ .K ⬝ L) (fun s => by skh) (fun s => by skh) fun s => by skh
    · exact repL_nil.le fun s => by skh
  | tail =>
    intro k v X L hX hL
    simp only [cmp, cT, stepNormal]; skh
    refine halt ⟨_, _, hX, ?_, rfl⟩
    exact rep_tail hL (a := .K ⬝ .K ⬝ L) (b := .K ⬝ (.K ⬝ I) ⬝ L) (fun s => by skh) (fun h t s => by skh) fun s => by skh
  | cons f g hf hg =>
    intro k v X L hX hL
    simp only [cmp, cC, stepNormal]; skh
    refine hf _ _ _ _ ?_ (hL.le fun s => by skh)
    intro v' L' hL'
    skh
    refine halt ⟨_, _, ?_, ?_, rfl⟩
    · intro v'' L'' hL''
      skh
      refine halt ⟨_, _, hX, repL_cons (N := ?N2a) (V := ?V2a) ?e2 ?f2 ?g2, rfl⟩
      case e2 => intro s; skh
      · exact rep_head hL' (a := .K ⬝ .K ⬝ L') (b := .K ⬝ .K ⬝ L') (fun s => by skh) (fun s => by skh) fun s => by skh
      · exact hL''.le fun s => by skh
    · exact hL.le fun s => by skh
  | comp f g hf hg =>
    intro k v X L hX hL
    simp only [cmp, cP, stepNormal]; skh
    refine hg _ _ _ _ ?_ (hL.le fun s => by skh)
    intro v' L' hL'
    skh
    exact halt ⟨_, _, hX, hL', rfl⟩
  | case f g hf hg =>
    intro k v X L hX hL
    have ht : ∀ {X}, (∀ s, Rn (X, s) (L, .K ⬝ .K ⬝ L :: .K ⬝ (.K ⬝ I) ⬝ L :: s)) → RepL v.tail X :=
      rep_tail hL (fun s => by skh) (fun h t s => by skh)
    simp only [cmp, cA, stepNormal]; skh
    refine head_use hL (fun s => by skh) (fun s => by skh) (fun h0 => ?_) fun n p h1 hp => ?_
    · rw [h0]
      skh
      exact hf _ _ _ _ (hX.le fun s => by skh) (ht fun s => by skh)
    · rw [h1]
      skh
      refine hg _ _ _ _ (hX.le fun s => by skh) (repL_cons (N := ?N3a) (V := ?V3a) ?e3 ?f3 ?g3)
      case e3 => intro s; skh
      · exact hp.le fun s => by skh
      · exact ht fun s => by skh
  | fix f hf =>
    intro k v X L hX hL
    simp only [cmp, cF, stepNormal]; skh
    refine hf _ _ _ _ ?_ (hL.le fun s => by skh)
    intro L'
    skh
    exact halt ⟨_, _, _, .rfl, .rfl, hX, rfl⟩

/-- one round of the continuation `fix` -/
theorem fix_ok (f : Code) {k v x g k' L} {P : State → Prop} (hx : Le x TH) (hg : Le g (cmp f)) (hk : RepK Q k k')
    (hL : RepL v L) (h0 : v.headI = 0 → ∀ L', RepL v.tail L' → Fut (k', [L']) P)
    (h1 : v.headI ≠ 0 → ∀ X L', RepK Q (.fix f k) X → RepL v.tail L' → Fut (cmp f, [X, L']) P) :
    Fut (TH, [x, g, k', L]) P := by
  unfold TH; skh
  refine head_use hL (fun s => by skh) (fun s => by skh) (fun h => ?_) fun n p h hp => ?_
  · skh
    refine h0 h _ (rep_tail hL (a := .K ⬝ .K ⬝ L) (b := .K ⬝ (.K ⬝ I) ⬝ L) ?_ ?_ ?_)
    · exact fun s => by skh
    · exact fun h t s => by skh
    · exact fun s => by skh
  · skh
    refine .trans (hg _) (h1 (by omega) _ _ ?_ ?_)
    · intro L'
      skh
      refine .trans (hx _) (halt ⟨_, _, _, ?_, ?_, ?_, rfl⟩)
      · exact fun s => r_trans (by skh) (hx s)
      · exact fun s => r_trans (by skh) (hg s)
      · exact hk.le fun s => by skh
    · refine rep_tail hL (a := .K ⬝ .K ⬝ L) (b := .K ⬝ (.K ⬝ I) ⬝ L) ?_ ?_ ?_
      · exact fun s => by skh
      · exact fun h t s => by skh
      · exact fun s => by skh

theorem ret (k : Cont) : ∀ v X L, RepK Q k X → RepL v L → Fut1 (X, [L]) (Tr Q (stepRet k v)) := by
  induction k with
  | halt => exact fun v X L hX hL => hX v L hL
  | cons₁ g as k ih =>
    intro v X L hX hL
    refine (hX v L hL).andThen ?_
    rintro _ ⟨Y, A, hY, hA, rfl⟩
    exact norm Q g (.cons₂ v k) as Y A hY hA
  | cons₂ ns k ih =>
    intro v X L hX hL
    refine (hX v L hL).andThen ?_
    rintro _ ⟨Y, A, hY, hA, rfl⟩
    exact (ih _ Y A hY hA).fut
  | comp f k ih =>
    intro v X L hX hL
    refine (hX v L hL).andThen ?_
    rintro _ ⟨Y, A, hY, hA, rfl⟩
    exact norm Q f k v Y A hY hA
  | fix f k ih =>
    intro v X L hX hL
    refine (hX L).andThen ?_
    rintro _ ⟨x, g, k', hx, hg, hk, rfl⟩
    refine fix_ok Q f hx hg hk hL (fun h L' hL' => ?_) fun h X' L' hX' hL' => ?_
    · rw [stepRet, ite_eq_left h]; exact (ih _ _ _ hk hL').fut
    · rw [stepRet, ite_eq_right h]; exact norm Q f _ _ _ _ hX' hL'

theorem respects (hQ : ∀ v s, Q v s → nu s = none) : Respects step nu (Tr Q) := by
  intro a s h
  cases a with
  | halt v => exact hQ v s h
  | ret k v =>
    obtain ⟨X, L, hX, hL, rfl⟩ := h
    obtain ⟨B, h1, h2⟩ := ret Q k v X L hX hL
    exact ⟨B, h2, h1⟩


theorem cmp_run {Q : List ℕ → State → Prop} (hQ : ∀ v s, Q v s → nu s = none) (c : Code) {v X L w} (hX : RepK Q .halt X)
    (hL : RepL v L) (h : w ∈ c.eval v) : Fut (cmp c, [X, L]) (Q w) := by
  obtain ⟨B, h1, h2⟩ := norm Q c .halt v X L hX hL
  have h3 : Cfg.halt w ∈ eval step (stepNormal c .halt v) := by
    rw [stepNormal_eval]; exact Part.mem_map _ h
  obtain ⟨b, h5, h4⟩ := tr_eval (respects Q hQ) h2 h3
  exact ⟨b, h1.trans (mem_eval.1 h4).1, h5⟩
end H0.KT
