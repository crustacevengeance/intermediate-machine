import IntermediateMachine.H0.Numbers
/-! Compilation of Mathlib's `Turing.ToPartrec.Code` (functions on lists of numbers) into S/K terms, in continuation-passing
style. Step by step simulation of `ToPartrec.step`. -/
namespace H0
open StateTransition Relation Turing.ToPartrec

def cmp : Code → Tm
  | .zero' => cZ
  | .succ => cS
  | .tail => cT
  | .cons f g => cC (cmp f) (cmp g)
  | .comp f g => cP (cmp f) (cmp g)
  | .case f g => cA (cmp f) (cmp g)
  | .fix f => cF (cmp f)

/-- `Y` represents the continuation `cons₂ ns k`, where `P` = "represents `k`" -/
def Rep2 (P : Tm → Prop) (ns : List ℕ) (Y : Tm) : Prop :=
  ∀ v L, RepL v L → Fut1 (Y, [L]) fun B => ∃ X' L', P X' ∧ RepL (ns.headI :: v) L' ∧ B = (X', [L'])

def RepK : Cont → Tm → Prop
  | .halt, X => ∀ L, Fut1 (X, [L]) fun B => B = (.K, [])
  | .cons₁ g as k, X => ∀ v L, RepL v L → Fut1 (X, [L]) fun B =>
      ∃ Y A, Rep2 (RepK k) v Y ∧ RepL as A ∧ B = (cmp g, [Y, A])
  | .cons₂ ns k, Y => Rep2 (RepK k) ns Y
  | .comp f k, X => ∀ v L, RepL v L → Fut1 (X, [L]) fun B =>
      ∃ X' L', RepK k X' ∧ RepL v L' ∧ B = (cmp f, [X', L'])
  | .fix f k, X => ∀ L, Fut1 (X, [L]) fun B =>
      ∃ x g k', Le x TH ∧ Le g (cmp f) ∧ RepK k k' ∧ B = (TH, [x, g, k', L])

theorem RepK.le {k X Y} (h : Le X Y) (hY : RepK k Y) : RepK k X := by
  cases k with
  | halt => exact fun L => .trans (h _) (hY L)
  | cons₁ g as k => exact fun v L hL => .trans (h _) (hY v L hL)
  | cons₂ ns k => exact fun v L hL => .trans (h _) (hY v L hL)
  | comp f k => exact fun v L hL => .trans (h _) (hY v L hL)
  | fix f k => exact fun L => .trans (h _) (hY L)

/-- the simulation relation -/
def Tr : Cfg → State → Prop
  | .halt _, s => s = (.K, [])
  | .ret k v, s => ∃ X L, RepK k X ∧ RepL v L ∧ s = (X, [L])

theorem Le.rfl {X} : Le X X := fun _ => r_refl

/-- test: is the head of the list 0? -/
theorem head_use {v V a b c d s P} (hV : RepL v V) (ha : Le a .K) (hb : Le b .K)
    (h0 : v.headI = 0 → Fut (c, s) P) (h1 : ∀ n p, v.headI = n + 1 → RepN n p → Fut (d, p :: s) P) :
    Fut (V, a :: b :: c :: d :: s) P := by
  cases v with
  | nil => exact .trans (hV _ _ _) (.trans (ha _) (f_K (h0 rfl)))
  | cons n v =>
    refine hV.use fun H T hH _ => .trans (hb _) (f_K ?_)
    cases n with
    | zero => exact .trans (hH _ _ _) (h0 rfl)
    | succ n => exact hH.use fun p hp => h1 n p rfl hp

theorem norm (c : Code) : ∀ k v X L, RepK k X → RepL v L → Fut (cmp c, [X, L]) (Tr (stepNormal c k v)) := by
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
theorem fix_ok (f : Code) {k v x g k' L} {P : State → Prop} (hx : Le x TH) (hg : Le g (cmp f)) (hk : RepK k k')
    (hL : RepL v L) (h0 : v.headI = 0 → ∀ L', RepL v.tail L' → Fut (k', [L']) P)
    (h1 : v.headI ≠ 0 → ∀ X L', RepK (.fix f k) X → RepL v.tail L' → Fut (cmp f, [X, L']) P) :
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

theorem ret (k : Cont) : ∀ v X L, RepK k X → RepL v L → Fut1 (X, [L]) (Tr (stepRet k v)) := by
  induction k with
  | halt => exact fun v X L hX hL => hX L
  | cons₁ g as k ih =>
    intro v X L hX hL
    refine (hX v L hL).andThen ?_
    rintro _ ⟨Y, A, hY, hA, rfl⟩
    exact norm g (.cons₂ v k) as Y A hY hA
  | cons₂ ns k ih =>
    intro v X L hX hL
    refine (hX v L hL).andThen ?_
    rintro _ ⟨Y, A, hY, hA, rfl⟩
    exact (ih _ Y A hY hA).fut
  | comp f k ih =>
    intro v X L hX hL
    refine (hX v L hL).andThen ?_
    rintro _ ⟨Y, A, hY, hA, rfl⟩
    exact norm f k v Y A hY hA
  | fix f k ih =>
    intro v X L hX hL
    refine (hX L).andThen ?_
    rintro _ ⟨x, g, k', hx, hg, hk, rfl⟩
    refine fix_ok f hx hg hk hL (fun h L' hL' => ?_) fun h X' L' hX' hL' => ?_
    · rw [stepRet, ite_eq_left h]; exact (ih _ _ _ hk hL').fut
    · rw [stepRet, ite_eq_right h]; exact norm f _ _ _ _ hX' hL'

theorem respects : Respects step nu Tr := by
  intro a s h
  cases a with
  | halt v => obtain rfl : s = _ := h; rfl
  | ret k v =>
    obtain ⟨X, L, hX, hL, rfl⟩ := h
    obtain ⟨B, h1, h2⟩ := ret k v X L hX hL
    exact ⟨B, h2, h1⟩

theorem repK_halt : RepK .halt (.K ⬝ .K) := fun L => by
  skh
  exact halt rfl

/-- The compiled term reaches the final state `(K, [])` iff the code is defined; if not, it runs for ever. -/
theorem cmp_dom (c : Code) {v L} (hL : RepL v L) :
    (eval nu (cmp c, [.K ⬝ .K, L])).Dom ↔ (c.eval v).Dom := by
  obtain ⟨B, h1, h2⟩ := norm c .halt v _ L repK_halt hL
  rw [reaches_eval h1, tr_eval_dom respects h2, stepNormal_eval]
  rfl
theorem cmp_final (c : Code) {v L} (hL : RepL v L) (h : (c.eval v).Dom) : Rn (cmp c, [.K ⬝ .K, L]) (.K, []) := by
  obtain ⟨B, h1, h2⟩ := norm c .halt v _ L repK_halt hL
  have h3 : (Cfg.halt ((c.eval v).get h)) ∈ eval step (stepNormal c .halt v) := by
    rw [stepNormal_eval]; exact Part.mem_map _ (Part.get_mem h)
  obtain ⟨b, rfl, h4⟩ := tr_eval respects h2 h3
  exact h1.trans (mem_eval.1 h4).1
end H0
