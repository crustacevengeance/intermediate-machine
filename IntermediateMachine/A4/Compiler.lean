import IntermediateMachine.A3.Main
/-! The compiler of `A3/Compiler.lean` once more, with a precise final state: a computation that ends does so in the state `(K, [])`.
The compiled terms `A3.cmp c` and the lemmas on numbers and lists are those of A3; the simulation proof is the same. -/
namespace A3.Final
open StateTransition Relation Turing.ToPartrec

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

theorem norm (c : Code) : ∀ k v X L, RepK k X → RepL v L → Fut (cmp c, [X, L]) (Tr (stepNormal c k v)) := by
  induction c with
  | zero' =>
    intro k v X L hX hL
    simp only [cmp, cZ, stepNormal]; sk
    exact halt ⟨_, _, hX, repL_cons (fun s => by sk) repN_zero hL, rfl⟩
  | succ =>
    intro k v X L hX hL
    simp only [cmp, cS, stepNormal]; sk
    refine halt ⟨_, _, hX, repL_cons (N := ?N1a) (V := ?V1a) ?e1 ?f1 ?g1, rfl⟩
    case e1 => intro s; sk
    · refine repN_succ (N := ?N1) ?h4 ?h5
      case h4 => intro s; sk
      exact rep_head hL (a := .K ⬝ .K ⬝ L) (b := .K ⬝ .K ⬝ L) (fun s => by sk) (fun s => by sk) fun s => by sk
    · exact repL_nil.le fun s => by sk
  | tail =>
    intro k v X L hX hL
    simp only [cmp, cT, stepNormal]; sk
    refine halt ⟨_, _, hX, ?_, rfl⟩
    exact rep_tail hL (a := .K ⬝ .K ⬝ L) (b := .K ⬝ (.K ⬝ I) ⬝ L) (fun s => by sk) (fun h t s => by sk) fun s => by sk
  | cons f g hf hg =>
    intro k v X L hX hL
    simp only [cmp, cC, stepNormal]; sk
    refine hf _ _ _ _ ?_ (hL.le fun s => by sk)
    intro v' L' hL'
    sk
    refine halt ⟨_, _, ?_, ?_, rfl⟩
    · intro v'' L'' hL''
      sk
      refine halt ⟨_, _, hX, repL_cons (N := ?N2a) (V := ?V2a) ?e2 ?f2 ?g2, rfl⟩
      case e2 => intro s; sk
      · exact rep_head hL' (a := .K ⬝ .K ⬝ L') (b := .K ⬝ .K ⬝ L') (fun s => by sk) (fun s => by sk) fun s => by sk
      · exact hL''.le fun s => by sk
    · exact hL.le fun s => by sk
  | comp f g hf hg =>
    intro k v X L hX hL
    simp only [cmp, cP, stepNormal]; sk
    refine hg _ _ _ _ ?_ (hL.le fun s => by sk)
    intro v' L' hL'
    sk
    exact halt ⟨_, _, hX, hL', rfl⟩
  | case f g hf hg =>
    intro k v X L hX hL
    have ht : ∀ {X}, (∀ s, R (X, s) (L, .K ⬝ .K ⬝ L :: .K ⬝ (.K ⬝ I) ⬝ L :: s)) → RepL v.tail X :=
      rep_tail hL (fun s => by sk) (fun h t s => by sk)
    simp only [cmp, cA, stepNormal]; sk
    refine head_use hL (fun s => by sk) (fun s => by sk) (fun h0 => ?_) fun n p h1 hp => ?_
    · rw [h0]
      sk
      exact hf _ _ _ _ (hX.le fun s => by sk) (ht fun s => by sk)
    · rw [h1]
      sk
      refine hg _ _ _ _ (hX.le fun s => by sk) (repL_cons (N := ?N3a) (V := ?V3a) ?e3 ?f3 ?g3)
      case e3 => intro s; sk
      · exact hp.le fun s => by sk
      · exact ht fun s => by sk
  | fix f hf =>
    intro k v X L hX hL
    simp only [cmp, cF, stepNormal]; sk
    refine hf _ _ _ _ ?_ (hL.le fun s => by sk)
    intro L'
    sk
    exact halt ⟨_, _, _, .rfl, .rfl, hX, rfl⟩

/-- one round of the continuation `fix` -/
theorem fix_ok (f : Code) {k v x g k' L} {P : State → Prop} (hx : Le x TH) (hg : Le g (cmp f)) (hk : RepK k k')
    (hL : RepL v L) (h0 : v.headI = 0 → ∀ L', RepL v.tail L' → Fut (k', [L']) P)
    (h1 : v.headI ≠ 0 → ∀ X L', RepK (.fix f k) X → RepL v.tail L' → Fut (cmp f, [X, L']) P) :
    Fut (TH, [x, g, k', L]) P := by
  unfold TH; sk
  refine head_use hL (fun s => by sk) (fun s => by sk) (fun h => ?_) fun n p h hp => ?_
  · sk
    refine h0 h _ (rep_tail hL (a := .K ⬝ .K ⬝ L) (b := .K ⬝ (.K ⬝ I) ⬝ L) ?_ ?_ ?_)
    · exact fun s => by sk
    · exact fun h t s => by sk
    · exact fun s => by sk
  · sk
    refine .trans (hg _) (h1 (by omega) _ _ ?_ ?_)
    · intro L'
      sk
      refine .trans (hx _) (halt ⟨_, _, _, ?_, ?_, ?_, rfl⟩)
      · exact fun s => r_trans (by sk) (hx s)
      · exact fun s => r_trans (by sk) (hg s)
      · exact hk.le fun s => by sk
    · refine rep_tail hL (a := .K ⬝ .K ⬝ L) (b := .K ⬝ (.K ⬝ I) ⬝ L) ?_ ?_ ?_
      · exact fun s => by sk
      · exact fun h t s => by sk
      · exact fun s => by sk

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
  | halt v => exact (show s = (.K, []) from h) ▸ rfl
  | ret k v =>
    obtain ⟨X, L, hX, hL, rfl⟩ := h
    obtain ⟨B, h1, h2⟩ := ret k v X L hX hL
    exact ⟨B, h2, h1⟩

theorem repK_halt : RepK .halt (.K ⬝ .K) := fun L => by
  sk
  exact halt rfl

/-- The compiled term reaches `(K, [])` iff the code is defined, and otherwise it runs forever. -/
theorem cmp_dom (c : Code) {v L} (hL : RepL v L) :
    ((eval nu (cmp c, [.K ⬝ .K, L])).Dom ↔ (c.eval v).Dom) ∧
    ((c.eval v).Dom → R (cmp c, [.K ⬝ .K, L]) (.K, [])) := by
  obtain ⟨B, h1, h2⟩ := norm c .halt v _ L repK_halt hL
  have key : (eval nu (cmp c, [.K ⬝ .K, L])).Dom ↔ (c.eval v).Dom := by
    rw [reaches_eval h1, tr_eval_dom respects h2, stepNormal_eval]
    rfl
  refine ⟨key, fun h => ?_⟩
  rw [← key, reaches_eval h1, tr_eval_dom respects h2] at h
  obtain ⟨b, hb⟩ := Part.dom_iff_mem.1 h
  obtain ⟨b2, h3, h4⟩ := tr_eval respects h2 hb
  have h5 := (mem_eval.1 hb).2
  cases b with
  | halt v => exact (show b2 = (.K, []) from h3) ▸ h1.trans (mem_eval.1 h4).1
  | ret k v => simp [step] at h5
end A3.Final
