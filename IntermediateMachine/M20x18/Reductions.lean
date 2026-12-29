import IntermediateMachine.M20x18.Sorting
/-! THE WEAK MACHINE, part 4: from the abstract runs to the 20 x 18 table `F`; the two reductions. -/
namespace M22x18
open D Relation IntermediateMachine Mach
open M20x18 (F Statement20x18)
namespace Fb

/-! ### one step on a periodic background, in general -/
section gen
variable {a b : ℕ} (u v : List (Fin (b + 1))) (M : TM a b)
def itP (n : ℕ) (c : Cfg a b) : Cfg a b := (fun c => (stepP u v M c).getD c)^[n] c
theorem itP_succ (n c) : itP u v M (n + 1) c = (stepP u v M (itP u v M n c)).getD (itP u v M n c) := Function.iterate_succ_apply' _ _ _
theorem halts_step {c d : Cfg a b} (h : stepP u v M c = some d) : HaltsP u v M c ↔ HaltsP u v M d := by
  constructor
  · rintro ⟨n, hn⟩
    cases hn with
    | stop e => rw [h] at e; cases e
    | next e h' => rw [h] at e; cases e; exact ⟨_, h'⟩
  · rintro ⟨n, hn⟩; exact ⟨n + 1, .next h hn⟩
theorem halts_itP (n c) : HaltsP u v M (itP u v M n c) ↔ HaltsP u v M c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [itP_succ, ← ih]
    cases h : stepP u v M (itP u v M n c) with
    | none => rfl
    | some d => exact (halts_step u v M h).symm
theorem pop_prim (u : List (Fin (b + 1))) : Primrec (pop u) := by
  have h : Primrec fun L : List (Fin (b + 1)) => (bif L.isEmpty then (u.headD 0, u.tail) else (L.headD 0, L.tail) : Fin (b + 1) × List (Fin (b + 1))) :=
    Primrec.cond ((Primrec.eq.decide.comp Primrec.list_length (Primrec.const 0)).of_eq fun L => by cases L <;> simp)
      (Primrec.const _) (Primrec.pair ((Primrec.option_getD.comp Primrec.list_head? (Primrec.const 0)).of_eq fun L => by cases L <;> rfl) Primrec.list_tail)
  exact h.of_eq fun L => by cases L <;> rfl
theorem stepP_prim : Primrec (stepP u v M) := by
  let g : Cfg a b × (Fin (b + 1) × Bool × Fin a) → Cfg a b := fun z =>
    bif z.2.2.1 then (z.2.2.2, z.2.1 :: z.1.2.1, (pop v z.1.2.2.2).1, (pop v z.1.2.2.2).2)
    else (z.2.2.2, (pop u z.1.2.1).2, (pop u z.1.2.1).1, z.2.1 :: z.1.2.2.2)
  have pL : Primrec fun z : Cfg a b × (Fin (b + 1) × Bool × Fin a) => z.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have pR : Primrec fun z : Cfg a b × (Fin (b + 1) × Bool × Fin a) => z.1.2.2.2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have py : Primrec fun z : Cfg a b × (Fin (b + 1) × Bool × Fin a) => z.2.1 := Primrec.fst.comp Primrec.snd
  have pr : Primrec fun z : Cfg a b × (Fin (b + 1) × Bool × Fin a) => z.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have pq : Primrec fun z : Cfg a b × (Fin (b + 1) × Bool × Fin a) => z.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have h1 := (pop_prim v).comp pR
  have h2 := (pop_prim u).comp pL
  have hg : Primrec g := Primrec.cond pr
    (pq.pair ((Primrec.list_cons.comp py pL).pair ((Primrec.fst.comp h1).pair (Primrec.snd.comp h1))))
    (pq.pair ((Primrec.snd.comp h2).pair ((Primrec.fst.comp h2).pair (Primrec.list_cons.comp py pR))))
  have hM : Primrec fun c : Cfg a b => M c.1 c.2.2.1 :=
    (Primrec.dom_finite fun z : Fin a × Fin (b + 1) => M z.1 z.2).comp (Primrec.fst.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  refine (Primrec.option_map hM (hg.comp (Primrec.fst.pair Primrec.snd)).to₂).of_eq fun c => ?_
  unfold stepP
  rcases M c.1 c.2.2.1 with _ | ⟨y, _ | _, q⟩ <;> rfl
end gen

/-! ### the table `F` is `Wt` -/
def em (q : Fin 20) : Fin 22 := if q = 19 then 21 else q.castLE (by decide)
theorem tableF : ∀ (q : Fin 20) (s : Fin 18), Wt (em q) s = (F q s).map fun z => (z.1, z.2.1, em z.2.2) := by decide +kernel
/-- the left background -/
def ug : List (Fin 18) := [0, 6]
local notation "sF" => stepP ug [] F
local notation "iF" => itP ug [] F
local notation "HF" => HaltsP ug [] F
def vw (c : Cfg 20 17) : WC := (em c.1, app c.2.1, strip (c.2.2.1 :: c.2.2.2))

theorem app_pop (L) : app L 0 = (pop ug L).1 ∧ tl (app L) = app (pop ug L).2 := by
  cases L with
  | cons => exact ⟨rfl, rfl⟩
  | nil => refine ⟨rfl, ?_⟩
           show tl bk = cons 6 bk
           conv_lhs => rw [bk_eq]
           rfl
theorem pop_nil (R : List (Fin 18)) : push (pop [] R).1 (strip (pop [] R).2) = strip R := by cases R <;> rfl
theorem vw_step (c) : (sF c).map vw = dw (vw c) := by
  obtain ⟨q, L, s, R⟩ := c
  simp only [stepP, dw, vw, strip, push_head, push_tail, tableF]
  rcases F q s with _ | ⟨y, _ | _, q'⟩
  · rfl
  · simp only [Option.map_some, vw, strip, app_pop]
  · simp only [Option.map_some, vw, strip, pop_nil, app]
theorem vw_halts (c) : HF c ↔ HW (vw c) := by
  constructor
  · rintro ⟨n, h⟩
    induction h with
    | @stop c e => have := vw_step c; rw [e] at this; exact HW_stop this.symm
    | @next n c d e _ ih => have := vw_step c; rw [e] at this; exact (HW_step this.symm).2 ih
  · rintro ⟨n, h⟩
    generalize hx : vw c = x at h
    induction h generalizing c with
    | @stop x e =>
      subst hx
      refine ⟨0, .stop ?_⟩
      have := vw_step c
      cases h : sF c with
      | none => rfl
      | some => rw [h, e] at this; cases this
    | @next n x y e _ ih =>
      subst hx
      have := vw_step c
      cases h : sF c with
      | none => rw [h, e] at this; cases this
      | some d => rw [h, e] at this; exact (halts_step ug [] F h).2 (ih d (Option.some.inj this))
theorem vw_run {c x} (h : RW (vw c) x) : ∃ n, vw (iF n c) = x := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ h ih =>
    obtain ⟨n, hn⟩ := ih
    have := vw_step (iF n c)
    rw [hn, h] at this
    cases hs : sF (iF n c) with
    | none => rw [hs] at this; cases this
    | some d => rw [hs] at this; exact ⟨n + 1, by rw [itP_succ, hs]; exact Option.some.inj this⟩

theorem vw_tri (c) : BW (vw c) := by
  obtain ⟨q, L, s, R⟩ := c
  have e : ∀ L, app (L ++ [0, 6]) = app L := by
    intro L
    induction L with
    | nil => exact bk_eq.symm
    | cons s L ih => simp only [List.cons_append, app, ih]
  have n : ∀ L : List (Fin 18), nrm (strip L ++ [0, 6]) ∧ nrm (L ++ [0, 6]) := by
    have : ∀ L : List (Fin 18), nrm (L ++ [0, 6]) := by
      intro L
      induction L with
      | nil => rfl
      | cons s L ih =>
        have h := ih.push s
        by_cases h0 : s = 0
        · subst h0; rwa [push0 (by simp)] at h
        · rwa [push_ne h0] at h
    exact fun L => ⟨this _, this _⟩
  have w : ∀ L R, wl (L ++ [0, 6]) R := by
    intro L R
    induction L with
    | nil => rfl
    | cons s L ih => exact wl_cons s R (by simp) ih
  have hq : em q ≠ 19 ∧ em q ≠ 20 := by revert q; decide
  have := triT (Rt (em q) (L ++ [0, 6]) (strip (s :: R))) ⟨w _ _, trivial, hq⟩ (c4nD (n L).2 (nrm_strip _))
  simpa only [wv, e, vw] using this

/-! ### canonical starts -/
def bgl (m : ℕ) : List (Fin 18) := (fun l => 0 :: 6 :: l)^[m] []
theorem app_bgl (X m) : app (X ++ bgl m) = app X := by
  induction X with
  | nil =>
    induction m with
    | zero => rfl
    | succ m ih =>
      have : bgl (m + 1) = 0 :: 6 :: bgl m := Function.iterate_succ_apply' _ _ _
      rw [List.nil_append, this]
      show cons 0 (cons 6 (app (bgl m))) = bk
      rw [show app (bgl m) = bk from ih, ← bk_eq]
  | cons s X ih => simp only [List.cons_append, app, ih]
theorem app_bk : ∀ L, app L = bk → ∃ m, L = bgl m
  | [], _ => ⟨0, rfl⟩
  | [a], h => by have := congrFun h 1; exact absurd this (by show (0 : Fin 18) ≠ 6; decide)
  | a :: b :: L, h => by
    have h0 : a = 0 := congrFun h 0
    have h1 : b = 6 := congrFun h 1
    subst h0 h1
    rw [bk_eq] at h
    have h2 := congrArg tl (congrArg tl h)
    obtain ⟨m, rfl⟩ := app_bk L h2
    exact ⟨m + 1, (Function.iterate_succ_apply' (fun l : List (Fin 18) => 0 :: 6 :: l) m []).symm⟩
theorem app_inj : ∀ X L, (∀ s ∈ X, s ≠ 0) → app L = app X → ∃ m, L = X ++ bgl m
  | [], L, _, h => app_bk L h
  | s :: X, [], hX, h => absurd (congrFun h 0).symm (hX s (by simp))
  | s :: X, l :: L, hX, h => by
    have h0 : l = s := congrFun h 0
    obtain ⟨m, rfl⟩ := app_inj X L (fun t ht => hX t (by simp [ht])) (congrArg tl h)
    exact ⟨m, by rw [h0]; rfl⟩

/-- canonical start, with `2m` cells of the background and `p` blanks written explicitly -/
def departF (ρ : List Bool) (k J m p : ℕ) : Cfg 20 17 :=
  (9, 11 :: (ρ.map (fun x => bif x then 9 else 6) ++ bgl m), 1, List.replicate k 1 ++ (List.replicate J 12 ++ List.replicate p 0))
theorem reg_nz (ρ : List Bool) : ∀ s ∈ (11 : Fin 18) :: ρ.map (fun x => bif x then (9 : Fin 18) else 6), s ≠ 0 := by
  intro s hs
  simp only [List.mem_cons, List.mem_map] at hs
  rcases hs with rfl | ⟨_ | _, _, rfl⟩ <;> decide
theorem dro_nz (k J : ℕ) : ∀ s ∈ (1 : Fin 18) :: (List.replicate k 1 ++ List.replicate J 12), s ≠ 0 := by
  intro s hs
  simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hs
  rcases hs with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
theorem vw_departF (ρ k J m p) : vw (departF ρ k J m p) = wv (Ovf ρ (k + 1) J 0) := by
  have e1 := app_bgl (11 :: ρ.map (fun x => bif x then (9 : Fin 18) else 6)) m
  have e2 := strip_app _ (dro_nz k J) p
  simp only [List.cons_append, List.append_assoc] at e1 e2
  simp only [vw, departF, wv, Ovf, rul_zero, e1, e2, List.replicate_succ, List.cons_append]
  rfl
theorem depart_of {c ρ k J} (h : vw c = wv (Ovf ρ (k + 1) J 0)) : ∃ m p, c = departF ρ k J m p := by
  obtain ⟨q, L, s, R⟩ := c
  simp only [vw, wv, Ovf, rul_zero, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hq : q = 9 := by revert h1; revert q; decide
  obtain ⟨m, rfl⟩ := app_inj _ _ (reg_nz ρ) h2
  obtain ⟨p, hp⟩ := strip_eq (s :: R)
  rw [h3, List.replicate_succ] at hp
  simp only [List.cons_append, List.append_assoc, List.cons.injEq] at hp
  exact ⟨m, p, by rw [hq, hp.1, hp.2]; rfl⟩

theorem suitF {ρ k J m p} (hρ : true ∈ ρ) : HF (departF ρ k J m p) ↔ A (k + 1, ρ.findIdx id) := by
  rw [vw_halts, vw_departF]; exact suitW (by omega) ρ hρ

/-- loop of period 2, read on the configuration -/
def boF (z : Fin 20 × Fin 18 × Fin 18 × Fin 18) : Bool := decide (Bo (em z.1, [z.2.1], z.2.2.1, [z.2.2.2]))
def boC (c : Cfg 20 17) : Bool := boF (c.1, c.2.1.headD 0, c.2.2.1, c.2.2.2.headD 0)
theorem boC_iff (c) : boC c = true ↔ BoW (vw c) := by
  obtain ⟨q, L, s, R⟩ := c
  have h1 : L.headD 0 = hd L := by cases L <;> rfl
  have h2 : R.headD 0 = hd R := by cases R <;> rfl
  show decide (Bo (em q, [L.headD 0], s, [R.headD 0])) = true ↔ _
  rw [decide_eq_true_iff, h1, h2]
  simp only [BoW, vw, Bo, hd_cons, strip, push_head, push_tail, strip_head, app_hd]

theorem trieF (c) : ∃ n, sF (iF n c) = none ∨ boC (iF n c) = true ∨ ∃ ρ k J m p, true ∈ ρ ∧ iF n c = departF ρ k J m p := by
  obtain ⟨e, h1, h2⟩ := vw_tri c
  obtain ⟨n, rfl⟩ := vw_run h1
  refine ⟨n, ?_⟩
  rcases h2 with h | h | ⟨ρ, k, J, hρ, h⟩
  · left
    have := vw_step (iF n c)
    rw [h] at this
    cases hs : sF (iF n c) with
    | none => rfl
    | some => rw [hs] at this; cases this
  · exact .inr (.inl ((boC_iff _).2 h))
  · obtain ⟨m, p, h⟩ := depart_of h
    exact .inr (.inr ⟨ρ, k, J, m, p, hρ, h⟩)

/-! ### the two reductions -/
theorem rep_prim (s : Fin 18) : Primrec fun m : ℕ => List.replicate m s :=
  (Primrec.list_map Primrec.list_range (Primrec.const s).to₂).of_eq fun m => by simp
theorem bgl_prim : Primrec bgl :=
  Primrec.nat_iterate Primrec.id (Primrec.const []) (Primrec.list_cons.comp (Primrec.const 0) (Primrec.list_cons.comp (Primrec.const 6) Primrec.snd)).to₂
theorem departF_prim : Primrec fun e : List Bool × ℕ × ℕ × ℕ × ℕ => departF e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2 := by
  have a2 : Primrec fun e : List Bool × ℕ × ℕ × ℕ × ℕ => e.2 := Primrec.snd
  have a3 : Primrec fun e : List Bool × ℕ × ℕ × ℕ × ℕ => e.2.2 := Primrec.snd.comp a2
  have a4 : Primrec fun e : List Bool × ℕ × ℕ × ℕ × ℕ => e.2.2.2 := Primrec.snd.comp a3
  exact (Primrec.const _).pair ((Primrec.list_cons.comp (Primrec.const _) (Primrec.list_append.comp
      (Primrec.list_map Primrec.fst (Primrec.cond Primrec.snd (Primrec.const _) (Primrec.const _)).to₂)
      (bgl_prim.comp (Primrec.fst.comp a4)))).pair ((Primrec.const _).pair
      (Primrec.list_append.comp ((rep_prim 1).comp (Primrec.fst.comp a2))
        (Primrec.list_append.comp ((rep_prim 12).comp (Primrec.fst.comp a3)) ((rep_prim 0).comp (Primrec.snd.comp a4))))))

theorem A_leF : (· ∈ ASet) ≤₀ HF := by
  let g : ℕ → Cfg 20 17 := fun x => departF (List.replicate x.unpair.2 false ++ [true]) (x.unpair.1 - 1) 0 0 0
  have hg : Primrec g := by
    have rb : Primrec fun m : ℕ => List.replicate m false ++ [true] := Primrec.list_append.comp
      ((Primrec.list_map Primrec.list_range (Primrec.const false).to₂).of_eq fun m => by simp) (Primrec.const _)
    exact departF_prim.comp ((rb.comp (Primrec.snd.comp Primrec.unpair)).pair
      ((Primrec.nat_sub.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 1)).pair (Primrec.const (0, 0, 0))))
  refine ⟨g, hg.to_comp, fun x => ?_⟩
  have hd : (List.replicate x.unpair.2 false ++ [true]).findIdx id = x.unpair.2 := by
    generalize x.unpair.2 = m
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ, List.cons_append, List.findIdx_cons, ih]; rfl
  rw [suitF (by simp), hd]
  show A (x.unpair.1, x.unpair.2) ↔ _
  rcases Nat.eq_zero_or_pos x.unpair.1 with h | h
  · rw [h]; exact ⟨fun a => by have := a.1; simp at this, fun a => by have := a.1; simp at this⟩
  · rw [Nat.sub_add_cancel h]

abbrev TF := ℕ × List Bool × ℕ × ℕ × ℕ × ℕ
def dtF (n : ℕ) : TF := ((Encodable.decode n : Option TF)).getD (0, [], 0, 0, 0, 0)

theorem halts_leF {x0 x1 : ℕ} (hx0 : x0 ∉ ASet) (hx1 : x1 ∈ ASet) : HF ≤₀ (· ∈ ASet) := by
  have pit : Primrec fun z : Cfg 20 17 × ℕ => iF z.2 z.1 :=
    Primrec.nat_iterate Primrec.snd Primrec.fst ((Primrec.option_getD.comp ((stepP_prim ug [] F).comp Primrec.snd) Primrec.snd).to₂)
  let fin : Cfg 20 17 × TF → Bool := fun z => !(sF (iF z.2.1 z.1)).isSome
  let bou : Cfg 20 17 × TF → Bool := fun z => boC (iF z.2.1 z.1)
  let can : Cfg 20 17 × TF → Bool := fun z => z.2.2.1.any id &&
    decide (iF z.2.1 z.1 = departF z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2)
  let stp : Cfg 20 17 × TF → Bool := fun z => fin z || (bou z || can z)
  let ans : Cfg 20 17 × TF → ℕ := fun z => bif fin z then x1 else bif bou z then x0 else Nat.pair (z.2.2.2.1 + 1) (z.2.2.1.findIdx id)
  have b1 : Primrec fun z : Cfg 20 17 × TF => iF z.2.1 z.1 := pit.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))
  have b2 : Primrec fun z : Cfg 20 17 × TF => z.2.2 := Primrec.snd.comp Primrec.snd
  have b3 : Primrec fun z : Cfg 20 17 × TF => z.2.2.1 := Primrec.fst.comp b2
  have hh : Primrec fun L : List (Fin 18) => L.headD 0 :=
    (Primrec.option_getD.comp Primrec.list_head? (Primrec.const 0)).of_eq fun L => by cases L <;> rfl
  have pbo : Primrec boC := (Primrec.dom_finite boF).comp (Primrec.fst.pair ((hh.comp (Primrec.fst.comp Primrec.snd)).pair
    ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair (hh.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))
  have pfin : Primrec fin := Primrec.not.comp (Primrec.option_isSome.comp ((stepP_prim ug [] F).comp b1))
  have pbou : Primrec bou := pbo.comp b1
  have pcan : Primrec can := Primrec.and.comp (Primrec.list_any b3 Primrec.snd.to₂) (Primrec.eq.decide.comp b1 (departF_prim.comp b2))
  have pstp : Primrec stp := Primrec.or.comp pfin (Primrec.or.comp pbou pcan)
  have pans : Primrec ans := Primrec.cond pfin (Primrec.const _) (Primrec.cond pbou (Primrec.const _)
    (Primrec₂.natPair.comp (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp b2))) (Primrec.list_findIdx b3 Primrec.snd.to₂)))
  have good : ∀ z, stp z = true → (HF z.1 ↔ ans z ∈ ASet) := by
    intro z hz
    rw [← halts_itP ug [] F z.2.1 z.1]
    cases hf : fin z with
    | true =>
      have e : sF (iF z.2.1 z.1) = none := by simpa [fin] using hf
      have : ans z = x1 := by simp only [ans, hf, Bool.cond_true]
      rw [this]
      exact ⟨fun _ => hx1, fun _ => ⟨0, .stop e⟩⟩
    | false =>
      cases hb : bou z with
      | true =>
        have : ans z = x0 := by simp only [ans, hf, hb, Bool.cond_true, Bool.cond_false]
        rw [this]
        exact ⟨fun h => (boW_not ((boC_iff _).1 hb) ((vw_halts _).1 h)).elim, fun h => (hx0 h).elim⟩
      | false =>
        have : ans z = Nat.pair (z.2.2.2.1 + 1) (z.2.2.1.findIdx id) := by simp only [ans, hf, hb, Bool.cond_false]
        rw [this]
        have hc : can z = true := by simpa [stp, hf, hb] using hz
        simp only [can, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, id] at hc
        obtain ⟨⟨x, hx, rfl⟩, hc⟩ := hc
        show HF (iF z.2.1 z.1) ↔ _
        rw [hc, suitF hx]
        show _ ↔ A (Nat.unpair _)
        rw [Nat.unpair_pair]
  have ex : ∀ c, ∃ n, stp (c, dtF n) = true := by
    intro c
    suffices h : ∃ e : TF, stp (c, e) = true by
      obtain ⟨e, he⟩ := h
      exact ⟨Encodable.encode e, by rw [show dtF (Encodable.encode e) = e by simp [dtF]]; exact he⟩
    obtain ⟨n, h | h | ⟨ρ, k, J, m, p, hρ, h⟩⟩ := trieF c
    · exact ⟨(n, [], 0, 0, 0, 0), by simp [stp, fin, h]⟩
    · exact ⟨(n, [], 0, 0, 0, 0), by simp [stp, bou, h]⟩
    · refine ⟨(n, ρ, k, J, m, p), ?_⟩
      have : can (c, (n, ρ, k, J, m, p)) = true := by
        simp only [can, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, id]
        exact ⟨⟨true, hρ, rfl⟩, h⟩
      simp only [stp, this, Bool.or_true]
  have pz : Primrec fun z : Cfg 20 17 × ℕ => (z.1, dtF z.2) :=
    Primrec.fst.pair ((Primrec.option_getD.comp Primrec.decode (Primrec.const _)).comp Primrec.snd)
  refine ⟨fun c => ans (c, dtF (Nat.find (ex c))), ?_, fun c => good _ (Nat.find_spec (ex c))⟩
  have p1 : Partrec fun c : Cfg 20 17 => Nat.rfind fun m => Part.some (stp (c, dtF m)) :=
    Partrec.rfind ((pstp.comp pz).to_comp.partrec.to₂)
  have p2 : Computable fun z : Cfg 20 17 × ℕ => ans (z.1, dtF z.2) := (pans.comp pz).to_comp
  refine (p1.map p2.to₂).of_eq_tot fun c => ?_
  refine Part.mem_map_iff _ |>.2 ⟨Nat.find (ex c), ?_, rfl⟩
  refine Nat.mem_rfind.2 ⟨?_, fun {m} hm => ?_⟩
  · rw [Nat.find_spec (ex c)]; exact Part.mem_some _
  · have := Nat.find_min (ex c) hm
    rw [Bool.not_eq_true] at this
    rw [this]; exact Part.mem_some _
end Fb

theorem weak_of_degreA (h3 : DegreA) : Statement20x18 := by
  obtain ⟨hre, hnc, hAK, hKA⟩ := h3
  have e1 : ∃ x, x ∈ ASet := by
    by_contra h
    push Not at h
    exact hnc ((ComputablePred.computable_iff.2 ⟨fun _ => false, Computable.const _, by funext x; simp [h x]⟩))
  have e0 : ∃ x, ¬ x ∈ ASet := by
    by_contra h
    push Not at h
    exact hnc ((ComputablePred.computable_iff.2 ⟨fun _ => true, Computable.const _, by funext x; simp [h x]⟩))
  obtain ⟨x1, hx1⟩ := e1
  obtain ⟨x0, hx0⟩ := e0
  have r1 : (· ∈ HaltSetP [0, 6] [] F) ≤₀ (· ∈ ASet) := code_le (Fb.halts_leF hx0 hx1) x0 hx0
  have r2 : (· ∈ ASet) ≤₀ (· ∈ HaltSetP [0, 6] [] F) := le_code Fb.A_leF
  refine ⟨?_, fun h => hnc (ComputablePred.computable_of_manyOneReducible r2 h),
    (ExplicitSet.turing_of_m r1).trans hAK, fun h => hKA (h.trans (ExplicitSet.turing_of_m r1))⟩
  obtain ⟨G, hG, hG'⟩ := r1
  have h : REPred fun x => G x ∈ ASet := Partrec.comp hre hG
  exact REPred.of_eq h fun x => (hG' x).symm
end M22x18
