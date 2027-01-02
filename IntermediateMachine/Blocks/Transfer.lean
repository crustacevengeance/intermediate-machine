import IntermediateMachine.Blocks.Sim
import IntermediateMachine.Blocks.Encode
import IntermediateMachine.Blocks.Decode
import Mathlib.Basic.Finite.Prod
/-! # Generic transfer theorem for block codes

If a machine `N` passes the finite checks of a block code of a machine `M`, the halting problems of `M` and `N`
on ALL finite configurations are many-one reducible to each other, so `HaltSet N` is of intermediate degree as
soon as `HaltSet M` is. -/
namespace IntermediateMachine.Blocks
open Function

variable {a b n k : ℕ}

/-- the data of a block code of `M` by `N` -/
structure Code (a b n k : ℕ) where
  /-- block length -/
  B : ℕ
  /-- fuel for one block -/
  F : ℕ
  dec : List (Fin (k + 1)) → Fin (b + 1)
  enc : Fin (b + 1) → List (Fin (k + 1))
  /-- entry state of `N` for a state of `M` and a side (`true` = rightmost cell) -/
  ent : Fin a → Bool → Option (Fin n)
  /-- a chosen entry for every state of `M` -/
  start : Fin a → Fin n × Bool
  /-- which state of `M` and side an entry state stands for -/
  back : Fin n → Option (Fin a × Bool)
  /-- rank and cell for check 2 -/
  cert : Fin n → ℕ × ℕ
  /-- bound on the ranks -/
  R : ℕ
  /-- a configuration of `M` that halts at once -/
  haltC : Cfg a b

/-- the conditions, all finite except the computability of `dec` -/
structure Code.Valid (M : TM a b) (N : TM n k) (C : Code a b n k) : Prop where
  hB : 0 < C.B
  h1 : check1 M N C.B C.F C.dec C.ent = true
  h2 : check2 N C.B C.F C.back C.cert = true
  hE : ∀ s, (C.enc s).length = C.B
  hDE : ∀ s, C.dec (C.enc s) = s
  hE0 : C.enc 0 = List.replicate C.B 0
  hstart : ∀ q, C.ent q (C.start q).2 = some (C.start q).1
  hback : ∀ z q side, C.back z = some (q, side) → C.ent q side = some z
  hR : ∀ z, (C.cert z).1 < C.R
  hhalt : step M C.haltC = none
  hdec : Primrec C.dec

variable {M : TM a b} {N : TM n k} {C : Code a b n k}

/-! ### From `M` to `N` -/

theorem halts_encC (V : C.Valid M N) (c : Cfg a b) : Halts M c ↔ Halts N (encC C.enc C.start c) := by
  have hq : (encC C.enc C.start c).1 = (C.start c.1).1 := by unfold encC; cases (C.start c.1).2 <;> rfl
  have r : Rel C.B C.dec C.ent ⟨c.1, 0, cell c⟩ ⟨(encC C.enc C.start c).1, 0, cell (encC C.enc C.start c)⟩ := by
    refine ⟨-((posN C.B (C.start c.1).2 : ℕ) : ℤ), (C.start c.1).2, ?_, ?_, fun j => ?_⟩
    · simp only; rw [hq]; exact V.hstart _
    · simp
    · simp only
      rw [blk_encC V.hB V.hE V.hE0 c j, V.hDE]
  exact (rel0_halts M (rel0_view c)).trans ((rel_hal V.hB V.h1 r).trans (rel0_halts N (rel0_view _)).symm)

/-! ### From `N` to `M` -/
section
variable (N) (C)
/-- halted or in an entry state -/
def goodC (c : Cfg n k) : Bool := (step N c).isNone || (C.back c.1).isSome
/-- one step unless good -/
def adv (c : Cfg n k) : Cfg n k := bif goodC N C c then c else (step N c).getD c
/-- the reduction from `N` to `M` -/
def redC (c : Cfg n k) : Cfg a b :=
  let c' := (adv N C)^[C.R * C.F] c
  bif (step N c').isNone then C.haltC else
    match C.back c'.1 with
    | none => C.haltC
    | some (q, side) => decSide C.dec C.B q side c'
end

theorem adv_reach : ∀ m (c : Cfg n k), ∃ t, Reach (step N) t c ((adv N C)^[m] c) := by
  intro m
  induction m with
  | zero => exact fun c => ⟨0, .zero⟩
  | succ m ih =>
    intro c
    rw [iterate_succ_apply]
    obtain ⟨t, h⟩ := ih (adv N C c)
    unfold adv at h ⊢
    cases hg : goodC N C c
    · simp only [hg, cond_false] at h ⊢
      cases hs : step N c with
      | none => simp [goodC, hs] at hg
      | some c1 => rw [hs] at h; exact ⟨t + 1, .succ hs h⟩
    · simp only [hg, cond_true] at h ⊢
      exact ⟨t, h⟩

theorem adv_fix {c : Cfg n k} (h : goodC N C c = true) : ∀ m, (adv N C)^[m] c = c := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply, show adv N C c = c by simp [adv, h], ih]

theorem adv_good {t} {c y : Cfg n k} (h : Reach (step N) t c y) (hy : goodC N C y = true) :
    ∀ m, t ≤ m → goodC N C ((adv N C)^[m] c) = true := by
  induction h with
  | zero => intro m _; rw [adv_fix hy]; exact hy
  | @succ t x x1 z s h ih =>
    intro m hm
    cases hg : goodC N C x
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [iterate_succ_apply, show adv N C x = x1 by simp [adv, hg, s]]
      exact ih hy m' (by omega)
    · rw [adv_fix hg]; exact hg

theorem settleC (V : C.Valid M N) (c : Cfg n k) : goodC N C ((adv N C)^[C.R * C.F] c) = true := by
  obtain ⟨t, y', ht, hr, hf⟩ := settle V.h2 _ ⟨c.1, 0, cell c⟩ rfl
  obtain ⟨c', hc', r'⟩ := rel0_reach N hr (rel0_view c)
  refine adv_good hc' ?_ _ (le_trans ht (Nat.mul_le_mul_right _ (V.hR _)))
  unfold goodC
  rcases hf with hf | hf
  · rcases rel0_step N r' with ⟨h1, _⟩ | ⟨_, _, _, h2, _⟩
    · simp [h1]
    · rw [hf] at h2; cases h2
  · rw [r'.1] at hf; simp [hf]

theorem halts_redC (V : C.Valid M N) (c : Cfg n k) : Halts N c ↔ Halts M (redC N C c) := by
  obtain ⟨t, hr⟩ := adv_reach (N := N) (C := C) (C.R * C.F) c
  have e1 : Halts N c ↔ Halts N ((adv N C)^[C.R * C.F] c) := hr.hal_iff
  have hg := settleC V c
  unfold redC
  simp only
  generalize (adv N C)^[C.R * C.F] c = c' at e1 hg ⊢
  rw [e1]
  cases hs : step N c' with
  | none =>
    simp only [Option.isNone_none, cond_true]
    exact ⟨fun _ => ⟨0, .stop V.hhalt⟩, fun _ => ⟨0, .stop hs⟩⟩
  | some _ =>
    simp only [Option.isNone_some, cond_false]
    unfold goodC at hg
    rw [hs] at hg
    simp only [Option.isNone_some, Bool.false_or, Option.isSome_iff_exists] at hg
    obtain ⟨⟨q, side⟩, hb⟩ := hg
    rw [hb]
    simp only
    have r : Rel C.B C.dec C.ent ⟨q, 0, cell (decSide C.dec C.B q side c')⟩ ⟨c'.1, 0, cell c'⟩ := by
      refine ⟨-((posN C.B side : ℕ) : ℤ), side, V.hback _ _ _ hb, by simp, fun j => ?_⟩
      have h0 : C.dec (List.replicate C.B 0) = 0 := by rw [← V.hE0, V.hDE]
      exact blk_decSide V.hB h0 q side c' j
    have hq : (decSide C.dec C.B q side c').1 = q := by unfold decSide; cases side <;> rfl
    have r0 := rel0_view (decSide C.dec C.B q side c')
    rw [hq] at r0
    exact (rel0_halts N (rel0_view c')).trans ((rel_hal V.hB V.h1 r).symm.trans (rel0_halts M r0).symm)

/-! ### Computability -/

theorem step_prim' (M : TM a b) : Primrec (step M) := by
  have h1 : Primrec fun c : Cfg a b => M c.1 c.2.2.1 :=
    (Primrec.dom_finite fun z : Fin a × Fin (b + 1) => M z.1 z.2).comp
      (Primrec.fst.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have L : Primrec fun z : Cfg a b × (Fin (b + 1) × Bool × Fin a) => z.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have R : Primrec fun z : Cfg a b × (Fin (b + 1) × Bool × Fin a) => z.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have y : Primrec fun z : Cfg a b × (Fin (b + 1) × Bool × Fin a) => z.2.1 := Primrec.fst.comp Primrec.snd
  have d : Primrec fun z : Cfg a b × (Fin (b + 1) × Bool × Fin a) => z.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have q : Primrec fun z : Cfg a b × (Fin (b + 1) × Bool × Fin a) => z.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have h2 := Primrec.cond d
    (q.pair ((Primrec.list_cons.comp y L).pair ((Primrec.list_headI.comp R).pair (Primrec.list_tail.comp R))))
    (q.pair ((Primrec.list_tail.comp L).pair ((Primrec.list_headI.comp L).pair (Primrec.list_cons.comp y R))))
  refine (Primrec.option_map h1 h2.to₂).of_eq fun c => ?_
  have hd : ∀ l : List (Fin (b + 1)), l.headI = l.headD 0 := fun l => by cases l <;> rfl
  unfold step
  rcases M c.1 c.2.2.1 with _ | ⟨y, _ | _, q⟩ <;> simp [hd]

section prim
variable {α : Type} [Primcodable α]
theorem cfg_q {f : α → Cfg n k} (hf : Primrec f) : Primrec fun x => (f x).1 := Primrec.fst.comp hf
theorem cfg_L {f : α → Cfg n k} (hf : Primrec f) : Primrec fun x => (f x).2.1 := Primrec.fst.comp (Primrec.snd.comp hf)
theorem cfg_s {f : α → Cfg n k} (hf : Primrec f) : Primrec fun x => (f x).2.2.1 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hf))
theorem cfg_R {f : α → Cfg n k} (hf : Primrec f) : Primrec fun x => (f x).2.2.2 :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hf))
end prim

theorem encC_prim (C : Code a b n k) : Primrec (encC (a := a) C.enc C.start) := by
  have hs : Primrec fun c : Cfg a b => C.start c.1 := (Primrec.dom_finite C.start).comp (cfg_q .id)
  have hL := cfg_L (n := a) (k := b) Primrec.id
  have hx := cfg_s (n := a) (k := b) Primrec.id
  have hR := cfg_R (n := a) (k := b) Primrec.id
  have fr : Primrec fun c : Cfg a b => c.2.1.flatMap (fun x => (C.enc x).reverse) :=
    Primrec.list_flatMap hL ((Primrec.dom_finite fun x => (C.enc x).reverse).comp Primrec.snd).to₂
  have ff : Primrec fun c : Cfg a b => c.2.2.2.flatMap C.enc :=
    Primrec.list_flatMap hR ((Primrec.dom_finite C.enc).comp Primrec.snd).to₂
  have g : ∀ f : Fin (b + 1) → List (Fin (k + 1)), Primrec fun c : Cfg a b => f c.2.2.1 :=
    fun f => (Primrec.dom_finite f).comp hx
  have g' : ∀ f : Fin (b + 1) → Fin (k + 1), Primrec fun c : Cfg a b => f c.2.2.1 :=
    fun f => (Primrec.dom_finite f).comp hx
  exact Primrec.cond (Primrec.snd.comp hs)
    ((Primrec.fst.comp hs).pair ((Primrec.list_append.comp (g fun s => (C.enc s).reverse.tail) fr).pair
      ((g' fun s => (C.enc s).reverse.headI).pair ff)))
    ((Primrec.fst.comp hs).pair (fr.pair ((g' fun s => (C.enc s).headI).pair
      (Primrec.list_append.comp (g fun s => (C.enc s).tail) ff))))

theorem fw_prim (B : ℕ) : Primrec₂ (fw (k := k) B) :=
  (Primrec.list_map (Primrec.const (List.range B))
    ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const B) (Primrec.snd.comp Primrec.fst)) Primrec.snd)).to₂).of_eq
    fun _ => rfl

theorem bw_prim (B : ℕ) : Primrec₂ (bw (k := k) B) :=
  (Primrec.list_map (Primrec.const (List.range B))
    ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const B) (Primrec.snd.comp Primrec.fst))
        (Primrec.nat_sub.comp (Primrec.const (B - 1)) Primrec.snd))).to₂).of_eq
    fun _ => rfl

theorem decSide_prim (C : Code a b n k) (hd : Primrec C.dec) :
    Primrec fun z : Cfg n k × (Fin a × Bool) => decSide C.dec C.B z.2.1 z.2.2 z.1 := by
  have hc : Primrec fun z : Cfg n k × (Fin a × Bool) => z.1 := Primrec.fst
  have hL := cfg_L hc
  have hx := cfg_s hc
  have hR := cfg_R hc
  have xL := Primrec.list_cons.comp hx hL
  have xR := Primrec.list_cons.comp hx hR
  have lenL := Primrec.list_range.comp (Primrec.list_length.comp hL)
  have lenR := Primrec.list_range.comp (Primrec.list_length.comp hR)
  have hq : Primrec fun z : Cfg n k × (Fin a × Bool) => z.2.1 := Primrec.fst.comp Primrec.snd
  exact Primrec.cond (Primrec.snd.comp Primrec.snd)
    (hq.pair ((Primrec.list_map lenL (hd.comp ((bw_prim C.B).comp (xL.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))).to₂).pair
      ((hd.comp ((bw_prim C.B).comp xL (Primrec.const 0))).pair
        (Primrec.list_map lenR (hd.comp ((fw_prim C.B).comp (hR.comp Primrec.fst) Primrec.snd)).to₂))))
    (hq.pair ((Primrec.list_map lenL (hd.comp ((bw_prim C.B).comp (hL.comp Primrec.fst) Primrec.snd)).to₂).pair
      ((hd.comp ((fw_prim C.B).comp xR (Primrec.const 0))).pair
        (Primrec.list_map lenR (hd.comp ((fw_prim C.B).comp (xR.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))).to₂))))

theorem redC_prim (V : C.Valid M N) : Primrec (redC N C) := by
  have hst := step_prim' N
  have hg : Primrec (goodC N C) :=
    Primrec.or.comp (Primrec.not.comp (Primrec.option_isSome.comp hst))
      (Primrec.option_isSome.comp ((Primrec.dom_finite C.back).comp (cfg_q .id))) |>.of_eq fun c => by
        simp [goodC, Option.isNone_iff_eq_none, Option.isSome_iff_ne_none]
  have ha : Primrec (adv N C) := Primrec.cond hg .id (Primrec.option_getD.comp hst .id)
  have hit : Primrec fun c : Cfg n k => (adv N C)^[C.R * C.F] c :=
    Primrec.nat_iterate (Primrec.const _) .id (ha.comp Primrec.snd).to₂
  have hb : Primrec fun c : Cfg n k => C.back ((adv N C)^[C.R * C.F] c).1 :=
    (Primrec.dom_finite C.back).comp (cfg_q hit)
  have hm : Primrec fun c : Cfg n k => match C.back ((adv N C)^[C.R * C.F] c).1 with
      | none => C.haltC
      | some (q, side) => decSide C.dec C.B q side ((adv N C)^[C.R * C.F] c) :=
    (Primrec.option_casesOn hb (Primrec.const C.haltC)
      ((decSide_prim C V.hdec).comp ((hit.comp Primrec.fst).pair Primrec.snd)).to₂).of_eq fun c => by
        cases C.back ((adv N C)^[C.R * C.F] c).1 <;> rfl
  exact (Primrec.cond (Primrec.not.comp (Primrec.option_isSome.comp (hst.comp hit))) (Primrec.const _) hm).of_eq
    fun c => by
      simp only [redC]
      cases step N ((adv N C)^[C.R * C.F] c) <;> rfl

/-! ### Degrees -/

theorem halts_m1 (V : C.Valid M N) : Halts M ≤₀ Halts N :=
  ⟨encC C.enc C.start, (encC_prim C).to_comp, halts_encC V⟩

theorem halts_m2 (V : C.Valid M N) : Halts N ≤₀ Halts M :=
  ⟨redC N C, (redC_prim V).to_comp, halts_redC V⟩

theorem code_le {α : Type} [Primcodable α] {P : α → Prop} {S : Set ℕ} (h : P ≤₀ (· ∈ S)) (x0 : ℕ) (hx0 : x0 ∉ S) :
    (· ∈ {x : ℕ | ∃ c : α, Encodable.decode x = some c ∧ P c}) ≤₀ (· ∈ S) := by
  obtain ⟨f, hf, hf'⟩ := h
  refine ⟨fun x => ((Encodable.decode x : Option α).map f).getD x0, ?_, fun x => ?_⟩
  · exact Computable.option_getD (Computable.option_map Computable.decode (hf.comp Computable.snd).to₂) (Computable.const x0)
  · show (∃ c : α, _ ∧ _) ↔ _
    cases e : (Encodable.decode x : Option α) with
    | none => simpa [e] using hx0
    | some c => simpa [e] using hf' c

theorem to_code {α : Type} [Primcodable α] (P : α → Prop) :
    P ≤₀ (· ∈ {x : ℕ | ∃ c : α, Encodable.decode x = some c ∧ P c}) :=
  ⟨fun c => Encodable.encode c, Computable.encode, fun c => by simp⟩

theorem haltSet_le {a' b' n' k' : ℕ} {M' : TM a' b'} {N' : TM n' k'} (h : Halts N' ≤₀ Halts M') {x0 : ℕ}
    (hx0 : x0 ∉ HaltSet M') : (· ∈ HaltSet N') ≤₀ (· ∈ HaltSet M') :=
  code_le (ManyOneReducible.trans h (to_code (Halts M'))) x0 hx0

open Classical in
theorem turing_of_manyOne {S T : Set ℕ} (h : (· ∈ S) ≤₀ (· ∈ T)) :
    TuringReducible (IntermediateMachine.chi S) (IntermediateMachine.chi T) := by
  obtain ⟨f, hf, e⟩ := h
  refine RecursiveIn.iff_nat.2 ?_
  have hf' : Nat.RecursiveIn {IntermediateMachine.chi T} fun x => Part.some (f x) :=
    (Partrec.nat_iff.1 hf.partrec).recursiveIn
  refine (Nat.RecursiveIn.comp (Nat.RecursiveIn.oracle (IntermediateMachine.chi T) rfl) hf').of_eq fun x => ?_
  have : (x ∈ S) = (f x ∈ T) := propext (e x)
  show Part.bind (Part.some (f x)) (IntermediateMachine.chi T) = _
  refine (Part.bind_some (f x) (IntermediateMachine.chi T)).trans ?_
  simp [IntermediateMachine.chi, this]

/-- A set that is many-one equivalent to a set of intermediate degree has intermediate degree. -/
theorem intermediate_of_equiv {S T : Set ℕ} (hT : Intermediate T) (h1 : (· ∈ S) ≤₀ (· ∈ T))
    (h2 : (· ∈ T) ≤₀ (· ∈ S)) : Intermediate S := by
  obtain ⟨re, nc, below, notK⟩ := hT
  refine ⟨?_, fun c => nc (ComputablePred.computable_of_manyOneReducible h2 c),
    TuringReducible.trans (turing_of_manyOne h1) below,
    fun c => notK (TuringReducible.trans c (turing_of_manyOne h1))⟩
  obtain ⟨f, hf, e⟩ := h1
  exact (Partrec.comp re hf).of_eq fun x => by
    have : (x ∈ S) = (f x ∈ T) := propext (e x)
    dsimp only at this ⊢
    rw [this]

/-- a non-computable halting set has a configuration that does not halt -/
theorem exists_not_halts {a' b' : ℕ} {M' : TM a' b'} (h : ¬ ComputablePred (· ∈ HaltSet M')) : ∃ c, ¬ Halts M' c := by
  by_contra hc'
  have hc : ∀ c, Halts M' c := fun c => Classical.byContradiction fun h' => hc' ⟨c, h'⟩
  apply h
  refine ComputablePred.computable_iff.2 ⟨fun x => (Encodable.decode x : Option (Cfg a' b')).isSome,
    (Primrec.option_isSome.comp Primrec.decode).to_comp, ?_⟩
  funext x
  apply propext
  constructor
  · rintro ⟨c, e, _⟩; simp [e]
  · intro e
    obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.1 e
    exact ⟨c, hc', hc c⟩

/-- THE GENERIC THEOREM: a block code that passes the finite checks transfers the halting problem both ways
(many-one reductions on all configurations), hence the intermediate degree. -/
theorem intermediate_transfer (V : C.Valid M N) (hM : Intermediate (HaltSet M)) : Intermediate (HaltSet N) := by
  obtain ⟨c0, h0⟩ := exists_not_halts hM.2.1
  have hx0 : Encodable.encode c0 ∉ HaltSet M := by
    rintro ⟨c, e, h⟩; rw [Encodable.encodek] at e; cases e; exact h0 h
  have hx1 : Encodable.encode (encC C.enc C.start c0) ∉ HaltSet N := by
    rintro ⟨c, e, h⟩; rw [Encodable.encodek] at e; cases e; exact h0 ((halts_encC V c0).2 h)
  exact intermediate_of_equiv hM (haltSet_le (halts_m2 V) hx0) (haltSet_le (halts_m1 V) hx1)

end IntermediateMachine.Blocks
