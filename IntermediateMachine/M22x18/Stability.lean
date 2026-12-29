import IntermediateMachine.M22x18.PrimrecLanguage
import IntermediateMachine.M22x18.Lemma1
import IntermediateMachine.M22x18.PhaseSystem
import IntermediateMachine.Degree.Incomplete
/-! `A` is c.e.; a halting run deletes at least one cell; stability of `S` and of the price. -/
namespace M22x18
namespace PB

instance (n t : ℕ) : Decidable (acts n t) := inferInstanceAs (Decidable (_ = true))

/-- `t` is the first stage at which row `n` acts. -/
def First (n t : ℕ) : Prop := acts n t ∧ ∀ t' < t, ¬ acts n t'
instance (n t : ℕ) : Decidable (First n t) := inferInstanceAs (Decidable (_ ∧ _))

theorem A_iff (n m : ℕ) : A (n, m) ↔ ∃ t, First n t ∧ Mprice t n < m := by
  constructor
  · rintro ⟨_, t, _, ha, hmin, hp⟩
    refine ⟨t, ⟨ha, fun t' h' hact => ?_⟩, hp⟩
    rcases Nat.eq_zero_or_pos t' with rfl | h0
    · exact acts_zero n hact
    · exact hmin t' h0 h' hact
  · rintro ⟨t, ⟨ha, hmin⟩, hp⟩
    obtain ⟨h4, h2⟩ := acts_ge ha
    exact ⟨by show 2 ≤ n; omega, t, by omega, ha, fun t' _ h' => hmin t' h', hp⟩

theorem first_unique {n t t' : ℕ} (h : First n t) (h' : First n t') : t = t' := by
  rcases lt_trichotomy t t' with g | g | g
  · exact absurd h.1 (h'.2 t g)
  · exact g
  · exact absurd h'.1 (h.2 t' g)

theorem first_of_acts {n t : ℕ} (h : acts n t) : ∃ t1, First n t1 := by
  classical
  have hex : ∃ t, acts n t := ⟨t, h⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun t' h' => Nat.find_min hex h'⟩

/-! ### bounded sums and maxima -/
theorem sum_prim {α : Type*} [Primcodable α] {f : α → ℕ → ℕ} {p : α → ℕ → Prop} [∀ a, DecidablePred (p a)]
    {k : α → ℕ} (hf : Primrec₂ f) (hp : PrimrecRel p) (hk : Primrec k) :
    Primrec fun a => ∑ x ∈ (Finset.range (k a)).filter (p a), f a x := by
  have step : Primrec₂ fun (a : α) (q : ℕ × ℕ) => q.2 + if p a q.1 then f a q.1 else 0 :=
    Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.ite (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.const 0))
  have h : Primrec₂ fun (a : α) (n : ℕ) => ∑ x ∈ Finset.range n, if p a x then f a x else 0 :=
    (Primrec.nat_rec (f := fun _ : α => 0) (Primrec.const 0) step).of_eq fun a n => by
      induction n with
      | zero => simp
      | succ n ih => simp only at ih ⊢; rw [ih, Finset.sum_range_succ]
  exact (h.comp Primrec.id hk).of_eq fun a => by rw [Finset.sum_filter]; rfl

theorem sup_filter (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℕ) :
    (s.filter p).sup f = s.sup fun x => if p x then f x else 0 := by
  apply le_antisymm
  · refine Finset.sup_le fun x hx => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    have := Finset.le_sup (f := fun x => if p x then f x else 0) h1
    simpa [h2] using this
  · refine Finset.sup_le fun x hx => ?_
    by_cases h : p x
    · simp only [h, ite_true]
      exact Finset.le_sup (f := f) (Finset.mem_filter.2 ⟨hx, h⟩)
    · simp [h]

theorem sup_prim {α : Type*} [Primcodable α] {f : α → ℕ → ℕ} {p : α → ℕ → Prop} [∀ a, DecidablePred (p a)]
    {k : α → ℕ} (hf : Primrec₂ f) (hp : PrimrecRel p) (hk : Primrec k) :
    Primrec fun a => ((Finset.range (k a)).filter (p a)).sup (f a) := by
  have step : Primrec₂ fun (a : α) (q : ℕ × ℕ) => max q.2 (if p a q.1 then f a q.1 else 0) :=
    Primrec.nat_max.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.ite (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.const 0))
  have h : Primrec₂ fun (a : α) (n : ℕ) => (Finset.range n).sup fun x => if p a x then f a x else 0 :=
    (Primrec.nat_rec (f := fun _ : α => 0) (Primrec.const 0) step).of_eq fun a n => by
      induction n with
      | zero => simp
      | succ n ih =>
        simp only at ih ⊢
        rw [ih, Finset.range_add_one, Finset.sup_insert]
        exact max_comm _ _
  exact (h.comp Primrec.id hk).of_eq fun a => by rw [sup_filter]; rfl

theorem S_prim : Primrec fun a : ℕ × ℕ => S a.1 a.2 := by
  have hf : Primrec₂ fun (a : ℕ × ℕ) (x : ℕ) => ((xRun x a.1).map Prod.snd).getD 0 :=
    Primrec.option_getD.comp (Primrec.option_map
      (xRun_prim.comp (Primrec.snd.pair (Primrec.fst.comp Primrec.fst)))
      (Primrec.snd.comp Primrec.snd).to₂) (Primrec.const 0)
  have hp : PrimrecRel fun (a : ℕ × ℕ) (x : ℕ) => a.2 < x :=
    Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  exact sum_prim hf hp ((PoC.prim_pow 2).comp Primrec.snd)

theorem M_prim : Primrec fun a : ℕ × ℕ => Mprice a.1 a.2 := by
  have hf : Primrec₂ fun (a : ℕ × ℕ) (x : ℕ) => ((xRun x a.1).map Prod.fst).getD 0 :=
    Primrec.option_getD.comp (Primrec.option_map
      (xRun_prim.comp (Primrec.snd.pair (Primrec.fst.comp Primrec.fst)))
      (Primrec.fst.comp Primrec.snd).to₂) (Primrec.const 0)
  have hp : PrimrecRel fun (a : ℕ × ℕ) (x : ℕ) => a.2 < x :=
    Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  exact sup_prim hf hp ((PoC.prim_pow 2).comp Primrec.snd)

theorem acts_prim : PrimrecPred fun q : ℕ × ℕ => acts q.1 q.2 := by
  have i : Primrec fun q : ℕ × ℕ => inp q.2 q.1 :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 1)) (Primrec.const 1)
      (S_prim.comp (Primrec.snd.pair Primrec.fst))
  have h : Primrec fun q : ℕ × ℕ => (finalRun q.1 (inp q.2 q.1) q.2).isSome :=
    Primrec.option_isSome.comp (finalRun_prim.comp (Primrec.fst.pair (i.pair Primrec.snd)))
  exact Primrec.eq.comp h (Primrec.const true)

theorem first_prim : PrimrecPred fun q : ℕ × ℕ => First q.1 q.2 :=
  acts_prim.and (PoC.prim_forall_lt (P := fun (q : ℕ × ℕ) t => ¬ acts q.1 t) (f := fun q => q.2)
    (acts_prim.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).not Primrec.snd)

theorem ASet_re : REPred (· ∈ ASet) := by
  have n : Primrec fun p : ℕ × ℕ => p.1.unpair.1 := Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
  have m : Primrec fun p : ℕ × ℕ => p.1.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
  have h : PrimrecPred fun p : ℕ × ℕ => First p.1.unpair.1 p.2 ∧ Mprice p.2 p.1.unpair.1 < p.1.unpair.2 :=
    (first_prim.comp (n.pair Primrec.snd)).and
      (Primrec.nat_lt.comp (M_prim.comp (Primrec.snd.pair n)) m)
  refine (PoC.re_exists (P := fun (x : ℕ) t => First x.unpair.1 t ∧ Mprice t x.unpair.1 < x.unpair.2) h).of_eq
    fun x => ?_
  show _ ↔ A (x.unpair.1, x.unpair.2)
  rw [A_iff]

/-! ### a halting run deletes at least one cell -/
theorem round_del : ∀ (cs : List Cmd) (q : List Cell) (u : ℕ),
    (∀ q' u', round cs q u = some (q', u') → u ≤ u' ∧ (q ≠ [] → q' ≠ [] ∨ u < u')) ∧
    (round cs q u = none → u ≤ roundDel cs q u ∧ (q ≠ [] → u < roundDel cs q u)) := by
  intro cs
  induction cs with
  | nil =>
    intro q u
    refine ⟨fun q' u' h => ?_, fun h => by simp [round] at h⟩
    simp only [round, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨le_rfl, fun h => Or.inl h⟩
  | cons c cs ih =>
    intro q u
    cases q with
    | nil => exact ⟨fun q' u' h => by simp [round] at h, fun _ => ⟨by simp [roundDel], fun h => absurd rfl h⟩⟩
    | cons a q =>
      cases c with
      | del =>
        by_cases ha : a = Cell.tok
        · refine ⟨fun q' u' h => ?_, fun h => by simp [round, ha] at h⟩
          simp only [round, ha, ite_true, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨by omega, fun _ => Or.inr (by omega)⟩
        · obtain ⟨i1, i2⟩ := ih q (u + 1)
          refine ⟨fun q' u' h => ?_, fun h => ?_⟩
          · simp only [round, ha, ite_false] at h
            have := (i1 q' u' h).1
            exact ⟨by omega, fun _ => Or.inr (by omega)⟩
          · simp only [round, ha, ite_false] at h
            have := (i2 h).1
            simp only [roundDel, ha, ite_false]
            exact ⟨by omega, fun _ => by omega⟩
      | app x =>
        obtain ⟨i1, i2⟩ := ih (if a.one then (a :: q) ++ [Cell.bit x] else a :: q) u
        have hne : (if a.one then (a :: q) ++ [Cell.bit x] else a :: q) ≠ [] := by split <;> simp
        refine ⟨fun q' u' h => ?_, fun h => ?_⟩
        · simp only [round] at h
          obtain ⟨j1, j2⟩ := i1 q' u' h
          exact ⟨j1, fun _ => j2 hne⟩
        · simp only [round] at h
          obtain ⟨j1, j2⟩ := i2 h
          simp only [roundDel]
          exact ⟨j1, fun _ => j2 hne⟩

theorem runGo_del (cs : List Cmd) : ∀ (fuel : ℕ) (q : List Cell) (u T : ℕ) (r : ℕ × ℕ),
    (q ≠ [] ∨ 0 < u) → runGo cs q u T fuel = some r → 0 < r.2 := by
  intro fuel
  induction fuel with
  | zero => intro q u T r _ h; simp at h
  | succ fuel ih =>
    intro q u T r hq h
    cases hr : round cs q u with
    | none =>
      rw [runGo_of_round_none hr] at h
      obtain ⟨j1, j2⟩ := (round_del cs q u).2 hr
      obtain rfl := Option.some.inj h
      show 0 < roundDel cs q u
      rcases hq with hq | hq
      · have := j2 hq; omega
      · omega
    | some p =>
      obtain ⟨q', u'⟩ := p
      rw [runGo_of_round_some hr] at h
      obtain ⟨j1, j2⟩ := (round_del cs q u).1 q' u' hr
      refine ih q' u' (T + 1) r ?_ h
      rcases hq with hq | hq
      · rcases j2 hq with g | g
        · exact Or.inl g
        · exact Or.inr (by omega)
      · exact Or.inr (by omega)

theorem xRun_del {x t : ℕ} {r : ℕ × ℕ} (h : xRun x t = some r) : 0 < r.2 :=
  runGo_del _ t [Cell.tok] 0 0 r (Or.inl (by simp)) h

theorem xRun_mono {x t t' : ℕ} (h : t ≤ t') {r : ℕ × ℕ} (hr : xRun x t = some r) : xRun x t' = some r :=
  haltsBy_mono (text x) [Cell.tok] h hr

/-! ### stability -/
theorem stable {n t t' : ℕ} (h : t ≤ t') (hS : S t n = S t' n) : ∀ x ∈ X n, xRun x t = xRun x t' := by
  have le : ∀ x ∈ X n, ((xRun x t).map Prod.snd).getD 0 ≤ ((xRun x t').map Prod.snd).getD 0 := by
    intro x _
    cases hx : xRun x t with
    | none => simp
    | some r => rw [xRun_mono h hx]
  have eq := (Finset.sum_eq_sum_iff_of_le le).1 hS
  intro x hx
  have e := eq x hx
  cases h1 : xRun x t with
  | some r => exact (xRun_mono h h1).symm
  | none =>
    cases h2 : xRun x t' with
    | none => rfl
    | some r =>
      have := xRun_del h2
      rw [h1, h2] at e
      simp at e
      omega

theorem M_congr {n t t' : ℕ} (h : ∀ x ∈ X n, xRun x t = xRun x t') : Mprice t n = Mprice t' n := by
  unfold Mprice
  exact Finset.sup_congr rfl fun x hx => by rw [h x hx]

theorem M_stable {n t t' : ℕ} (hS : S t n = S t' n) : Mprice t n = Mprice t' n := by
  rcases le_total t t' with h | h
  · exact M_congr (stable h hS)
  · exact (M_congr (stable h hS.symm)).symm

/-- every witness that has halted by stage `t` had already halted by stage `Mprice t n` -/
theorem early {n t s x : ℕ} (hx : x ∈ X n) (hs : Mprice t n ≤ s) (h : (xRun x t).isSome) : (xRun x s).isSome := by
  obtain ⟨⟨T, u⟩, hr⟩ := Option.isSome_iff_exists.1 h
  have h1 : T ≤ Mprice t n := by
    have := Finset.le_sup (f := fun y => ((xRun y t).map Prod.fst).getD 0) hx
    simp only [hr] at this
    exact this
  have h2 : xRun x T = some (T, u) := haltsBy_min _ _ _ _ _ hr
  rw [xRun_mono (h1.trans hs) h2]; rfl

/-- after some stage, nothing changes in row `n` -/
theorem limit (n : ℕ) : ∃ t0, 2 ≤ t0 ∧ ∀ t, t0 ≤ t → ∀ x ∈ X n, xRun x t = xRun x t0 := by
  have key : ∀ x, ∃ T, ∀ t, T ≤ t → xRun x t = xRun x T := by
    intro x
    by_cases h : ∃ t, (xRun x t).isSome
    · obtain ⟨T, hT⟩ := h
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hT
      exact ⟨T, fun t ht => by rw [hr, xRun_mono ht hr]⟩
    · refine ⟨0, fun t _ => ?_⟩
      have h1 : ∀ t, xRun x t = none := fun t => by
        cases g : xRun x t with
        | none => rfl
        | some r => exact absurd ⟨t, by rw [g]; rfl⟩ h
      rw [h1, h1]
  choose T hT using key
  refine ⟨(X n).sup T + 2, by omega, fun t ht x hx => ?_⟩
  have := Finset.le_sup (f := T) hx
  rw [hT x t (by omega), hT x ((X n).sup T + 2) (by omega)]

theorem S_congr {n t t' : ℕ} (h : ∀ x ∈ X n, xRun x t = xRun x t') : S t n = S t' n := by
  unfold S
  exact Finset.sum_congr rfl fun x hx => by rw [h x hx]

theorem S_pos {n t : ℕ} (hn : 4 ≤ n) (ht : 2 ≤ t) : 1 ≤ S t n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have hk : k < 2 ^ k := Nat.lt_two_pow_self
  have hx : 2 ^ (k + 3) ∈ X (k + 4) := by
    simp only [X, Finset.mem_filter, Finset.mem_range]
    constructor
    · exact Nat.pow_lt_pow_right (by omega) (by omega)
    · rw [pow_add]; omega
  have h2 : xRun (2 ^ (k + 3)) 2 = some (2, 2) := by
    unfold xRun; rw [text_two_pow]; exact haltsBy_one_zeros k
  have h3 : xRun (2 ^ (k + 3)) t = some (2, 2) := haltsBy_mono _ _ ht h2
  have := Finset.single_le_sum (s := X (k + 4)) (f := fun y => ((xRun y t).map Prod.snd).getD 0)
    (fun _ _ => Nat.zero_le _) hx
  simp only [h3] at this
  exact le_trans (by decide) this

end PB
end M22x18
