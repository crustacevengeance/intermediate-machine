import IntermediateMachine.Machine.Rounds
import Mathlib.Data.List.GetD
import Mathlib.Basic.Finite.Prod
/-! From tapes as functions to the finite tapes of the model, and computable decision. -/
namespace Mach
open Function Relation IntermediateMachine
set_option linter.all false

section cells
variable {a b : ℕ}
def cell (c : Cfg a b) (x : ℤ) : Fin (b + 1) :=
  if 0 ≤ x then (c.2.2.1 :: c.2.2.2).getD x.toNat 0 else (c.2.2.1 :: c.2.1).getD (-x).toNat 0
theorem cellL (c : Cfg a b) {x : ℤ} (h : x ≤ 0) : cell c x = (c.2.2.1 :: c.2.1).getD (-x).toNat 0 := by
  unfold cell
  by_cases h' : 0 ≤ x
  · obtain rfl : x = 0 := by omega
    simp
  · rw [ite_eq_right h']
theorem cellR (c : Cfg a b) {x : ℤ} (h : 0 ≤ x) : cell c x = (c.2.2.1 :: c.2.2.2).getD x.toNat 0 := by
  unfold cell; rw [ite_eq_left h]

theorem getD_tail (l : List (Fin (b + 1))) (m : ℕ) : (l.headD 0 :: l.tail).getD m 0 = l.getD m 0 := by
  cases l with
  | nil => cases m <;> simp
  | cons => rfl

theorem cell_right (q q' : Fin a) (L R : List (Fin (b + 1))) (h y : Fin (b + 1)) (x : ℤ) :
    cell (q', y :: L, R.headD 0, R.tail) x = if x = -1 then y else cell (q, L, h, R) (x + 1) := by
  by_cases h1 : 0 ≤ x
  · rw [ite_eq_right (by omega), cellR _ h1, cellR _ (by omega), show (x + 1).toNat = x.toNat + 1 by omega]
    exact getD_tail R _
  · rw [cellL _ (by omega)]
    by_cases h2 : x = -1
    · subst h2; rfl
    · rw [ite_eq_right h2, cellL _ (by omega), show (-x).toNat = (-(x + 1)).toNat + 1 by omega,
        show (-(x + 1)).toNat = (-(x + 1)).toNat - 1 + 1 by omega]
      rfl
theorem cell_left (q q' : Fin a) (L R : List (Fin (b + 1))) (h y : Fin (b + 1)) (x : ℤ) :
    cell (q', L.tail, L.headD 0, y :: R) x = if x = 1 then y else cell (q, L, h, R) (x + -1) := by
  by_cases h1 : x ≤ 0
  · rw [ite_eq_right (by omega), cellL _ h1, cellL _ (by omega), show (-(x + -1)).toNat = (-x).toNat + 1 by omega]
    exact getD_tail L _
  · rw [cellR _ (by omega)]
    by_cases h2 : x = 1
    · subst h2; rfl
    · rw [ite_eq_right h2, cellR _ (by omega), show x.toNat = (x + -1).toNat + 1 by omega,
        show (x + -1).toNat = (x + -1).toNat - 1 + 1 by omega]
      rfl

theorem all_iff (l : List (Fin (b + 1))) (P : Fin (b + 1) → Bool) (h0 : P 0 = false) :
    (∀ y ∈ l, P y = false) ↔ ∀ m : ℕ, P (l.getD m 0) = false := by
  constructor
  · intro h m
    by_cases hm : m < l.length
    · rw [List.getD_eq_getElem _ _ hm]; exact h _ (List.getElem_mem hm)
    · rw [List.getD_eq_default _ _ (by omega)]; exact h0
  · intro h y hy
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hy
    rw [← List.getD_eq_getElem _ 0 hm]; exact h m
end cells

section transport
variable {S : Type} {k a b : ℕ} (eQ : Fin a ≃ Q S k) (eG : Fin (b + 1) ≃ Sym k) (δ : S → Instr (Fin k) S)

/-- the table, with numbered states and symbols -/
def mkTM : TM a b := fun q x => (table δ (eQ q) (eG x)).map fun y => (eG.symm y.1, y.2.1, eQ.symm y.2.2)

structure Rel (c : Cfg a b) (f : FC (Q S k) (Sym k)) : Prop where
  q : eQ c.1 = f.q
  T : ∀ x, f.T (f.p + x) = eG (cell c x)

theorem Rel.view (c : Cfg a b) : Rel eQ eG c ⟨eQ c.1, 0, fun x => eG (cell c x)⟩ := ⟨rfl, fun x => by simp⟩

variable {eQ eG}
theorem Rel.step {c : Cfg a b} {f} (h : Rel eQ eG c f) :
    (step (mkTM eQ eG δ) c = none ∧ fstep (table δ) f = none) ∨
    ∃ c' f', step (mkTM eQ eG δ) c = some c' ∧ fstep (table δ) f = some f' ∧ Rel eQ eG c' f' := by
  obtain ⟨q, L, x, R⟩ := c
  have h1 : eQ q = f.q := h.q
  have h2 : eG x = f.T f.p := by have := h.T 0; rw [add_zero] at this; rw [this]; rfl
  have hM : mkTM eQ eG δ q x = (table δ f.q (f.T f.p)).map fun y => (eG.symm y.1, y.2.1, eQ.symm y.2.2) := by
    simp only [mkTM, h1, h2]
  cases ht : table δ f.q (f.T f.p) with
  | none =>
    rw [ht] at hM
    exact .inl ⟨by simp only [IntermediateMachine.step, hM]; rfl, by simp only [fstep, ht]; rfl⟩
  | some y =>
    obtain ⟨y, d, q'⟩ := y
    rw [ht] at hM
    cases d with
    | true =>
      refine .inr ⟨(eQ.symm q', eG.symm y :: L, R.headD 0, R.tail), ⟨q', f.p + mv true, update f.T f.p y⟩,
        by simp only [IntermediateMachine.step, hM]; rfl, by simp only [fstep, ht]; rfl, eQ.apply_symm_apply _, fun z => ?_⟩
      show update f.T f.p y (f.p + 1 + z) = _
      rw [cell_right q (eQ.symm q') L R x (eG.symm y) z]
      by_cases hz : z = -1
      · subst hz; simp
      · rw [update_of_ne (by omega), ite_eq_right hz, ← h.T, show f.p + 1 + z = f.p + (z + 1) by omega]
    | false =>
      refine .inr ⟨(eQ.symm q', L.tail, L.headD 0, eG.symm y :: R), ⟨q', f.p + mv false, update f.T f.p y⟩,
        by simp only [IntermediateMachine.step, hM]; rfl, by simp only [fstep, ht]; rfl, eQ.apply_symm_apply _, fun z => ?_⟩
      show update f.T f.p y (f.p + -1 + z) = _
      rw [cell_left q (eQ.symm q') L R x (eG.symm y) z]
      by_cases hz : z = 1
      · subst hz; simp
      · rw [update_of_ne (by omega), ite_eq_right hz, ← h.T, show f.p + -1 + z = f.p + (z + -1) by omega]

theorem Rel.halts {c : Cfg a b} {f} (h : Rel eQ eG c f) : Halts (mkTM eQ eG δ) c ↔ Hal (fstep (table δ)) f := by
  refine exists_congr fun n => ?_
  induction n generalizing c f with
  | zero =>
    rcases h.step δ with ⟨h1, h2⟩ | ⟨c', f', h1, h2, _⟩
    · exact ⟨fun _ => .stop h2, fun _ => .stop h1⟩
    · exact ⟨fun k => (by cases k with | stop k => rw [k] at h1; cases h1), fun k => (by cases k with | stop k => rw [k] at h2; cases h2)⟩
  | succ n ih =>
    rcases h.step δ with ⟨h1, h2⟩ | ⟨c', f', h1, h2, h3⟩
    · exact ⟨fun k => (by cases k with | next k _ => rw [k] at h1; cases h1), fun k => (by cases k with | next k _ => rw [k] at h2; cases h2)⟩
    · constructor
      · intro k; cases k with | next k k' => rw [h1] at k; cases k; exact .next h2 ((ih h3).1 k')
      · intro k; cases k with | next k k' => rw [h2] at k; cases k; exact .next h1 ((ih h3).2 k')

theorem Rel.red {c : Cfg a b} {f g} (h : Rel eQ eG c f) (r : Red (fstep (table δ)) f g) :
    ∃ c', Red (IntermediateMachine.step (mkTM eQ eG δ)) c c' ∧ Rel eQ eG c' g := by
  induction r with
  | refl => exact ⟨c, .refl, h⟩
  | tail _ s ih =>
    obtain ⟨c1, r, h1⟩ := ih
    rcases h1.step δ with ⟨_, h2⟩ | ⟨c', f', h3, h2, h4⟩
    · rw [h2] at s; cases s
    · rw [h2] at s; cases s; exact ⟨c', r.tail h3, h4⟩

/-! ### computable tests on a configuration -/
def wanted : Q S k → Sym k → Bool
  | .back _, x => x none
  | .seekI i _, x => x (some i)
  | .seekD i _, x => x (some i)
  | _, _ => true
def lft : Q S k → Bool
  | .back _ => true
  | _ => false
variable (eQ eG)
def deadC (c : Cfg a b) : Bool :=
  (c.2.2.1 :: bif lft (eQ c.1) then c.2.1 else c.2.2.2).all fun x => !wanted (eQ c.1) (eG x)

theorem deadC_iff (h0 : eG 0 = fun _ => false) {c : Cfg a b} {f} (h : Rel eQ eG c f) : deadC eQ eG c = true ↔ Dead f := by
  obtain ⟨q, p, T⟩ := f
  have hq : eQ c.1 = q := h.q
  have hT : ∀ x, T (p + x) = eG (cell c x) := h.T
  simp only [deadC, hq, List.all_eq_true, Bool.not_eq_true']
  have R : ∀ i, (∀ y ∈ c.2.2.1 :: c.2.2.2, eG y (some i) = false) ↔ ∀ x ≥ p, T x (some i) = false := by
    intro i
    rw [all_iff _ (fun y => eG y (some i)) (by simp [h0])]
    constructor
    · intro H x hx
      have := hT (x - p)
      rw [show p + (x - p) = x by omega] at this
      rw [this, cellR _ (by omega)]; exact H _
    · intro H m
      have := H (p + m) (by omega)
      rw [hT, cellR _ (by omega)] at this; simpa using this
  cases q with
  | back s =>
    show (∀ y ∈ c.2.2.1 :: c.2.1, eG y none = false) ↔ ∀ x ≤ p, T x none = false
    rw [all_iff _ (fun y => eG y none) (by simp [h0])]
    constructor
    · intro H x hx
      have := hT (x - p)
      rw [show p + (x - p) = x by omega] at this
      rw [this, cellL _ (by omega)]; exact H _
    · intro H m
      have := H (p + -(m : ℤ)) (by omega)
      rw [hT, cellL _ (by omega)] at this; simpa using this
  | seekI i s => exact R i
  | seekD i s => exact R i
  | bounce s => exact ⟨fun H => absurd (H _ (List.mem_cons_self ..)) (by simp [wanted]), fun H => H.elim⟩
  | putI i s => exact ⟨fun H => absurd (H _ (List.mem_cons_self ..)) (by simp [wanted]), fun H => H.elim⟩
  | putD i s => exact ⟨fun H => absurd (H _ (List.mem_cons_self ..)) (by simp [wanted]), fun H => H.elim⟩

variable [DecidableEq (Fin a)] (s0 : S) (n : Fin k)
def tourC (c : Cfg a b) : Bool :=
  (decide (c.1 = eQ.symm (.back s0)) && eG c.2.2.1 none) &&
    (List.finRange k).all fun i => (c.2.2.1 :: c.2.2.2).any fun x => eG x (some i)
def valC (c : Cfg a b) : ℕ := (c.2.2.1 :: c.2.2.2).findIdx fun x => eG x (some n)

theorem tourC_of (h0 : eG 0 = fun _ => false) {c : Cfg a b} {f} (h : Rel eQ eG c f) {r : Fin k → ℕ} (hF : F (s0, tot r) f) :
    tourC eQ eG s0 c = true := by
  have e0 : f.T f.p = eG c.2.2.1 := by have := h.T 0; rw [add_zero] at this; rw [this]; rfl
  simp only [tourC, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
  refine ⟨⟨?_, by rw [← e0]; exact hF.o⟩, fun i _ => ?_⟩
  · rw [Equiv.eq_symm_apply, h.q]; exact hF.q
  · by_contra H
    have H : ∀ y ∈ c.2.2.1 :: c.2.2.2, eG y (some i) = false := fun y hy => by
      by_contra hc; exact H ⟨y, hy, by simpa using hc⟩
    rw [all_iff _ (fun y => eG y (some i)) (by simp [h0])] at H
    have v := ((hF.r i (r i)).1 rfl).1
    rw [h.T, cellR _ (by omega)] at v
    have := H (r i)
    simp only [Int.toNat_natCast] at v
    rw [v] at this; cases this

theorem of_tourC (h0 : eG 0 = fun _ => false) {c : Cfg a b} {f} (h : Rel eQ eG c f) (ht : tourC eQ eG s0 c = true) :
    ∃ r, F (s0, tot r) f ∧ r n = valC eG n c := by
  have e0 : f.T f.p = eG c.2.2.1 := by have := h.T 0; rw [add_zero] at this; rw [this]; rfl
  simp only [tourC, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at ht
  obtain ⟨⟨h1, h2⟩, h3⟩ := ht
  have hq : f.q = .back s0 := by rw [← h.q, h1, eQ.apply_symm_apply]
  obtain ⟨q, p, T⟩ := f
  dsimp only at hq e0
  subst hq
  obtain ⟨r, hr⟩ := F.of_origin s0 p T (by rw [e0]; exact h2)
  have hT : ∀ m : ℕ, T (p + m) = eG ((c.2.2.1 :: c.2.2.2).getD m 0) := fun m => by
    have := h.T m; rw [cellR _ (by omega)] at this; simpa using this
  have hn : ∀ i, r i ≠ none := by
    intro i hi
    obtain ⟨y, hy, hv⟩ := h3 i (List.mem_finRange i)
    have H : ∀ m : ℕ, eG ((c.2.2.1 :: c.2.2.2).getD m 0) (some i) = false := fun m => by
      rw [← hT]; exact hr.none_iff i hi m
    rw [← all_iff _ (fun y => eG y (some i)) (by simp [h0])] at H
    rw [H y hy] at hv; cases hv
  obtain ⟨r', rfl⟩ := tot_of hn
  refine ⟨r', hr, ?_⟩
  refine ((hr.r n (r' n)).1 rfl).uniq (i := n) (T := T) (p := p) ?_
  obtain ⟨y, hy, hv⟩ := h3 n (List.mem_finRange n)
  have hl : valC eG n c < (c.2.2.1 :: c.2.2.2).length := List.findIdx_lt_length_of_exists ⟨y, hy, hv⟩
  refine ⟨?_, fun w hw => ?_⟩
  · rw [hT, List.getD_eq_getElem _ _ hl]; exact List.findIdx_getElem (w := hl)
  · rw [hT, List.getD_eq_getElem _ _ (hw.trans hl)]
    simpa using List.not_of_lt_findIdx hw
end transport

/-! ### computability -/
section prim
variable {a b : ℕ}
theorem step_prim (M : TM a b) : Primrec (step M) := by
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

variable {S : Type} {k : ℕ} (eQ : Fin a ≃ Q S k) (eG : Fin (b + 1) ≃ Sym k)
theorem hR_prim : Primrec fun c : Cfg a b => c.2.2.1 :: c.2.2.2 :=
  Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
theorem deadC_prim : Primrec (deadC (a := a) (b := b) eQ eG) := by
  have l : Primrec fun c : Cfg a b => c.2.2.1 :: bif lft (eQ c.1) then c.2.1 else c.2.2.2 :=
    Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.cond ((Primrec.dom_finite fun q => lft (eQ q)).comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  exact Primrec.list_all l (((Primrec.dom_finite fun z : Fin a × Fin (b + 1) => !wanted (eQ z.1) (eG z.2)).comp
    ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂)
theorem tourC_prim (s0 : S) : Primrec (tourC (a := a) (b := b) eQ eG s0) := by
  refine Primrec.and.comp ((Primrec.dom_finite fun z : Fin a × Fin (b + 1) =>
    decide (z.1 = eQ.symm (.back s0)) && eG z.2 none).comp
      (Primrec.fst.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))) ?_
  refine Primrec.list_all (p := fun (c : Cfg a b) (i : Fin k) => (c.2.2.1 :: c.2.2.2).any fun x => eG x (some i))
    (Primrec.const _) ?_
  exact Primrec.list_any (α := Cfg a b × Fin k) (hR_prim.comp Primrec.fst) (((Primrec.dom_finite fun z : Fin k × Fin (b + 1) => eG z.2 (some z.1)).comp
    ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)).to₂)
theorem valC_prim (n : Fin k) : Primrec (valC (a := a) (b := b) eG n) :=
  Primrec.list_findIdx hR_prim (((Primrec.dom_finite fun x => eG x (some n)).comp Primrec.snd).to₂)
end prim
end Mach
