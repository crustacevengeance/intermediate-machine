import IntermediateMachine.A4.Rows
/-! Properties of `price`; everything is primitive recursive; `ASet` is c.e. -/
namespace A4.Rows
open PoC (lg len)
variable {M : Mach}

theorem price_le (n t : ℕ) : price M n t ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => simp only [price]; split <;> omega

theorem price_step (n t : ℕ) : price M n t ≤ price M n (t + 1) := by
  have := price_le (M := M) n t
  simp only [price]; split <;> omega

theorem price_mono {n t t' : ℕ} (h : t ≤ t') : price M n t ≤ price M n t' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (price_step n _)

/-- After some tick, nothing changes any more in row `n`. -/
theorem limit (n : ℕ) : ∃ t0, ∀ t, t0 ≤ t → ¬ chg M n t := by
  classical
  have key : ∀ x, ∃ T, ∀ t, (M.h x 0 t = true ∧ ∀ t' < t, M.h x 0 t' = false) → t < T := by
    intro x
    by_cases h : ∃ t, M.h x 0 t = true
    · obtain ⟨T, hT⟩ := h
      refine ⟨T + 1, fun t ht => ?_⟩
      by_contra hlt
      have := ht.2 T (by omega)
      rw [hT] at this; exact absurd this (by simp)
    · exact ⟨0, fun t ht => absurd ⟨t, ht.1⟩ h⟩
  choose T hT using key
  refine ⟨(Finset.range (M.b n)).sup T, fun t ht hc => ?_⟩
  obtain ⟨x, hx, _, h1, h2⟩ := hc
  have := Finset.le_sup (f := T) (Finset.mem_range.2 hx)
  have := hT x t ⟨h1, h2⟩
  omega

theorem stable {n t0 : ℕ} (h : ∀ t, t0 ≤ t → ¬ chg M n t) {t : ℕ} (ht : t0 ≤ t) :
    price M n t = price M n t0 := by
  induction ht with
  | refl => exact rfl
  | @step s hs ih =>
    have hg := h s hs
    simp only [price, hg, ite_false]; exact ih

/-- A watched program that halts before tick `t` had already halted before the price. -/
theorem early {n x t t' : ℕ} (hx1 : M.w n x = true) (hx2 : x < M.b n) (ht : t' < t)
    (h : M.h x 0 t' = true) : ∃ t'' < price M n t, M.h x 0 t'' = true := by
  classical
  have hex : ∃ s, M.h x 0 s = true := ⟨t', h⟩
  have hmin : Nat.find hex ≤ t' := Nat.find_min' hex h
  have hc : chg M n (Nat.find hex) := ⟨x, hx2, hx1, Nat.find_spec hex, fun s hs => by
    have := Nat.find_min hex hs
    simpa using this⟩
  have e : price M n (Nat.find hex + 1) = Nat.find hex + 1 := by simp [price, hc]
  have := price_mono (M := M) (n := n) (show Nat.find hex + 1 ≤ t by omega)
  exact ⟨Nat.find hex, by omega, Nat.find_spec hex⟩

/-! ### Primitive recursiveness -/
theorem chg_prim (ok : M.OK) : PrimrecPred fun p : ℕ × ℕ => chg M p.1 p.2 := by
  have hx : ∀ {α : Type} [Primcodable α] {f g : α → ℕ} (b : Bool), Primrec f → Primrec g →
      PrimrecPred fun a => M.h (f a) 0 (g a) = b := fun b hf hg =>
    Primrec.eq.comp (ok.primh.comp (hf.pair ((Primrec.const 0).pair hg))) (Primrec.const b)
  have a1 : PrimrecPred fun a : ((ℕ × ℕ) × ℕ) × ℕ => M.h a.1.2 0 a.2 = false :=
    hx false (Primrec.snd.comp Primrec.fst) Primrec.snd
  have a2 : PrimrecPred fun a : (ℕ × ℕ) × ℕ => ∀ t' < a.1.2, M.h a.2 0 t' = false :=
    PoC.prim_forall_lt (P := fun (a : (ℕ × ℕ) × ℕ) t' => M.h a.2 0 t' = false) (f := fun a => a.1.2) a1
      (Primrec.snd.comp Primrec.fst)
  have a3 : PrimrecPred fun a : (ℕ × ℕ) × ℕ =>
      M.w a.1.1 a.2 = true ∧ M.h a.2 0 a.1.2 = true ∧ ∀ t' < a.1.2, M.h a.2 0 t' = false :=
    (Primrec.eq.comp (ok.primw.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)) (Primrec.const true)).and
      ((hx true Primrec.snd (Primrec.snd.comp Primrec.fst)).and a2)
  exact PoC.prim_exists_lt (P := fun (p : ℕ × ℕ) x =>
      M.w p.1 x = true ∧ M.h x 0 p.2 = true ∧ ∀ t' < p.2, M.h x 0 t' = false)
    (f := fun p => M.b p.1) a3 (ok.primb.comp Primrec.fst)

theorem price_prim (ok : M.OK) : Primrec₂ (price M) := by
  have step : Primrec₂ fun (n : ℕ) (q : ℕ × ℕ) => if chg M n q.1 then q.1 + 1 else q.2 :=
    Primrec.ite ((chg_prim ok).comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  refine (Primrec.nat_rec (f := fun _ : ℕ => 0) (Primrec.const 0) step).of_eq fun n t => ?_
  induction t with
  | zero => rfl
  | succ t ih => simp only [price] at *; rw [← ih]

theorem price1_prim (ok : M.OK) : Primrec fun q : ℕ × ℕ => price M q.1 (q.2 + 1) :=
  (price_prim ok).comp Primrec.fst (Primrec.succ.comp Primrec.snd)

theorem acts_prim (ok : M.OK) : PrimrecPred fun q : ℕ × ℕ => acts M q.1 q.2 :=
  Primrec.eq.comp (ok.primh.comp (Primrec.fst.pair ((Primrec.nat_sub.comp (price1_prim ok) (Primrec.const 1)).pair
    (Primrec.nat_sub.comp (Primrec.succ.comp Primrec.snd) (price1_prim ok))))) (Primrec.const true)

/-- `t` is the first tick at which row `n` acts. -/
def First (M : Mach) (n t : ℕ) : Prop := acts M n t ∧ ∀ t' < t, ¬ acts M n t'
instance (n t : ℕ) : Decidable (First M n t) := inferInstanceAs (Decidable (_ ∧ _))

theorem first_prim (ok : M.OK) : PrimrecPred fun q : ℕ × ℕ => First M q.1 q.2 :=
  (acts_prim ok).and (PoC.prim_forall_lt (P := fun (q : ℕ × ℕ) t => ¬ acts M q.1 t) (f := fun q => q.2)
    ((acts_prim ok).comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).not Primrec.snd)

theorem first_unique {n t t' : ℕ} (h : First M n t) (h' : First M n t') : t = t' := by
  rcases lt_trichotomy t t' with g | g | g
  · exact absurd h.1 (h'.2 t g)
  · exact g
  · exact absurd h'.1 (h.2 t' g)

theorem first_of_acts {n t : ℕ} (h : acts M n t) : ∃ t1 ≤ t, First M n t1 := by
  classical
  have hex : ∃ t, acts M n t := ⟨t, h⟩
  exact ⟨Nat.find hex, Nat.find_min' hex h, Nat.find_spec hex, fun t' h' => Nat.find_min hex h'⟩

theorem mem_iff (x : ℕ) : x ∈ ASet M ↔ ∃ t, First M x.unpair.1 t ∧ price M x.unpair.1 (t + 1) ≤ x.unpair.2 := by
  constructor
  · rintro ⟨t, ha, hp⟩
    obtain ⟨t1, h1, hF⟩ := first_of_acts ha
    exact ⟨t1, hF, (price_mono (Nat.succ_le_succ h1)).trans hp⟩
  · rintro ⟨t, hF, hp⟩; exact ⟨t, hF.1, hp⟩

theorem mem_pair (n m : ℕ) : Nat.pair n m ∈ ASet M ↔ ∃ t, acts M n t ∧ price M n (t + 1) ≤ m := by
  show (∃ t, _) ↔ _
  rw [Nat.unpair_pair]

/-- `ASet` is c.e. -/
theorem ASet_re (ok : M.OK) : REPred (· ∈ ASet M) := by
  have n : Primrec fun p : ℕ × ℕ => p.1.unpair.1 := Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
  have m : Primrec fun p : ℕ × ℕ => p.1.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
  have h : PrimrecPred fun p : ℕ × ℕ => acts M p.1.unpair.1 p.2 ∧ price M p.1.unpair.1 (p.2 + 1) ≤ p.1.unpair.2 :=
    ((acts_prim ok).comp (n.pair Primrec.snd)).and
      (Primrec.nat_le.comp ((price1_prim ok).comp (n.pair Primrec.snd)) m)
  exact PoC.re_exists (P := fun (x : ℕ) t => acts M x.unpair.1 t ∧ price M x.unpair.1 (t + 1) ≤ x.unpair.2) h

end A4.Rows
