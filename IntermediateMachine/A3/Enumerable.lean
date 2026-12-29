import IntermediateMachine.A3.Rows
/-! Properties of `cnt` and `price`; everything is primitive recursive; `ASet` is c.e. -/
namespace A3.Rows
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

theorem cnt_mono {n t t' : ℕ} (h : t ≤ t') : cnt M n t ≤ cnt M n t' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => refine ih.trans ?_; simp only [cnt]; split <;> omega

/-- Same number of changes: same price. -/
theorem price_of_cnt_add (n t : ℕ) : ∀ d, cnt M n t = cnt M n (t + d) → price M n t = price M n (t + d) := by
  intro d
  induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro hc
    have h1 : cnt M n t ≤ cnt M n (t + d) := cnt_mono (by omega)
    by_cases hg : chg M n (t + d)
    · have : cnt M n (t + d + 1) = cnt M n (t + d) + 1 := by simp [cnt, hg]
      rw [← Nat.add_assoc] at hc
      omega
    · have e1 : cnt M n (t + d + 1) = cnt M n (t + d) := by simp [cnt, hg]
      have e2 : price M n (t + d + 1) = price M n (t + d) := by simp [price, hg]
      rw [← Nat.add_assoc] at hc ⊢
      rw [e2]; exact ih (by omega)

theorem price_of_cnt {n t t' : ℕ} (h : t ≤ t') (hc : cnt M n t = cnt M n t') : price M n t = price M n t' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact price_of_cnt_add n t d hc

theorem price_of_cnt' {n t t' : ℕ} (hc : cnt M n t = cnt M n t') : price M n t = price M n t' := by
  rcases le_total t t' with h | h
  · exact price_of_cnt h hc
  · exact (price_of_cnt h hc.symm).symm

/-- After some tick, nothing changes any more in row `n`. -/
theorem limit (n : ℕ) : ∃ t0, ∀ t, t0 ≤ t → ¬ chg M n t := by
  classical
  have key : ∀ x, ∃ T, ∀ t, (M.hx x t = true ∧ ∀ t' < t, M.hx x t' = false) → t < T := by
    intro x
    by_cases h : ∃ t, M.hx x t = true
    · obtain ⟨T, hT⟩ := h
      refine ⟨T + 1, fun t ht => ?_⟩
      by_contra hlt
      have := ht.2 T (by omega)
      rw [hT] at this; exact absurd this (by simp)
    · exact ⟨0, fun t ht => absurd ⟨t, ht.1⟩ h⟩
  choose T hT using key
  refine ⟨(Finset.range (2 ^ (D n + 1))).sup T, fun t ht hc => ?_⟩
  obtain ⟨x, hx, _, h1, h2⟩ := hc
  have := Finset.le_sup (f := T) (Finset.mem_range.2 hx)
  have := hT x t ⟨h1, h2⟩
  omega

theorem stable {n t0 : ℕ} (h : ∀ t, t0 ≤ t → ¬ chg M n t) {t : ℕ} (ht : t0 ≤ t) :
    cnt M n t = cnt M n t0 ∧ price M n t = price M n t0 := by
  induction ht with
  | refl => exact ⟨rfl, rfl⟩
  | @step s hs ih =>
    have hg := h s hs
    simp only [cnt, price, hg, ite_false]; exact ih

/-- A watched program that halts before tick `t` had already halted before the price. -/
theorem early {n x t t' : ℕ} (hx1 : 2 ^ D n ≤ x) (hx2 : x < 2 ^ (D n + 1)) (ht : t' < t)
    (h : M.hx x t' = true) : ∃ t'' < price M n t, M.hx x t'' = true := by
  classical
  have hex : ∃ s, M.hx x s = true := ⟨t', h⟩
  have hmin : Nat.find hex ≤ t' := Nat.find_min' hex h
  have hc : chg M n (Nat.find hex) := ⟨x, hx2, hx1, Nat.find_spec hex, fun s hs => by
    have := Nat.find_min hex hs
    simpa using this⟩
  have e : price M n (Nat.find hex + 1) = Nat.find hex + 1 := by simp [price, hc]
  have := price_mono (M := M) (n := n) (show Nat.find hex + 1 ≤ t by omega)
  exact ⟨Nat.find hex, by omega, Nat.find_spec hex⟩

/-! ### Primitive recursiveness -/
theorem D_prim : Primrec D := (PoC.prim_pow 2).comp PoC.lg_prim

theorem chg_prim (ok : M.OK) : PrimrecPred fun p : ℕ × ℕ => chg M p.1 p.2 := by
  have hx : ∀ {α : Type} [Primcodable α] {f g : α → ℕ} (b : Bool), Primrec f → Primrec g →
      PrimrecPred fun a => M.hx (f a) (g a) = b := fun b hf hg =>
    Primrec.eq.comp (ok.primx.comp (hf.pair hg)) (Primrec.const b)
  have a1 : PrimrecPred fun a : ((ℕ × ℕ) × ℕ) × ℕ => M.hx a.1.2 a.2 = false :=
    hx false (Primrec.snd.comp Primrec.fst) Primrec.snd
  have a2 : PrimrecPred fun a : (ℕ × ℕ) × ℕ => ∀ t' < a.1.2, M.hx a.2 t' = false :=
    PoC.prim_forall_lt (P := fun (a : (ℕ × ℕ) × ℕ) t' => M.hx a.2 t' = false) (f := fun a => a.1.2) a1
      (Primrec.snd.comp Primrec.fst)
  have d : Primrec fun a : (ℕ × ℕ) × ℕ => D a.1.1 := D_prim.comp (Primrec.fst.comp Primrec.fst)
  have a3 : PrimrecPred fun a : (ℕ × ℕ) × ℕ =>
      2 ^ D a.1.1 ≤ a.2 ∧ M.hx a.2 a.1.2 = true ∧ ∀ t' < a.1.2, M.hx a.2 t' = false :=
    (Primrec.nat_le.comp ((PoC.prim_pow 2).comp d) Primrec.snd).and
      ((hx true Primrec.snd (Primrec.snd.comp Primrec.fst)).and a2)
  exact PoC.prim_exists_lt (P := fun (p : ℕ × ℕ) x =>
      2 ^ D p.1 ≤ x ∧ M.hx x p.2 = true ∧ ∀ t' < p.2, M.hx x t' = false)
    (f := fun p => 2 ^ (D p.1 + 1)) a3
    ((PoC.prim_pow 2).comp (Primrec.succ.comp (D_prim.comp Primrec.fst)))

theorem cnt_prim (ok : M.OK) : Primrec₂ (cnt M) := by
  have step : Primrec₂ fun (n : ℕ) (q : ℕ × ℕ) => if chg M n q.1 then q.2 + 1 else q.2 :=
    Primrec.ite ((chg_prim ok).comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  refine (Primrec.nat_rec (f := fun _ : ℕ => 0) (Primrec.const 0) step).of_eq fun n t => ?_
  induction t with
  | zero => rfl
  | succ t ih => simp only [cnt] at *; rw [← ih]

theorem price_prim (ok : M.OK) : Primrec₂ (price M) := by
  have step : Primrec₂ fun (n : ℕ) (q : ℕ × ℕ) => if chg M n q.1 then q.1 + 1 else q.2 :=
    Primrec.ite ((chg_prim ok).comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  refine (Primrec.nat_rec (f := fun _ : ℕ => 0) (Primrec.const 0) step).of_eq fun n t => ?_
  induction t with
  | zero => rfl
  | succ t ih => simp only [price] at *; rw [← ih]

theorem acts_prim (ok : M.OK) : PrimrecPred fun q : ℕ × ℕ => acts M q.1 q.2 := by
  have c : Primrec fun q : ℕ × ℕ => cnt M q.1 q.2 := (cnt_prim ok).comp Primrec.fst Primrec.snd
  have p : Primrec fun q : ℕ × ℕ => price M q.1 q.2 := (price_prim ok).comp Primrec.fst Primrec.snd
  exact Primrec.eq.comp (ok.primf.comp (Primrec.fst.pair (c.pair (Primrec.nat_sub.comp Primrec.snd p))))
    (Primrec.const true)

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

theorem mem_iff (x : ℕ) : x ∈ ASet M ↔ ∃ t, First M x.unpair.1 t ∧ price M x.unpair.1 t ≤ x.unpair.2 := by
  constructor
  · rintro ⟨t, ha, hp⟩
    obtain ⟨t1, h1, hF⟩ := first_of_acts ha
    exact ⟨t1, hF, (price_mono h1).trans hp⟩
  · rintro ⟨t, hF, hp⟩; exact ⟨t, hF.1, hp⟩

theorem mem_pair (n m : ℕ) : Nat.pair n m ∈ ASet M ↔ ∃ t, acts M n t ∧ price M n t ≤ m := by
  show (∃ t, _) ↔ _
  rw [Nat.unpair_pair]

/-- `ASet` is c.e. -/
theorem ASet_re (ok : M.OK) : REPred (· ∈ ASet M) := by
  have n : Primrec fun p : ℕ × ℕ => p.1.unpair.1 := Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
  have m : Primrec fun p : ℕ × ℕ => p.1.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
  have h : PrimrecPred fun p : ℕ × ℕ => acts M p.1.unpair.1 p.2 ∧ price M p.1.unpair.1 p.2 ≤ p.1.unpair.2 :=
    ((acts_prim ok).comp (n.pair Primrec.snd)).and
      (Primrec.nat_le.comp ((price_prim ok).comp n Primrec.snd) m)
  exact PoC.re_exists (P := fun (x : ℕ) t => acts M x.unpair.1 t ∧ price M x.unpair.1 t ≤ x.unpair.2) h

end A3.Rows
