import IntermediateMachine.M16x12.Climb
import IntermediateMachine.M16x12.Facts8
import IntermediateMachine.M16x12.Check8
import IntermediateMachine.M16x12.Elimination
/-! With a fixed border, the cells left of it finally contain only `_`, `f`, `g`, `i`, `*`. -/

namespace M16x12.F
open IntermediateMachine

structure Bd (q : ℕ → Fin 16) (h : ℕ → ℤ) (t : ℕ → ℤ → Fin 12) (p : ℤ) : Prop where
  p_ : ∀ n, StepAt q h t n
  k : ∀ n, t n p = 8 ∨ t n p = 10
  o : ∀ n, q n = 14 → p ≤ h n
  a : ∀ n, q n = 0 → p < h n
  ov : ∀ n, Ov q h t n → h n = p
  i : ∀ n, ∃ m, n ≤ m ∧ Ov q h t m
  f : ∀ n, ∃ a b, a < h n ∧ h n < b ∧ (∀ x, x < a → t n x = 0) ∧ ∀ x, b < x → t n x = 0
variable {q : ℕ → Fin 16} {h : ℕ → ℤ} {t : ℕ → ℤ → Fin 12} {p : ℤ}

theorem Bd.shift (g : Bd q h t p) (k : ℕ) : Bd (fun n => q (n + k)) (fun n => h (n + k)) (fun n => t (n + k)) p where
  p_ n := by have := g.p_ (n + k); unfold StepAt at *; beta_reduce; rw [show n + 1 + k = n + k + 1 by omega]; exact this
  k n := g.k _
  o n := g.o _
  a n := g.a _
  ov n hn := g.ov (n + k) hn
  i n := by
    obtain ⟨m, h1, h2⟩ := g.i (n + k)
    exact ⟨m - k, by omega, by unfold Ov; simp only [show m - k + k = m by omega]; exact h2⟩
  f n := g.f _

theorem Bd.j (g : Bd q h t p) (n : ℕ) : ¬ (h n = p ∧ q n = 9 ∧ t n (h n) = 8) := by
  rintro ⟨h1, h2, h3⟩
  obtain ⟨y, m, e, ht, _⟩ := g.p_ n
  rw [h2, h3] at e
  have hy : (6 : Fin 12) = y := by have := Option.some.inj e; simp only [Prod.mk.injEq] at this; exact this.1
  have := ht p
  rw [ite_eq_left h1.symm, ← hy] at this
  rcases g.k (n + 1) with k | k <;> rw [this] at k <;> exact absurd k (by decide)

theorem Bd.right (g : Bd q h t p) (n : ℕ) : ∃ m, n < m ∧ p < h m := by
  obtain ⟨m, h1, h2⟩ := g.i n
  obtain ⟨y, m', e, _, hh⟩ := g.p_ m
  rw [h2.1, h2.2] at e
  have hm : true = m' := by have := Option.some.inj e; simp only [Prod.mk.injEq] at this; exact this.2.1
  rw [← hm, ite_eq_left rfl, g.ov m h2] at hh
  exact ⟨m + 1, by omega, by omega⟩

theorem Bd.flip (g : Bd q h t p) (n : ℕ) : ∃ m, n ≤ m ∧ h m = p ∧ q m = 12 ∧ t m (h m) = 8 := by
  have tab : ∀ (q : Fin 16) y m p, M q 8 = some (y, m, p) → y = 10 → q = 12 := by decide +kernel
  obtain ⟨n1, h1, h2⟩ := g.i n
  obtain ⟨y, m', e, ht, _⟩ := g.p_ n1
  rw [h2.1, h2.2] at e
  have hy : (8 : Fin 12) = y := by have := Option.some.inj e; simp only [Prod.mk.injEq] at this; exact this.1
  have e8 : t (n1 + 1) p = 8 := by rw [ht, ite_eq_left (g.ov n1 h2).symm, hy]
  obtain ⟨n2, h3, h4⟩ := g.i (n1 + 1)
  have e10 : t n2 p = 10 := by rw [← g.ov n2 h4]; exact h4.2
  obtain ⟨m, j1, j2, j3⟩ := least (P := fun m => t m p = 10) (n1 + 1) ⟨n2, h3, e10⟩
  have hm : m ≠ n1 + 1 := fun e => by rw [e, e8] at j2; exact absurd j2 (by decide)
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have k8 : t m p = 8 := (g.k m).resolve_right (j3 m (by omega) (by omega))
  obtain ⟨y, m', e, ht, _⟩ := g.p_ m
  have h5 := ht p
  by_cases hx : p = h m
  · rw [ite_eq_left hx, j2] at h5
    rw [← hx, k8] at e
    exact ⟨m, by omega, hx.symm, tab _ _ _ _ e h5.symm, by rw [← hx]; exact k8⟩
  · rw [ite_eq_right hx, k8] at h5
    rw [h5] at j2; exact absurd j2 (by decide)

theorem Bd.dies (g : Bd q h t p) {n : ℕ} {x : ℤ} (hx : x < p) (h0 : t n x = 10) : ∀ d, t (n + d) x = 10 := by
  intro d
  induction d with
  | zero => exact h0
  | succ d ih =>
    obtain ⟨y, m', e, ht, _⟩ := g.p_ (n + d)
    show t (n + d + 1) x = 10
    rw [ht]
    by_cases hx2 : x = h (n + d)
    · rw [ite_eq_left hx2]
      rw [← hx2, ih] at e
      exact v6 _ (fun h14 => by have := g.o _ h14; omega) _ _ _ e
    · rw [ite_eq_right hx2]; exact ih

def tz (z p x : ℤ) : ℕ := if x < z then 0 else if x = z then 1 else if x < p then 2 else if x = p then 3 else 4
section
variable {z x : ℤ}
theorem tz0 (h : x < z) : tz z p x = 0 := by unfold tz; rw [ite_eq_left h]
theorem tz1 : tz z p z = 1 := by unfold tz; rw [ite_eq_right (by omega), ite_eq_left rfl]
theorem tz2 (h1 : z < x) (h2 : x < p) : tz z p x = 2 := by unfold tz; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem tz3 (h1 : z < p) : tz z p p = 3 := by unfold tz; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
theorem tz4 (h1 : z < p) (h2 : p < x) : tz z p x = 4 := by
  unfold tz; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem tz_lt : tz z p x < 5 := by unfold tz; split; omega; split; omega; split; omega; split <;> omega
theorem tz_nx (h1 : z < p) : (tz z p x, tz z p (x + 1)) ∈ [(0, 0), (0, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 4), (4, 4)] := by
  rcases Int.lt_trichotomy x z with h | h | h
  · by_cases h2 : x + 1 = z
    · rw [tz0 h, h2, tz1]; decide
    · rw [tz0 h, tz0 (by omega)]; decide
  · subst h
    by_cases h2 : x + 1 = p
    · rw [tz1, h2, tz3 h1]; decide
    · rw [tz1, tz2 (by omega) (by omega)]; decide
  · rcases Int.lt_trichotomy x p with h3 | h3 | h3
    · by_cases h2 : x + 1 = p
      · rw [tz2 h h3, h2, tz3 h1]; decide
      · rw [tz2 h h3, tz2 (by omega) (by omega)]; decide
    · subst h3; rw [tz3 h1, tz4 h1 (by omega)]; decide
    · rw [tz4 h1 h3, tz4 h1 (by omega)]; decide

theorem tz_inv (h1 : z < p) : (tz z p x < 3 → x < p) ∧ (tz z p x = 2 → z < x ∧ x < p) ∧ (tz z p x = 3 → x = p) := by
  rcases Int.lt_trichotomy x z with h | h | h
  · rw [tz0 h]; exact ⟨fun _ => by omega, fun h => by omega, fun h => by omega⟩
  · subst h; rw [tz1]; exact ⟨fun _ => by omega, fun h => by omega, fun h => by omega⟩
  · rcases Int.lt_trichotomy x p with h3 | h3 | h3
    · rw [tz2 h h3]; exact ⟨fun _ => by omega, fun _ => ⟨h, h3⟩, fun h => by omega⟩
    · subst h3; rw [tz3 h1]; exact ⟨fun h => by omega, fun h => by omega, fun _ => rfl⟩
    · rw [tz4 h1 h3]; exact ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩
end

def Nm (h : ℕ → ℤ) (t : ℕ → ℤ → Fin 12) (p z : ℤ) (n : ℕ) : Prop :=
  z < p ∧ p < h n ∧ fo (t n z) = true ∧ ∀ x, z < x → x < p → fo (t n x) = false

theorem elt_lt {l : ℕ} (h1 : l < bpNL ∨ l = 127) (h2 : elt bpNorm l = true ∨ elt bpClean l = true ∨ elt bpDead l = true ∨ elt clR l = true) : l < 73 := f7 l h1 h2
theorem dL_dom : ∀ (t : Fin 5) (s : Fin 12) (l : Fin 73), (bp 0).dL t.val s.val l.val < bpNL ∨ (bp 0).dL t.val s.val l.val = 127 := by decide +kernel

theorem inv_start {I : ℕ} (hI : stOk I = true) (g : Bd q h t p) {z : ℤ} {n : ℕ} (hn : Nm h t p z n) :
    ∃ cL cR, (bp I).Inv (tz z p) (q n) (h n) (t n) cL cR := by
  obtain ⟨h1, h2, h3, h4⟩ := hn
  obtain ⟨cL, pL, eL⟩ := exL (fun x c => if x < h n then (bp 0).dL (tz z p x) (t n x).val c else 2)
    (fun x c => (x ≤ z → c = 0) ∧ (z < x → x ≤ p → c < 73 ∧ elt bpNorm c = true) ∧ (p < x → c < 73 ∧ elt clR c = true)) z 0
    (fun x hx => ⟨fun _ => rfl, fun h => by omega, fun h => by omega⟩)
    (fun x hx => by rw [ite_eq_left (by omega), tz0 hx]; exact (f1 _).1)
    (fun x c hx hc => by
      refine ⟨fun h => by omega, fun k1 k2 => ?_, fun k1 => ?_⟩
      · rw [ite_eq_left (by omega)]
        by_cases hz : x = z
        · subst hz
          rw [tz1, hc.1 (Int.le_refl _)]
          have := (f2 (t n x)).1 h3
          exact ⟨elt_lt (dL_dom 1 _ 0) (.inl this), this⟩
        · obtain ⟨c1, c2⟩ := hc.2.1 (by omega) (by omega)
          rw [tz2 (by omega) (by omega)]
          have := ((f2 (t n x)).2 ⟨c, c1⟩ c2).1 (h4 x (by omega) (by omega))
          exact ⟨elt_lt (dL_dom 2 _ ⟨c, c1⟩) (.inl this), this⟩
      · by_cases hz : x < h n
        · rw [ite_eq_left hz]
          by_cases hp : x = p
          · obtain ⟨c1, c2⟩ := hc.2.1 (by omega) (by omega)
            have := ((f2 (t n x)).2 ⟨c, c1⟩ c2).2 (by rw [hp]; exact g.k n)
            rw [show tz z p x = 3 by rw [hp]; exact tz3 h1]
            exact ⟨elt_lt (dL_dom 3 _ ⟨c, c1⟩) (.inr (.inr (.inr this))), this⟩
          · obtain ⟨c1, c2⟩ := hc.2.2 (by omega)
            have := (f3 (t n x) ⟨c, c1⟩ c2).1
            rw [tz4 h1 (by omega)]
            exact ⟨elt_lt (dL_dom 4 _ ⟨c, c1⟩) (.inr (.inr (.inr this))), this⟩
        · rw [ite_eq_right hz]; exact ⟨by omega, by decide⟩)
  refine ⟨cL, fun _ => 0, fun x _ => ?_, fun x _ => by show 0 < bpNR; decide, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · show cL x < 73
    rcases Int.lt_or_le z x with k | k
    · rcases Int.lt_or_le p x with k2 | k2
      · exact ((pL x).2.2 k2).1
      · exact ((pL x).2.1 k k2).1
    · rw [(pL x).1 k]; omega
  · rw [eL x, ite_eq_left hx]; rfl
  · rw [tz4 h1 (by omega)]; exact ((f1 _).2).symm
  · rw [tz4 h1 h2]
    unfold stOk at hI
    rw [List.all_eq_true] at hI
    have c := hI _ (List.mem_range.2 (q n).isLt)
    rw [List.all_eq_true] at c
    have c := c _ (List.mem_range.2 (t n (h n)).isLt)
    rw [List.all_eq_true] at c
    refine c _ ?_
    have := ((pL (h n)).2.2 h2).2
    unfold elt at this
    rw [List.any_eq_true] at this
    obtain ⟨y, k1, k2⟩ := this
    rw [Nat.eq_of_beq_eq_true k2]; exact k1

theorem down {cL : ℤ → ℕ} {f : ℤ → ℕ → ℕ} {H : ℤ} (P Q : ℤ → ℕ → Prop) (eL : ∀ x, x < H → cL (x + 1) = f x (cL x))
    (st : ∀ x c, x < H → c = cL x → P (x + 1) (f x c) → P x c ∧ Q x c) (h0 : P H (cL H)) : ∀ (k : ℕ) x, H - x = k → P x (cL x) ∧ (x < H → Q x (cL x)) := by
  intro k
  induction k with
  | zero => intro x hx; rw [show x = H by omega]; exact ⟨h0, fun h => by omega⟩
  | succ k ih =>
    intro x hx
    have := (ih (x + 1) (by omega)).1
    rw [eL x (by omega)] at this
    have := st x _ (by omega) rfl this
    exact ⟨this.1, fun _ => this.2⟩

theorem row_mem {I q s t l r : ℕ} (h : (bp I).mem q s t l r = true) : Nat.beq ((bp I).row q s t l) 0 = false := by
  apply Bool.eq_false_iff.2
  intro hb
  unfold AutR.mem at h
  rw [Nat.eq_of_beq_eq_true hb] at h; simp [Aut.bit] at h

theorem norm_read {I : ℕ} (hI : rOk I = true) {z : ℤ} (hz : z < p) {n : ℕ} {cL cR} (hp : p < h n) (i : (bp I).Inv (tz z p) (q n) (h n) (t n) cL cR) : Nm h t p z n := by
  have hl : elt clR (cL (h n)) = true := by
    have im := i.m
    rw [tz4 hz hp] at im
    unfold rOk at hI
    rw [List.all_eq_true] at hI
    have c := hI _ (List.mem_range.2 (q n).isLt)
    rw [List.all_eq_true] at c
    have c := c _ (List.mem_range.2 (t n (h n)).isLt)
    rw [List.all_eq_true] at c
    have c := c _ (List.mem_range.2 (i.bL _ (Int.le_refl _)))
    rw [row_mem im, Bool.or_false] at c; exact c
  have key := down (cL := cL) (f := fun x c => (bp 0).dL (tz z p x) (t n x).val c) (H := h n)
    (fun x c => (p < x → elt clR c = true) ∧ (z < x → x ≤ p → elt bpNorm c = true)) (fun x c => (z < x → x < p → fo (t n x) = false) ∧ (x = z → fo (t n x) = true))
    i.eL (fun x c hx hc hP => by
      have bc : c < 73 := by rw [hc]; exact i.bL x (by omega)
      have F := f4 (t n x) ⟨c, bc⟩
      refine ⟨⟨fun k => ?_, fun k1 k2 => ?_⟩, fun k1 k2 => ?_, fun k => ?_⟩
      · have := hP.1 (by omega); rw [tz4 hz k] at this; exact F.1 this
      · by_cases k3 : x = p
        · have := hP.1 (by omega); rw [k3, tz3 hz, ← k3] at this; exact F.2.1 this
        · have := hP.2 (by omega) (by omega); rw [tz2 k1 (by omega)] at this; exact (F.2.2.1 this).2
      · have := hP.2 (by omega) (by omega); rw [tz2 k1 k2] at this; exact (F.2.2.1 this).1
      · have := hP.2 (by omega) (by omega); rw [k, tz1, ← k] at this; exact F.2.2.2 this) ⟨fun _ => hl, fun k1 k2 => by omega⟩
  refine ⟨hz, hp, ?_, fun x k1 k2 => ?_⟩
  · exact ((key (h n - z).toNat z (by omega)).2 (by omega)).2 rfl
  · exact ((key (h n - x).toNat x (by omega)).2 (by omega)).1 k1 k2

def Clean (q : ℕ → Fin 16) (h : ℕ → ℤ) (t : ℕ → ℤ → Fin 12) (p z : ℤ) (n : ℕ) : Prop :=
  h n = p ∧ t n p = 10 ∧ (q n = 12 ∨ q n = 15) ∧ ∀ x, z ≤ x → x < p → fo (t n x) = false

def Dead (h : ℕ → ℤ) (t : ℕ → ℤ → Fin 12) (p : ℤ) (n : ℕ) : Prop :=
  h n = p ∧ t n p = 10 ∧ ∃ v, v < p ∧ fo (t n v) = true ∧ t n v ≠ 10 ∧ ∀ x, v < x → x < p → t n x = 6 ∨ t n x = 7 ∨ t n x = 11

theorem oka_run {I : ℕ} (hI : tOk I = true) (g : Bd q h t p) {z : ℤ} (hz : z < p) {n : ℕ} (hT : ¬ (Clean q h t p z n ∨ Dead h t p n)) {cL cR}
    (i : (bp I).Inv (tz z p) (q n) (h n) (t n) cL cR) : oka (q n).val (t n (h n)).val (tz z p (h n)) (cL (h n)) (cR (h n)) = true := by
  unfold oka
  rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true']
  constructor
  · apply Bool.eq_false_iff.2
    intro hb
    rw [Bool.and_eq_true, Bool.or_eq_true] at hb
    have k := (tz_inv hz).1 (Nat.le_of_ble_eq_true hb.1)
    rcases hb.2 with hb | hb
    · have := g.o n (Fin.ext (Nat.eq_of_beq_eq_true hb)); omega
    · have := g.a n (Fin.ext (Nat.eq_of_beq_eq_true hb)); omega
  · apply Bool.eq_false_iff.2
    intro hb
    rw [Bool.and_eq_true] at hb
    have hp := (tz_inv hz).2.2 (Nat.eq_of_beq_eq_true hb.1)
    have q0 : Nat.beq (q n).val 0 = false := by
      apply Bool.eq_false_iff.2; intro k
      have := g.a n (Fin.ext (Nat.eq_of_beq_eq_true k)); omega
    have q9 : (Nat.beq (q n).val 9 && Nat.beq (t n (h n)).val 8) = false := by
      apply Bool.eq_false_iff.2; intro k
      rw [Bool.and_eq_true] at k
      exact g.j n ⟨hp, Fin.ext (Nat.eq_of_beq_eq_true k.1), Fin.ext (Nat.eq_of_beq_eq_true k.2)⟩
    rw [q0, q9, Bool.false_or, Bool.false_or] at hb
    have im := i.m
    rw [show tz z p (h n) = 3 by rw [hp]; exact tz3 hz] at im
    unfold tOk at hI
    rw [List.all_eq_true] at hI
    have c := hI _ (List.mem_range.2 (q n).isLt)
    rw [List.all_eq_true] at c
    have c := c _ (List.mem_range.2 (t n (h n)).isLt)
    simp only [q0, q9, Bool.false_or, Bool.cond_false] at c
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at c
    have mm : ∀ {L : List ℕ} {x}, elt L x = true → x ∈ L := by
      intro L x k; unfold elt at k; rw [List.any_eq_true] at k
      obtain ⟨y, k1, k2⟩ := k; rw [Nat.eq_of_beq_eq_true k2]; exact k1
    rcases Eq.mp (Bool.or_eq_true _ _) hb.2 with k | k
    ·
      have c := c.1 _ (mm k)
      rw [row_mem im, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at c
      have key := down (cL := cL) (f := fun x c => (bp 0).dL (tz z p x) (t n x).val c) (H := h n)
        (fun x c => z < x → elt bpClean c = true) (fun x _ => z ≤ x → fo (t n x) = false)
        i.eL (fun x c hx hc hP => by
          have bc : c < 73 := by rw [hc]; exact i.bL x (by omega)
          have F := f5 (t n x) ⟨c, bc⟩
          refine ⟨fun k1 => ?_, fun k1 => ?_⟩
          · have := hP (by omega); rw [tz2 k1 (by omega)] at this; exact (F.1 this).2
          · by_cases k3 : x = z
            · have := hP (by omega); rw [k3, tz1, ← k3] at this; exact F.2 this
            · have := hP (by omega); rw [tz2 (by omega) (by omega)] at this; exact (F.1 this).1) (fun _ => k)
      refine hT (.inl ⟨hp, by rw [← hp]; exact Fin.ext (Nat.eq_of_beq_eq_true c.1), c.2.imp (fun h => Fin.ext (Nat.eq_of_beq_eq_true h)) fun h => Fin.ext (Nat.eq_of_beq_eq_true h), fun x k1 k2 => ?_⟩)
      exact (key (h n - x).toNat x (by omega)).2 (by omega) k1
    ·
      have c := c.2 _ (mm k)
      rw [row_mem im, Bool.false_or] at c
      refine hT (.inr ⟨hp, by rw [← hp]; exact Fin.ext (Nat.eq_of_beq_eq_true c), ?_⟩)
      have find : ∀ (k : ℕ) x, x - z = k → x ≤ p → elt bpDead (cL x) = true → (∀ y, x ≤ y → y < p → t n y = 6 ∨ t n y = 7 ∨ t n y = 11) → z < x →
          ∃ v, v < p ∧ fo (t n v) = true ∧ t n v ≠ 10 ∧ ∀ x, v < x → x < p → t n x = 6 ∨ t n x = 7 ∨ t n x = 11 := by
        intro k
        induction k with
        | zero => intro x k1 _ _ _ k5; omega
        | succ k ih =>
          intro x k1 k2 k3 k4 k5
          have e := i.eL (x - 1) (by omega)
          rw [show x - 1 + 1 = x by omega] at e
          rw [e] at k3
          have F := f6 (t n (x - 1)) ⟨cL (x - 1), i.bL _ (by omega)⟩
          by_cases k6 : x - 1 = z
          · rw [show tz z p (x - 1) = 1 by rw [k6]; exact tz1] at k3
            exact absurd (k3.symm.trans F.2) (by decide)
          · rw [tz2 (by omega) (by omega)] at k3
            rcases F.1 k3 with ⟨j1, j2⟩ | ⟨j1, j2⟩
            · exact ⟨x - 1, by omega, j1, j2, fun y a1 a2 => k4 y (by omega) a2⟩
            · refine ih (x - 1) (by omega) (by omega) j2 (fun y a1 a2 => ?_) (by omega)
              by_cases a3 : y = x - 1
              · rw [a3]; exact j1
              · exact k4 y (by omega) a2
      exact find (p - z).toNat p (by omega) (Int.le_refl _) (by rw [← hp]; exact k) (fun y _ _ => by omega) hz

theorem dead_abs (g : Bd q h t p) {n : ℕ} (hd : Dead h t p n) : False := by
  obtain ⟨hp, h10, v, hv, v1, v2, v3⟩ := hd
  have i0 : ∃ cL cR, de.Inv (tz v p) (q n) (h n) (t n) cL cR := by
    refine ⟨fun x => if x ≤ v then 0 else 1, fun _ => 0, fun x _ => ?_, fun _ _ => by decide, fun x hx => ?_, fun x hx => ?_, ?_⟩
    · show (if x ≤ v then 0 else 1) < 2
      split <;> omega
    · show (if x + 1 ≤ v then 0 else 1) = de.dL _ _ (if x ≤ v then 0 else 1)
      rcases Int.lt_trichotomy x v with k | k | k
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), tz0 k]; exact ((k1 _).1).symm
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), k, tz1]; exact ((k1 _).2.1 ⟨v1, v2⟩).symm
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), tz2 k (by omega)]; exact ((k1 _).2.2.1 (v3 x k (by omega))).symm
    · rw [tz4 hv (by omega)]; exact ((k1 _).2.2.2).symm
    · show de.mem _ _ _ (if h n ≤ v then 0 else 1) 0 = true
      rw [ite_eq_right (by omega), hp, h10, tz3 hv]; exact k2 _
  obtain ⟨m, m1, m2, m3, m4⟩ := g.flip n
  obtain ⟨cL, cR, i⟩ := Aut.inv_until de_chk (fun _ => tz_lt) (fun _ => tz_nx hv) (fun n _ => g.p_ n) i0 m m1 (fun k _ _ cL cR i => by
    unfold okq
    rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true']
    constructor
    · apply Bool.eq_false_iff.2
      intro hb
      rw [Bool.and_eq_true, Bool.or_eq_true] at hb
      have k := (tz_inv hv).1 (Nat.le_of_ble_eq_true hb.1)
      rcases hb.2 with hb | hb
      · have := g.o _ (Fin.ext (Nat.eq_of_beq_eq_true hb)); omega
      · have := g.a _ (Fin.ext (Nat.eq_of_beq_eq_true hb)); omega
    · apply Bool.eq_false_iff.2
      intro hb
      rw [Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true] at hb
      have hp := (tz_inv hv).2.2 (Nat.eq_of_beq_eq_true hb.1)
      rcases hb.2 with hb | hb
      · have := g.a _ (Fin.ext (Nat.eq_of_beq_eq_true hb)); omega
      · exact g.j _ ⟨hp, Fin.ext (Nat.eq_of_beq_eq_true hb.1), Fin.ext (Nat.eq_of_beq_eq_true hb.2)⟩)
  have im := i.m
  rw [show tz v p (h m) = 3 by rw [m2]; exact tz3 hv, m3, m4] at im
  exact Bool.noConfusion (im.symm.trans (k3 ⟨_, i.bL _ (Int.le_refl _)⟩ ⟨_, i.bR _ (Int.le_refl _)⟩))

def cnt (c : Fin 12 → ℕ) (u : ℤ → Fin 12) (a : ℤ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cnt c u a k + c (u (a + k))
theorem cnt_out (c : Fin 12 → ℕ) {u v : ℤ → Fin 12} {a : ℤ} : ∀ k : ℕ, (∀ x, a ≤ x → x < a + k → v x = u x) → cnt c v a k = cnt c u a k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih => intro H; unfold cnt; rw [ih (fun x a1 a2 => H x a1 (by omega)), H (a + k) (by omega) (by omega)]
theorem cnt_in (c : Fin 12 → ℕ) {u v : ℤ → Fin 12} {a j : ℤ} {y : Fin 12} (hv : ∀ x, v x = if x = j then y else u x) :
    ∀ k : ℕ, a ≤ j → j < a + k → cnt c v a k + c (u j) = cnt c u a k + c y := by
  intro k
  induction k with
  | zero => intro a1 a2; omega
  | succ k ih =>
    intro a1 a2
    unfold cnt
    by_cases hj : j = a + k
    · rw [cnt_out c k (fun x b1 b2 => by rw [hv, ite_eq_right (by omega)]), hv (a + k), ite_eq_left hj.symm, hj]; omega
    · have := ih a1 (by omega)
      rw [hv (a + k), ite_eq_right (by omega)]; omega

theorem not_n {I J : ℕ} {ok} (hJ : ∀ q, (bp J).chk ok q = true) (hn : nOk J = true) (g : Bd q h t p) {z : ℤ} (hz : z < p) {n0 : ℕ}
    (hok : ∀ m, n0 ≤ m → ∀ cL cR, (bp J).Inv (tz z p) (q m) (h m) (t m) cL cR → ok (q m).val (t m (h m)).val (tz z p (h m)) (cL (h m)) (cR (h m)) = true)
    {n : ℕ} (h0 : n0 ≤ n) {cL cR} (i : (bp I).Inv (tz z p) (q n) (h n) (t n) cL cR) :
    (bp J).mem (q n).val (t n (h n)).val (tz z p (h n)) (cL (h n)) (cR (h n)) = false := by
  apply Bool.eq_false_iff.2
  intro hm
  obtain ⟨m, m1, m2⟩ := g.right n
  obtain ⟨cL, cR, i⟩ := AutR.inv_until (bp_comp J) hJ (fun _ => tz_lt) (fun _ => tz_nx hz) (fun n _ => g.p_ n) (n0 := n)
    ⟨cL, cR, ⟨i.bL, i.bR, i.eL, i.eR, hm⟩⟩ m (by omega) (fun m k _ => hok m (by omega))
  have im := i.m
  rw [tz4 hz m2] at im
  unfold nOk at hn
  rw [List.all_eq_true] at hn
  have c := hn _ (List.mem_range.2 (q m).isLt)
  rw [List.all_eq_true] at c
  have c := c _ (List.mem_range.2 (t m (h m)).isLt)
  rw [List.all_eq_true] at c
  have c := c _ (List.mem_range.2 (i.bL _ (Int.le_refl _)))
  exact Bool.noConfusion ((row_mem im).symm.trans c)

theorem i_use {I J : ℕ} {al} (hi : iOk I J al = true) {q : Fin 16} {s : Fin 12} {l r : ℕ} (hl : l < bpNL) (h1 : (bp I).mem q.val s.val 2 l r = true)
    (h2 : (bp J).mem q.val s.val 2 l r = false) : al.any (fun e => Nat.beq e.1 q.val && Nat.beq e.2 s.val) = true := by
  unfold iOk at hi
  rw [List.all_eq_true] at hi
  have c := hi _ (List.mem_range.2 q.isLt)
  rw [List.all_eq_true] at c
  have c := c _ (List.mem_range.2 s.isLt)
  rcases Eq.mp (Bool.or_eq_true _ _) c with c | c
  · exact c
  · rw [List.all_eq_true] at c
    have := AutR.sub_bit (c _ (List.mem_range.2 hl)) h1
    exact Bool.noConfusion (h2.symm.trans this)

theorem cnt_step (c : Fin 12 → ℕ) (E : ℕ → Prop) (P : Fin 16 → Fin 12 → Prop) [∀ q s, Decidable (P q s)] (g : Bd q h t p) {z : ℤ} (hz : z < p) {n : ℕ}
    (hE : E n → z < h n ∧ h n < p ∧ P (q n) (t n (h n)))
    (H : z < h n → h n < p → ∀ y m p, M (q n) (t n (h n)) = some (y, m, p) → c y + (if P (q n) (t n (h n)) then 1 else 0) ≤ c (t n (h n))) :
    cnt c (t (n + 1)) (z + 1) (p - z - 1).toNat ≤ cnt c (t n) (z + 1) (p - z - 1).toNat ∧
      (E n → cnt c (t (n + 1)) (z + 1) (p - z - 1).toNat < cnt c (t n) (z + 1) (p - z - 1).toNat) := by
  obtain ⟨y, m, e, ht, _⟩ := g.p_ n
  by_cases hin : z < h n ∧ h n < p
  · have a1 := cnt_in c ht (a := z + 1) (p - z - 1).toNat (by omega) (by omega)
    have a2 := H hin.1 hin.2 _ _ _ e
    constructor
    · omega
    · intro hEn
      rw [ite_eq_left (hE hEn).2.2] at a2; omega
  · have a1 : cnt c (t (n + 1)) (z + 1) (p - z - 1).toNat = cnt c (t n) (z + 1) (p - z - 1).toNat :=
      cnt_out c _ (fun x b1 b2 => by rw [ht, ite_eq_right (by omega)])
    exact ⟨by omega, fun hEn => absurd ⟨(hE hEn).1, (hE hEn).2.1⟩ hin⟩

theorem stage (g : Bd q h t p) {z : ℤ} {n0 : ℕ} (hN : Nm h t p z n0) : ∃ m, n0 < m ∧ p < h m ∧ ∀ x, z ≤ x → x < p → fo (t m x) = false := by
  have hz := hN.1
  apply Classical.byContradiction
  intro hno
  have T : ∀ m, n0 ≤ m → ¬ (Clean q h t p z m ∨ Dead h t p m) := by
    rintro m hm (hc | hd)
    · obtain ⟨c1, c2, c3, c4⟩ := hc
      obtain ⟨y, m', e, ht, hh⟩ := g.p_ m
      rw [c1, c2] at e
      rcases c3 with c3 | c3
      · rw [c3] at e
        have e' := Option.some.inj e; simp only [Prod.mk.injEq] at e'
        rw [← e'.2.1, ite_eq_left rfl] at hh
        exact hno ⟨m + 1, by omega, by omega, fun x a1 a2 => by rw [ht, ite_eq_right (by omega)]; exact c4 x a1 a2⟩
      · rw [c3] at e; cases e
    · exact dead_abs g hd

  have i1 := fun n (hn : n0 ≤ n) => AutR.inv_until (bp_comp caI) ca_chk (fun _ => tz_lt) (fun _ => tz_nx hz) (fun n _ => g.p_ n) (inv_start st_a g hN) n hn
    (fun m k _ cL cR i => oka_run t_ca g hz (T m k) i)
  obtain ⟨T1, hT1, h1⟩ := Elim.fin_dec (fun n => cnt wa (t n) (z + 1) (p - z - 1).toNat) (fun n => z < h n ∧ h n < p ∧ q n = 9 ∧ t n (h n) = 0) _ n0 (Nat.le_refl _)
    (fun n hn => (cnt_step wa (fun n => z < h n ∧ h n < p ∧ q n = 9 ∧ t n (h n) = 0) (fun q s => q = 9 ∧ s = 0) g hz (fun h => ⟨h.1, h.2.1, h.2.2⟩) (fun a1 a2 => by
      obtain ⟨cL, cR, i⟩ := i1 n hn
      have im := i.m
      have nn := not_n na_chk n_a g hz (fun m k _ _ i => oka_run t_na g hz (T m k) i) hn i
      rw [tz2 a1 a2] at im nn
      exact g1 _ _ (i_use i_a (i.bL _ (Int.le_refl _)) im nn))).1)
    (fun n hn => (cnt_step wa (fun n => z < h n ∧ h n < p ∧ q n = 9 ∧ t n (h n) = 0) (fun q s => q = 9 ∧ s = 0) g hz (fun h => ⟨h.1, h.2.1, h.2.2⟩) (fun a1 a2 => by
      obtain ⟨cL, cR, i⟩ := i1 n hn
      have im := i.m
      have nn := not_n na_chk n_a g hz (fun m k _ _ i => oka_run t_na g hz (T m k) i) hn i
      rw [tz2 a1 a2] at im nn
      exact g1 _ _ (i_use i_a (i.bL _ (Int.le_refl _)) im nn))).2)
  obtain ⟨n1, k1, k2⟩ := g.right T1
  obtain ⟨cL, cR, i⟩ := i1 n1 (by omega)
  have hN1 := norm_read r_a hz k2 i
  clear i cL cR

  have okb_of : ∀ m, n1 ≤ m → ∀ {l r : ℕ}, oka (q m).val (t m (h m)).val (tz z p (h m)) l r = true → okb (q m).val (t m (h m)).val (tz z p (h m)) l r = true := by
    intro m hm l r h0
    unfold okb
    rw [h0, Bool.true_and, Bool.not_eq_true']
    apply Bool.eq_false_iff.2
    intro hb
    rw [Bool.and_eq_true, Bool.and_eq_true] at hb
    have := (tz_inv hz).2.1 (Nat.eq_of_beq_eq_true hb.1)
    exact h1 m (by omega) ⟨this.1, this.2, Fin.ext (Nat.eq_of_beq_eq_true hb.2.1), Fin.ext (Nat.eq_of_beq_eq_true hb.2.2)⟩
  have i2 := fun n (hn : n1 ≤ n) => AutR.inv_until (bp_comp cbI) cb_chk (fun _ => tz_lt) (fun _ => tz_nx hz) (fun n _ => g.p_ n) (inv_start st_b g hN1) n hn
    (fun m k _ cL cR i => okb_of m k (oka_run t_cb g hz (T m (by omega)) i))
  have H2 : ∀ n, n1 ≤ n → z < h n → h n < p → ∀ y m p, M (q n) (t n (h n)) = some (y, m, p) → wb y + (if q n = 9 ∧ t n (h n) = 8 then 1 else 0) ≤ wb (t n (h n)) := by
    intro n hn a1 a2
    obtain ⟨cL, cR, i⟩ := i2 n hn
    have im := i.m
    have nn := not_n nb_chk n_b g hz (fun m k _ _ i => okb_of m k (oka_run t_nb g hz (T m (by omega)) i)) hn i
    rw [tz2 a1 a2] at im nn
    exact g2 _ _ (i_use i_b (i.bL _ (Int.le_refl _)) im nn) (fun h => h1 n (by omega) ⟨a1, a2, h⟩)
  obtain ⟨T2, hT2, h2⟩ := Elim.fin_dec (fun n => cnt wb (t n) (z + 1) (p - z - 1).toNat) (fun n => z < h n ∧ h n < p ∧ q n = 9 ∧ t n (h n) = 8) _ n1 (Nat.le_refl _)
    (fun n hn => (cnt_step wb (fun n => z < h n ∧ h n < p ∧ q n = 9 ∧ t n (h n) = 8) (fun q s => q = 9 ∧ s = 8) g hz (fun h => ⟨h.1, h.2.1, h.2.2⟩) (H2 n hn)).1)
    (fun n hn => (cnt_step wb (fun n => z < h n ∧ h n < p ∧ q n = 9 ∧ t n (h n) = 8) (fun q s => q = 9 ∧ s = 8) g hz (fun h => ⟨h.1, h.2.1, h.2.2⟩) (H2 n hn)).2)

  obtain ⟨m, m1, m2, m3, m4⟩ := g.flip T2
  obtain ⟨cL, cR, i⟩ := i2 m (by omega)
  have nn := not_n nc_chk n_c g hz (n0 := T2) (fun m k cL cR i => by
    unfold okc
    rw [okb_of m (by omega) (oka_run t_nc g hz (T m (by omega)) i), Bool.true_and, Bool.not_eq_true']
    apply Bool.eq_false_iff.2
    intro hb
    rw [Bool.and_eq_true, Bool.and_eq_true] at hb
    have := (tz_inv hz).2.1 (Nat.eq_of_beq_eq_true hb.1)
    exact h2 m (by omega) ⟨this.1, this.2, Fin.ext (Nat.eq_of_beq_eq_true hb.2.1), Fin.ext (Nat.eq_of_beq_eq_true hb.2.2)⟩) m1 i
  have im := i.m
  rw [show tz z p (h m) = 3 by rw [m2]; exact tz3 hz, m3, m4] at im nn
  have F := fl_c
  rw [List.all_eq_true] at F
  have := AutR.sub_bit (F _ (List.mem_range.2 (i.bL _ (Int.le_refl _)))) im
  exact Bool.noConfusion (nn.symm.trans this)

theorem last {P : ℤ → Prop} : ∀ (k : ℕ) x, p - x = k → x < p → P x → ∃ z, x ≤ z ∧ z < p ∧ P z ∧ ∀ y, z < y → y < p → ¬ P y := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro x a1 a2 a3
    by_cases hx : ∃ y, x < y ∧ y < p ∧ P y
    · obtain ⟨y, b1, b2, b3⟩ := hx
      obtain ⟨z, c1, c2⟩ := ih (p - y).toNat (by omega) y (by omega) b2 b3
      exact ⟨z, by omega, c2⟩
    · exact ⟨x, Int.le_refl _, a2, a3, fun y b1 b2 b3 => hx ⟨y, b1, b2, b3⟩⟩

theorem descend (g : Bd q h t p) (hc : ∀ n, p < h n → ∃ x, x < p ∧ fo (t n x) = true) (n0 : ℕ) :
    ∀ k : ℕ, ∃ n, n0 < n ∧ p < h n ∧ ∀ x, p - k ≤ x → x < p → fo (t n x) = false := by
  intro k
  induction k with
  | zero => obtain ⟨m, a1, a2⟩ := g.right n0; exact ⟨m, a1, a2, fun x b1 b2 => by omega⟩
  | succ k ih =>
    obtain ⟨n, a1, a2, a3⟩ := ih
    obtain ⟨x, b1, b2⟩ := hc n a2
    obtain ⟨z, c1, c2, c3, c4⟩ := last (P := fun x => fo (t n x) = true) (p - x).toNat x (by omega) b1 b2
    have hz : z < p - k := by
      apply Classical.byContradiction; intro hx
      have := a3 z (by omega) c2
      exact Bool.noConfusion (this.symm.trans c3)
    obtain ⟨m, d1, d2, d3⟩ := stage g (z := z) (n0 := n) ⟨c2, a2, c3, fun y e1 e2 => Bool.eq_false_iff.2 (c4 y e1 e2)⟩
    exact ⟨m, by omega, d2, fun y e1 e2 => d3 y (by omega) e2⟩

theorem ha_letters : ∀ (s : Fin 12) (c : Fin 5), ha.dL 0 s.val c.val < 5 → fo s = false := by decide +kernel

theorem left_clean (g : Bd q h t p) : ∃ n, p < h n ∧ ∀ x, x < p → fo (t n x) = false := by
  apply Classical.byContradiction
  intro hno
  have hc : ∀ n, p < h n → ∃ x, x < p ∧ fo (t n x) = true := by
    intro n hn
    apply Classical.byContradiction
    intro hx
    exact hno ⟨n, hn, fun x a1 => Bool.eq_false_iff.2 fun a2 => hx ⟨x, a1, a2⟩⟩

  have nd : ∀ n x, x < p → t n x ≠ 10 := by
    intro n x hx h0
    obtain ⟨m, a1, _, a3⟩ := descend g hc n (p - x).toNat
    have := a3 x (by omega) hx
    rw [show m = n + (m - n) by omega, g.dies hx h0 (m - n)] at this
    exact absurd this (by decide)

  have gb : RegB q h t p := ⟨g.p_, fun n a b => Int.le_of_eq (g.ov n ⟨a, b⟩).symm, g.a, fun n => by
    obtain ⟨m, a1, a2⟩ := g.i n; exact ⟨m, a1, .inr a2⟩, by obtain ⟨a, _, a1, _, a2, _⟩ := g.f 0; exact ⟨a, a1, a2⟩⟩
  obtain ⟨a0, _, ha0, _, fa0, _⟩ := g.f 0
  obtain ⟨a, har, ha1, fa⟩ : ∃ a, a ≤ p ∧ a < h 0 ∧ ∀ x, x < a → t 0 x = 0 := ⟨min a0 p, by omega, by omega, fun x hx => fa0 x (by omega)⟩
  have i0 : ∃ cL cR, ha.Inv (sig a) (q 0) (h 0) (t 0) cL cR := by
    refine ⟨fun x => if x ≤ a then 0 else 4, fun x => (t 0 (x + 1)).val, fun x _ => ?_, fun x _ => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
    · show (if x ≤ a then 0 else 4) < 5
      split <;> omega
    · exact Nat.lt_trans (Fin.isLt _) (by decide)
    · show (if x + 1 ≤ a then 0 else 4) = ha.dL _ _ (if x ≤ a then 0 else 4)
      by_cases hx : x < a
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), sig0 hx, fa x hx]; exact ((M16x12.F.h1 0).1).symm
      · unfold sig
        rw [ite_eq_right (by omega), ite_eq_right (c := x < a) hx]
        split
        · exact ((M16x12.F.h1 (t 0 x)).2.1 0).symm
        · exact ((M16x12.F.h1 (t 0 x)).2.1 4).symm
    · show (t 0 (x - 1 + 1)).val = _
      rw [show x - 1 + 1 = x by omega]
      unfold sig
      rw [ite_eq_right (by omega)]
      exact ((M16x12.F.h1 (t 0 x)).2.2 _).symm
    · show ha.mem _ _ _ (if h 0 ≤ a then 0 else 4) _ = true
      unfold sig
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact M16x12.F.h2 _ _ _
  have noev : ∀ n, ¬ evt a q h t n := by
    rintro n ⟨e1, e2 | ⟨e2, e3⟩⟩
    · have := g.o n ((rel_iff _ _).1 e2).1; omega
    · obtain ⟨y, m, e, ht, _⟩ := g.p_ n
      rw [e2, e3] at e
      exact nd (n + 1) (h n) (by omega) (by rw [ht, ite_eq_left rfl]; exact v7 _ _ _ e)
  obtain ⟨n, _, a2, a3⟩ := descend g hc 0 (p - a).toNat
  obtain ⟨cL, cR, i⟩ := Aut.inv_until ha_chk (sig_lt a) (sig_nx a) (n0 := 0) (fun n _ => g.p_ n) i0 n (Nat.zero_le _)
    (fun m _ _ cL cR i => okh_run gb har rfl (fun _ _ _ => rfl) (noev m) i)
  obtain ⟨x, b1, b2⟩ := hc n a2
  have b3 : fo (t n x) = false := by
    by_cases hx : a ≤ x
    · exact a3 x (by omega) b1
    · have e := i.eL x (by omega)
      have b := i.bL (x + 1) (by omega)
      rw [e, sig0 (by omega)] at b
      exact ha_letters _ ⟨_, i.bL x (by omega)⟩ b
  exact Bool.noConfusion (b3.symm.trans b2)
end M16x12.F
