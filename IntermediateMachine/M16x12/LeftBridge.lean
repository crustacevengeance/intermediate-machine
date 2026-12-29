import IntermediateMachine.M16x12.LeftShift
import IntermediateMachine.M16x12.LeftWall
import IntermediateMachine.M16x12.DigitShift
import IntermediateMachine.M16x12.AllShift
import IntermediateMachine.M16x12.AllBorder
import IntermediateMachine.M16x12.Infinite
/-! Bridge between configurations and the positional model of the left side. -/

namespace M16x12Left
open IntermediateMachine

theorem M_eq : M16x12Left.M = M16x12.M := rfl

def dir (c : Cfg 16 11) : Int :=
  match M16x12.M c.1 c.2.2.1 with
  | some (_, true, _) => 1
  | some (_, false, _) => -1
  | none => 0

def cell (c : Cfg 16 11) (p x : Int) : Fin 12 :=
  if x < p then c.2.1.getD (p - 1 - x).toNat 0 else if x = p then c.2.2.1 else c.2.2.2.getD (x - p - 1).toNat 0

section
variable (r : Nat → Cfg 16 11)

def pos : Nat → Int
  | 0 => 0
  | n + 1 => pos n + dir (r n)
def tape (n : Nat) : Int → Fin 12 := cell (r n) (pos r n)
end

theorem getD_tail (L : List (Fin 12)) (i : Nat) : L.tail.getD i 0 = L.getD (i + 1) 0 := by
  cases L <;> simp
theorem headD_getD (L : List (Fin 12)) : L.headD 0 = L.getD 0 0 := by cases L <;> simp

theorem cell_R (q q' : Fin 16) (L R : List (Fin 12)) (s y : Fin 12) (p : Int) :
    cell (q', y :: L, R.headD 0, R.tail) (p + 1) = upd (cell (q, L, s, R) p) p y := by
  funext x
  simp only [cell, upd]
  by_cases h1 : x = p
  · subst h1; simp
  · by_cases h2 : x < p
    · simp only [show x < p + 1 by omega, h1, h2, ite_true, ite_false]
      rw [show (p + 1 - 1 - x).toNat = (p - 1 - x).toNat + 1 by omega]; simp
    · by_cases h3 : x = p + 1
      · subst h3; simp; cases R <;> rfl
      · simp only [show ¬ x < p + 1 by omega, h3, h1, h2, ite_false]
        rw [getD_tail, show (x - (p + 1) - 1).toNat + 1 = (x - p - 1).toNat by omega]

theorem cell_L (q q' : Fin 16) (L R : List (Fin 12)) (s y : Fin 12) (p : Int) :
    cell (q', L.tail, L.headD 0, y :: R) (p - 1) = upd (cell (q, L, s, R) p) p y := by
  funext x
  simp only [cell, upd]
  by_cases h1 : x = p
  · subst h1
    simp only [show ¬ x < x - 1 by omega, show x ≠ x - 1 by omega, ite_true, ite_false]
    rw [show (x - (x - 1) - 1).toNat = 0 by omega]; simp
  · by_cases h2 : x < p - 1
    · simp only [h2, h1, show x < p by omega, ite_true, ite_false]
      rw [getD_tail, show (p - 1 - 1 - x).toNat + 1 = (p - 1 - x).toNat by omega]
    · by_cases h3 : x = p - 1
      · subst h3; simp [show p - 1 < p by omega]; cases L <;> rfl
      · simp only [h2, h3, h1, show ¬ x < p by omega, ite_false]
        rw [show (x - (p - 1) - 1).toNat = (x - p - 1).toNat + 1 by omega]; simp

section
variable {r : Nat → Cfg 16 11}

theorem run_of (hr : Elim.Run M16x12.M r) : Run (fun n => (r n).1) (pos r) (tape r) := by
  intro n
  have e := hr n
  rcases h : r n with ⟨q, L, s, R⟩
  rw [h] at e
  unfold step at e
  simp only at e
  have hs : tape r n (pos r n) = s := by simp [tape, cell, h]
  rw [hs]
  cases hM : M16x12.M q s with
  | none => rw [hM] at e; cases e
  | some v =>
    obtain ⟨y, d, q'⟩ := v
    rw [hM] at e
    have hd : dir (r n) = if d then 1 else -1 := by
      rw [h]; simp only [dir, hM]; cases d <;> rfl
    cases d with
    | true =>
      simp only [Option.some.injEq] at e
      refine ⟨y, true, by show M16x12.M (r n).1 s = some (y, true, (r (n + 1)).1); rw [← e, h]; exact hM, ?_, by simp [pos, hd]⟩
      funext x
      show cell (r (n + 1)) (pos r (n + 1)) x = _
      rw [← e, show pos r (n + 1) = pos r n + 1 by simp [pos, hd], cell_R q q' L R s y]
      simp [tape, h]
    | false =>
      simp only [Option.some.injEq] at e
      refine ⟨y, false, by show M16x12.M (r n).1 s = some (y, false, (r (n + 1)).1); rw [← e, h]; exact hM, ?_, by simp [pos, hd]; omega⟩
      funext x
      show cell (r (n + 1)) (pos r (n + 1)) x = _
      rw [← e, show pos r (n + 1) = pos r n - 1 by simp [pos, hd]; omega, cell_L q q' L R s y]
      simp [tape, h]

theorem noloop_of (hr : Elim.Run M16x12.M r) (hn : Elim.NoLoop r) : NoLoop2 (fun n => (r n).1) (pos r) (tape r) := by
  intro n h1 h2 h3 h4 h5
  apply hn n (n + 2) (by omega)
  have R0 := run_of hr
  rcases e0 : r n with ⟨q, L, s, R⟩
  have e1 := hr n
  rw [e0] at e1
  unfold step at e1
  simp only at e1
  have hd : dir (r n) = 1 := by simp only [pos] at h1; omega
  rw [e0] at hd
  cases hM : M16x12.M q s with
  | none => simp [dir, hM] at hd
  | some v =>
    obtain ⟨y, d, q'⟩ := v
    cases d with
    | false => simp [dir, hM] at hd
    | true =>
      rw [hM] at e1
      simp only [Option.some.injEq] at e1
      have e2 := hr (n + 1)
      rw [← e1] at e2
      unfold step at e2
      simp only at e2
      have hd2 : dir (r (n + 1)) = -1 := by
        have : pos r (n + 2) = pos r (n + 1) + dir (r (n + 1)) := rfl
        omega
      rw [← e1] at hd2
      cases hM2 : M16x12.M q' (R.headD 0) with
      | none => simp only [dir, hM2] at hd2; omega
      | some v2 =>
        obtain ⟨y2, d2, q2⟩ := v2
        cases d2 with
        | true => simp only [dir, hM2] at hd2; omega
        | false =>
          rw [hM2] at e2
          simp only [Option.some.injEq, List.tail_cons, List.headD_cons] at e2

          have e3 : r (n + 2) = (q2, L, y, y2 :: R.tail) := e2.symm
          have pp : pos r (n + 2) = pos r n := h4
          have t1 := congrFun h5 (pos r n)
          have t2 := congrFun h5 (pos r n + 1)
          simp only [tape, pp, cell, e3, e0, lt_irrefl, ite_false, ite_true, show ¬ pos r n + 1 < pos r n by omega,
            show pos r n + 1 ≠ pos r n by omega, show (pos r n + 1 - pos r n - 1).toNat = 0 by omega] at t1 t2
          simp only [tape, e0, cell, show ¬ pos r n + 1 < pos r n by omega, show pos r n + 1 ≠ pos r n by omega,
            ite_false, show (pos r n + 1 - pos r n - 1).toNat = 0 by omega] at h2
          have q2e : q2 = q := by have := h3; simp only [e3, e0] at this; exact this
          rw [e3, q2e, t1]
          cases R with
          | nil => simp at h2
          | cons r0 R' => simp at t2; rw [t2]; rfl
end

theorem estR_eq : ∀ s : Fin 12, M16x12Over.estR s = isRu s := by decide

theorem strip_zero : ∀ L : List (Fin 12), (∀ x ∈ L, x = 0) → M16x12Half.strip L = [] := by
  intro L
  induction L with
  | nil => intro _; rfl
  | cons a L ih =>
    intro h
    have ha : a = 0 := h a (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    simp only [M16x12Half.strip, this, ha]; rfl

theorem drop_blank : ∀ (L : List (Fin 12)) (k : Nat), (∀ i, i < k → isRu (L.getD i 0) = true) →
    (∀ i, k ≤ i → L.getD i 0 = 0) → ∀ x ∈ L.dropWhile M16x12Over.estR, x = 0 := by
  intro L
  induction L with
  | nil => intro _ _ _ x hx; simp at hx
  | cons a L ih =>
    intro k h1 h2 x hx
    cases k with
    | zero =>
      have ha : a = 0 := by simpa using h2 0 (Nat.le_refl _)
      subst ha
      simp only [List.dropWhile_cons, show M16x12Over.estR 0 = false by decide] at hx
      rcases List.mem_cons.1 hx with e | e
      · exact e
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem e
        have := h2 (i + 1) (by omega); simpa [hi] using this
    | succ k =>
      have ha : isRu a = true := by simpa using h1 0 (by omega)
      simp only [List.dropWhile_cons, estR_eq, ha, ite_true] at hx
      exact ih k (fun i hi => by simpa using h1 (i + 1) (by omega)) (fun i hi => by simpa using h2 (i + 1) (by omega)) x hx

theorem ma_of_clean (c : Cfg 16 11) (h : Clean (cell c 0)) : M16x12Over.ma c = 0 := by
  obtain ⟨e, he, h1, h2⟩ := h
  have := drop_blank c.2.1 (-e).toNat
    (fun i hi => by
      have := h1 (-1 - i) (by omega) (by omega)
      simpa [cell, show -1 - (i : Int) < 0 by omega, show (0 - 1 - (-1 - (i : Int))).toNat = i by omega] using this)
    (fun i hi => by
      have := h2 (-1 - i) (by omega)
      simpa [cell, show -1 - (i : Int) < 0 by omega, show (0 - 1 - (-1 - (i : Int))).toNat = i by omega] using this)
  simp [M16x12Over.ma, M16x12Over.outside, strip_zero _ this]

theorem left_cj_config (c : Cfg 16 11) (hb : M16x12Over.Bad c) (hz : ∀ s ∈ c.2.1, isK s = true)
    (hp : ∀ n, tape (fun n => Mach.it M16x12.M n c) n 0 = 8 ∨ tape (fun n => Mach.it M16x12.M n c) n 0 = 10) :
    ∃ m, ∀ n, m ≤ n → pos (fun n => Mach.it M16x12.M n c) n = 0 → M16x12.Overflowing (Mach.it M16x12.M n c) →
      M16x12Over.ma (Mach.it M16x12.M n c) = 0 := by
  obtain ⟨hr, hn⟩ := M16x12Over.bad_run hb
  have z0 : Z (tape (fun n => Mach.it M16x12.M n c) 0) := by
    intro x hx
    simp only [tape, pos, cell, hx, ite_true]
    show isK ((Mach.it M16x12.M 0 c).2.1.getD _ 0) = true
    rw [List.getD_eq_getElem?_getD]
    cases e : (Mach.it M16x12.M 0 c).2.1[(0 - 1 - x).toNat]?  with
    | none => rfl
    | some v => exact hz v (List.mem_of_getElem? e)
  obtain ⟨m, hm⟩ := left_cj (run_of hr) (noloop_of hr hn) hp (lam := -(c.2.1.length : Int)) (by omega) rfl z0
    (fun x hx => by
      simp only [tape, pos, cell, show x < 0 by omega, ite_true]
      show (Mach.it M16x12.M 0 c).2.1.getD _ 0 = 0
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by show c.2.1.length ≤ _; omega)]; rfl)
  refine ⟨m, fun n hmn hpos hd => ma_of_clean _ ?_⟩
  have := hm n hmn hpos hd.1 (by simp only [tape, cell, hpos, lt_irrefl, ite_false, ite_true]; exact hd.2)
  simpa [tape, hpos] using this

theorem cell_shift (c : Cfg 16 11) (P x : Int) : cell c P (x + P) = cell c 0 x := by
  simp only [cell]
  by_cases h1 : x < 0
  · simp [h1, show x + P < P by omega, show (P - 1 - (x + P)).toNat = (0 - 1 - x).toNat by omega]
  · by_cases h2 : x = 0
    · subst h2; simp
    · simp [h1, h2, show ¬ x + P < P by omega, show x + P ≠ P by omega, show (x + P - P - 1).toNat = (x - 0 - 1).toNat by omega]

theorem cell_far (c : Cfg 16 11) (P x : Int) (hx : x < P - c.2.1.length) : cell c P x = 0 := by
  simp only [cell, show x < P by omega, ite_true]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

def FixedBorder (c : Cfg 16 11) (T0 : Nat) (p : Int) : Prop :=
  (∀ n, T0 ≤ n → tape (fun n => Mach.it M16x12.M n c) n p = 8 ∨ tape (fun n => Mach.it M16x12.M n c) n p = 10) ∧
  (∀ n, T0 ≤ n → M16x12.Overflowing (Mach.it M16x12.M n c) → pos (fun n => Mach.it M16x12.M n c) n = p)

def LeftK (c : Cfg 16 11) (T1 : Nat) (p : Int) : Prop :=
  pos (fun n => Mach.it M16x12.M n c) T1 = p ∧ ∀ x, x < p → isK (tape (fun n => Mach.it M16x12.M n c) T1 x) = true

theorem left_of_AB (c : Cfg 16 11) (hb : M16x12Over.Bad c) {T0 T1 : Nat} {p : Int} (hA : FixedBorder c T0 p)
    (hT : T0 ≤ T1) (hB : LeftK c T1 p) :
    ∃ m, M16x12Over.Bad (Mach.it M16x12.M m c) ∧ ∀ m', m ≤ m' → M16x12.Overflowing (Mach.it M16x12.M m' c) → M16x12Over.ma (Mach.it M16x12.M m' c) = 0 := by
  obtain ⟨hr, hn⟩ := M16x12Over.bad_run hb
  obtain ⟨m0, hm⟩ := left_at (run_of hr) (noloop_of hr hn) T1 p (fun n hn => hA.1 n (by omega)) hB.1 hB.2
    (lam := -((((fun n => Mach.it M16x12.M n c) T1).2.1.length : Nat) : Int)) (by omega)
    (fun x hx => cell_far _ _ x (by rw [hB.1]; omega))
  obtain ⟨m1, hm1, hd1⟩ := hb.2.2.2 (max m0 T1)
  refine ⟨m1, M16x12Over.bad_following hb hd1, fun m' hm' hd => ma_of_clean _ ?_⟩
  have e := hA.2 m' (by omega) hd
  have := hm m' (by omega) e hd.1 (by
    show cell _ _ p = 10
    rw [← e]; simp only [cell, lt_irrefl, ite_false, ite_true]; exact hd.2)
  have e2 : (fun x => tape (fun n => Mach.it M16x12.M n c) m' (x + p)) = cell (Mach.it M16x12.M m' c) 0 := by
    funext x; simp only [tape, e, cell_shift]
  rw [e2] at this; exact this

theorem contact_config (c : Cfg 16 11) (hb : M16x12Over.Bad c) {T0 : Nat} {p w : Int} (hA : FixedBorder c T0 p)
    (hT0 : pos (fun n => Mach.it M16x12.M n c) T0 = p) (hw0 : w < p)
    (hz : ∀ x, w < x → x < p → isK (tape (fun n => Mach.it M16x12.M n c) T0 x) = true) :
    ∃ n, T0 ≤ n ∧ pos (fun n => Mach.it M16x12.M n c) n ≤ w := by
  obtain ⟨hr, hn⟩ := M16x12Over.bad_run hb
  refine Classical.byContradiction fun hc => ?_
  have hw : ∀ n, T0 ≤ n → w - p < pos (fun n => Mach.it M16x12.M n c) (n + 0) - p := fun n h1 =>
    Classical.byContradiction fun e => hc ⟨n, h1, by simp at e; omega⟩
  obtain ⟨m, hm⟩ := contact (run_shift (run_of hr) 0 p) (noloop_shift (noloop_of hr hn) 0 p)
    (T0 := T0) (fun n h1 => by simpa using hA.1 n h1) (by simp [hT0]) (w := w - p) (by omega)
    (fun x h1 h2 => by simpa using hz (x + p) (by omega) (by omega)) hw
  obtain ⟨m1, hm1, hd⟩ := hb.2.2.2 (max m T0)
  have e := hA.2 m1 (by omega) hd
  exact hm m1 (by omega) ⟨by simp [e], hd.1, by
    show tape (fun n => Mach.it M16x12.M n c) (m1 + 0) (0 + p) = 10
    simp only [Nat.add_zero, Int.zero_add, tape, ← e, cell, lt_irrefl, ite_false, ite_true]; exact hd.2⟩

def LeftKD (c : Cfg 16 11) (T1 : Nat) (p : Int) : Prop :=
  pos (fun n => Mach.it M16x12.M n c) T1 = p ∧ ∀ x, x < p → M16x12Digit.isKD (tape (fun n => Mach.it M16x12.M n c) T1 x) = true

theorem left_of_ABD (c : Cfg 16 11) (hb : M16x12Over.Bad c) {T0 T1 : Nat} {p : Int} (hA : FixedBorder c T0 p)
    (hT : T0 ≤ T1) (hB : LeftKD c T1 p) :
    ∃ m, M16x12Over.Bad (Mach.it M16x12.M m c) ∧ ∀ m', m ≤ m' → M16x12.Overflowing (Mach.it M16x12.M m' c) → M16x12Over.ma (Mach.it M16x12.M m' c) = 0 := by
  obtain ⟨hr, hn⟩ := M16x12Over.bad_run hb
  obtain ⟨m0, hm⟩ := M16x12Digit.leftD_at (run_of hr) (noloop_of hr hn) T1 p (fun n hn => hA.1 n (by omega)) hB.1 hB.2
    (lam := -((((fun n => Mach.it M16x12.M n c) T1).2.1.length : Nat) : Int)) (by omega)
    (fun x hx => cell_far _ _ x (by rw [hB.1]; omega))
  obtain ⟨m1, hm1, hd1⟩ := hb.2.2.2 (max m0 T1)
  refine ⟨m1, M16x12Over.bad_following hb hd1, fun m' hm' hd => ma_of_clean _ ?_⟩
  have e := hA.2 m' (by omega) hd
  have := hm m' (by omega) e hd.1 (by
    show cell _ _ p = 10
    rw [← e]; simp only [cell, lt_irrefl, ite_false, ite_true]; exact hd.2)
  have e2 : (fun x => tape (fun n => Mach.it M16x12.M n c) m' (x + p)) = cell (Mach.it M16x12.M m' c) 0 := by
    funext x; simp only [tape, e, cell_shift]
  rw [e2] at this; exact this

def JabFinite (c : Cfg 16 11) (TC : Nat) (p : Int) : Prop :=
  ∀ n, TC ≤ n → (Mach.it M16x12.M n c).1 = 9 → pos (fun n => Mach.it M16x12.M n c) n < p →
    tape (fun n => Mach.it M16x12.M n c) n (pos (fun n => Mach.it M16x12.M n c) n) = 3 ∨
    tape (fun n => Mach.it M16x12.M n c) n (pos (fun n => Mach.it M16x12.M n c) n) = 4 → False

theorem left_of_AC (c : Cfg 16 11) (hb : M16x12Over.Bad c) {T0 TC : Nat} {p : Int} (hA : FixedBorder c T0 p)
    (hC : JabFinite c TC p) :
    ∃ m, M16x12Over.Bad (Mach.it M16x12.M m c) ∧ ∀ m', m ≤ m' → M16x12.Overflowing (Mach.it M16x12.M m' c) → M16x12Over.ma (Mach.it M16x12.M m' c) = 0 := by
  obtain ⟨hr, hn⟩ := M16x12Over.bad_run hb
  obtain ⟨T1, hT1, hd1⟩ := hb.2.2.2 (max T0 TC)
  have e1 := hA.2 T1 (by omega) hd1
  obtain ⟨m0, hm⟩ := M16x12All.leftG_at (run_of hr) (noloop_of hr hn) T1 p (fun n hn => hA.1 n (by omega)) e1
    (fun n hn e2 e3 e4 => hC n (by omega) e2 e3 e4)
    (lam := -((((fun n => Mach.it M16x12.M n c) T1).2.1.length : Nat) : Int)) (by omega)
    (fun x hx => cell_far _ _ x (by rw [e1]; omega))
  obtain ⟨m1, hm1, hd2⟩ := hb.2.2.2 (max m0 T1)
  refine ⟨m1, M16x12Over.bad_following hb hd2, fun m' hm' hd => ma_of_clean _ ?_⟩
  have e := hA.2 m' (by omega) hd
  have := hm m' (by omega) e hd.1 (by
    show cell _ _ p = 10
    rw [← e]; simp only [cell, lt_irrefl, ite_false, ite_true]; exact hd.2)
  have e2 : (fun x => tape (fun n => Mach.it M16x12.M n c) m' (x + p)) = cell (Mach.it M16x12.M m' c) 0 := by
    funext x; simp only [tape, e, cell_shift]
  rw [e2] at this; exact this

theorem fixedBorder_of (c : Cfg 16 11) (hb : M16x12Over.Bad c) {T0 : Nat} {p : Int}
    (hpos : pos (fun n => Mach.it M16x12.M n c) T0 = p) (hd : M16x12.Overflowing (Mach.it M16x12.M T0 c))
    (hA1 : ∀ n, T0 ≤ n → pos (fun n => Mach.it M16x12.M n c) n = p → (Mach.it M16x12.M n c).1 = 9 →
      tape (fun n => Mach.it M16x12.M n c) n p = 8 → False)
    (hA2 : ∃ T2, ∀ n, T2 ≤ n → M16x12.Overflowing (Mach.it M16x12.M n c) → pos (fun n => Mach.it M16x12.M n c) n ≤ p)
    (hC : JabFinite c T0 p) : ∃ T, FixedBorder c T p := by
  obtain ⟨hr, hn⟩ := M16x12Over.bad_run hb
  have R := run_of hr
  have h0 : tape (fun n => Mach.it M16x12.M n c) T0 p = 8 ∨ tape (fun n => Mach.it M16x12.M n c) T0 p = 10 := by
    right; show cell _ _ p = 10; rw [← hpos]; simp only [cell, lt_irrefl, ite_false, ite_true]; exact hd.2
  have st := M16x12All.border_stable R h0 hA1
  have stn : ∀ n, T0 ≤ n → tape (fun n => Mach.it M16x12.M n c) n p = 8 ∨ tape (fun n => Mach.it M16x12.M n c) n p = 10 :=
    fun n hn => by have := st (n - T0); rwa [Nat.add_sub_cancel' hn] at this
  have noO := M16x12All.no_O_left (run_shift R T0 p)
    (fun n e1 e2 e3 => hC (n + T0) (by omega) e1 (by omega) (by simpa using e3))
    (fun n => by simpa using stn (n + T0) (by omega))
    (lam := -((((fun n => Mach.it M16x12.M n c) T0).2.1.length : Nat) : Int)) (by omega) (by simp [hpos])
    (fun x hx => by
      show tape (fun n => Mach.it M16x12.M n c) (0 + T0) (x + p) = 0
      rw [Nat.zero_add]
      exact cell_far _ _ (x + p) (by rw [hpos]; omega))
  obtain ⟨T2, hT2⟩ := hA2
  refine ⟨max T0 T2, fun n hn => stn n (by omega), fun n hn hdn => ?_⟩
  have le := hT2 n (by omega) hdn
  refine Classical.byContradiction fun ne => ?_
  have := noO (n - T0) (by rw [Nat.sub_add_cancel (by omega)]; omega)
  apply this
  show (Mach.it M16x12.M (n - T0 + T0) c).1 = 14
  rw [Nat.sub_add_cancel (by omega)]; exact hdn.1
end M16x12Left
