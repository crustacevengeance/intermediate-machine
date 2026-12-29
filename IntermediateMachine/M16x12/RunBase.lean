import IntermediateMachine.M16x12.Table
/-! A run seen as (state, head position in `ℤ`, tape). General tool: a closed set of abstract configurations, described by
class automata coded as numbers, is an invariant of the run. -/

namespace M16x12.F
open IntermediateMachine

def StepAt (q : ℕ → Fin 16) (h : ℕ → ℤ) (t : ℕ → ℤ → Fin 12) (n : ℕ) : Prop :=
  ∃ y m, M (q n) (t n (h n)) = some (y, m, q (n + 1)) ∧ (∀ x, t (n + 1) x = if x = h n then y else t n x) ∧
    h (n + 1) = if m = true then h n + 1 else h n - 1

def ru (L : List (Fin 12)) (s : Fin 12) (R : List (Fin 12)) (p x : ℤ) : Fin 12 :=
  if x < p then L.getD (p - 1 - x).toNat 0 else if x = p then s else R.getD (x - p - 1).toNat 0

theorem getD_tail (L : List (Fin 12)) (n : ℕ) : L.tail.getD n 0 = L.getD (n + 1) 0 := by cases L <;> simp
theorem getD_cons' (y : Fin 12) (L : List (Fin 12)) (n : ℕ) : (y :: L).getD (n + 1) 0 = L.getD n 0 := by simp
theorem getD_out (L : List (Fin 12)) (n : ℕ) (h : L.length ≤ n) : L.getD n 0 = 0 := by simp [List.getD, h]
theorem headD_getD (L : List (Fin 12)) : L.headD 0 = L.getD 0 0 := by cases L <;> simp

theorem ru_right (L s R p y x) : ru (y :: L) (R.headD 0) R.tail (p + 1) x = if x = p then y else ru L s R p x := by
  unfold ru
  rcases Int.lt_trichotomy x p with h | h | h
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, p - 1 - x = k := ⟨(p - 1 - x).toNat, by omega⟩
    rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h, show (p + 1 - 1 - x).toNat = k + 1 by omega, show (p - 1 - x).toNat = k by omega, getD_cons']
  · subst h
    rw [ite_eq_left (by omega), ite_eq_left rfl, show (x + 1 - 1 - x).toNat = 0 by omega]; rfl
  · by_cases h2 : x = p + 1
    · subst h2
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), headD_getD, show (p + 1 - p - 1).toNat = 0 by omega]
    · rw [ite_eq_right (by omega), ite_eq_right h2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), getD_tail,
        show (x - (p + 1) - 1).toNat + 1 = (x - p - 1).toNat by omega]
theorem ru_left (L s R p y x) : ru L.tail (L.headD 0) (y :: R) (p - 1) x = if x = p then y else ru L s R p x := by
  unfold ru
  rcases Int.lt_trichotomy x p with h | h | h
  · by_cases h2 : x = p - 1
    · subst h2
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left (by omega), headD_getD, show (p - 1 - (p - 1)).toNat = 0 by omega]
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h, getD_tail, show (p - 1 - 1 - x).toNat + 1 = (p - 1 - x).toNat by omega]
  · subst h
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, show (x - (x - 1) - 1).toNat = 0 by omega]; rfl
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      show (x - (p - 1) - 1).toNat = (x - p - 1).toNat + 1 by omega, getD_cons']

theorem traceOf {r : ℕ → Cfg 16 11} (hr : ∀ n, step M (r n) = some (r (n + 1))) :
    ∃ (h : ℕ → ℤ) (t : ℕ → ℤ → Fin 12), (∀ n, StepAt (fun n => (r n).1) h t n) ∧ (∀ n, t n (h n) = (r n).2.2.1) ∧
      ∀ n, ∃ a b, a < h n ∧ h n < b ∧ (∀ x, x < a → t n x = 0) ∧ ∀ x, b < x → t n x = 0 := by
  let d : ℕ → ℤ := fun n => match M (r n).1 (r n).2.2.1 with
    | some (_, true, _) => 1
    | _ => -1
  let h : ℕ → ℤ := fun n => Nat.rec 0 (fun k p => p + d k) n
  let t : ℕ → ℤ → Fin 12 := fun n => ru (r n).2.1 (r n).2.2.1 (r n).2.2.2 (h n)
  have ht : ∀ n, t n (h n) = (r n).2.2.1 := by intro n; show ru _ _ _ _ _ = _; unfold ru; simp
  refine ⟨h, t, fun n => ?_, ht, fun n => ⟨h n - 1 - (r n).2.1.length, h n + 1 + (r n).2.2.2.length, by omega, by omega, ?_, ?_⟩⟩
  · have e := hr n
    have hs : h (n + 1) = h n + d n := rfl
    unfold step at e
    show ∃ y m, M (r n).1 (t n (h n)) = _ ∧ _
    rw [ht]
    split at e
    · cases e
    · rename_i y p e1
      have e2 := (Option.some.inj e).symm
      have hd : d n = 1 := by show (match M (r n).1 (r n).2.2.1 with | some (_, true, _) => (1 : ℤ) | _ => -1) = 1; rw [e1]
      refine ⟨y, true, by show M (r n).1 (r n).2.2.1 = some (y, true, (r (n+1)).1); rw [e1, e2], fun x => ?_, by rw [hs, hd]; rfl⟩
      show ru _ _ _ (h (n + 1)) x = _
      rw [hs, hd, e2]; exact ru_right _ _ _ _ _ _
    · rename_i y p e1
      have e2 := (Option.some.inj e).symm
      have hd : d n = -1 := by show (match M (r n).1 (r n).2.2.1 with | some (_, true, _) => (1 : ℤ) | _ => -1) = -1; rw [e1]
      refine ⟨y, false, by show M (r n).1 (r n).2.2.1 = some (y, false, (r (n+1)).1); rw [e1, e2], fun x => ?_, by rw [hs, hd]; rfl⟩
      show ru _ _ _ (h (n + 1)) x = _
      rw [hs, hd, e2]; exact ru_left _ _ _ _ _ _
  · intro x hx
    show ru _ _ _ _ _ = _
    unfold ru
    rw [ite_eq_left (by omega), getD_out]; omega
  · intro x hx
    show ru _ _ _ _ _ = _
    unfold ru
    rw [ite_eq_right (by omega), ite_eq_right (by omega), getD_out]; omega

structure Aut where
  nT : ℕ
  nL : ℕ
  nR : ℕ

  nx : List (ℕ × ℕ)
  tL : ℕ
  tR : ℕ
  S : ℕ

namespace Aut
def dL (A : Aut) (t s l : ℕ) : ℕ := (A.tL >>> (5 * ((t * 12 + s) * A.nL + l))) &&& 31
def dR (A : Aut) (t s r : ℕ) : ℕ := (A.tR >>> (5 * ((t * 12 + s) * A.nR + r))) &&& 31

def row (A : Aut) (q s t l : ℕ) : ℕ := (A.S >>> ((((q * 12 + s) * A.nT + t) * A.nL + l) * A.nR)) &&& (2 ^ A.nR - 1)
def bit (n k : ℕ) : Bool := Nat.beq ((n >>> k) &&& 1) 1
def mem (A : Aut) (q s t l r : ℕ) : Bool := bit (A.row q s t l) r

def chk1 (A : Aut) (ok : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (q s t l : ℕ) (i : Option (Fin 12 × Bool × Fin 16)) : Bool :=
  let w := A.row q s t l
  bif Nat.beq w 0 then true else
  match i with
  | none => true
  | some (y, true, p) =>
    let l' := A.dL t y.val l
    A.nx.all fun e => bif Nat.beq e.1 t then
      (List.range 12).all fun s' => let w' := A.row p.val s' e.2 l'
        (List.range A.nR).all fun r' => let r := A.dR e.2 s' r'
          bif bit w r then bif ok q s t l r then Nat.blt l' A.nL && bit w' r' else true else true
      else true
  | some (y, false, p) =>
    A.nx.all fun e => bif Nat.beq e.2 t then
      (List.range 12).all fun s' => (List.range A.nL).all fun l' => bif Nat.beq (A.dL e.1 s' l') l then
          let w' := A.row p.val s' e.1 l'
          (List.range A.nR).all fun r => bif bit w r then bif ok q s t l r then let r' := A.dR t y.val r
            Nat.blt r' A.nR && bit w' r' else true else true
        else true
      else true
def chk (A : Aut) (ok : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (q : Fin 16) : Bool :=
  (List.finRange 12).all fun s => (List.range A.nT).all fun t => (List.range A.nL).all fun l => chk1 A ok q.val s.val t l (M q s)

structure Inv (A : Aut) (τ : ℤ → ℕ) (q : Fin 16) (h : ℤ) (t : ℤ → Fin 12) (cL cR : ℤ → ℕ) : Prop where
  bL : ∀ x, x ≤ h → cL x < A.nL
  bR : ∀ x, h ≤ x → cR x < A.nR
  eL : ∀ x, x < h → cL (x + 1) = A.dL (τ x) (t x).val (cL x)
  eR : ∀ x, h < x → cR (x - 1) = A.dR (τ x) (t x).val (cR x)
  m : A.mem q.val (t h).val (τ h) (cL h) (cR h) = true

theorem inv_step {A : Aut} {ok} (hc : ∀ q, A.chk ok q = true) {τ : ℤ → ℕ} (hτ : ∀ x, τ x < A.nT) (hn : ∀ x, (τ x, τ (x + 1)) ∈ A.nx)
    {q h t n} (hp : StepAt q h t n) {cL cR} (i : A.Inv τ (q n) (h n) (t n) cL cR)
    (hok : ok (q n).val (t n (h n)).val (τ (h n)) (cL (h n)) (cR (h n)) = true) :
    ∃ cL cR, A.Inv τ (q (n + 1)) (h (n + 1)) (t (n + 1)) cL cR := by
  obtain ⟨y, m, e, ht, hh⟩ := hp
  obtain ⟨bL, bR, eL, eR, im⟩ := i
  have c := hc (q n)
  unfold chk at c
  rw [List.all_eq_true] at c
  have c := c (t n (h n)) (List.mem_finRange _)
  rw [List.all_eq_true] at c
  have c := c (τ (h n)) (List.mem_range.2 (hτ _))
  rw [List.all_eq_true] at c
  have c := c (cL (h n)) (List.mem_range.2 (bL _ (Int.le_refl _)))
  rw [e] at c
  unfold chk1 at c
  have w0 : Nat.beq (A.row (q n).val (t n (h n)).val (τ (h n)) (cL (h n))) 0 = false := by
    cases hb : Nat.beq (A.row (q n).val (t n (h n)).val (τ (h n)) (cL (h n))) 0 with
    | false => rfl
    | true =>
      have := Nat.eq_of_beq_eq_true hb
      unfold mem at im; rw [this] at im; simp [bit] at im
  simp only [w0, Bool.cond_false] at c
  have hy : t (n + 1) (h n) = y := by rw [ht, ite_eq_left rfl]
  have ho : ∀ x, x ≠ h n → t (n + 1) x = t n x := fun x hx => by rw [ht, ite_eq_right hx]
  have bb : ∀ x, Nat.beq x x = true := fun x => Nat.beq_refl x
  cases m with
  | true =>
    simp only at c
    rw [ite_eq_left rfl] at hh
    rw [List.all_eq_true] at c
    have c := c _ (hn (h n))
    simp only [bb, Bool.cond_true] at c
    rw [List.all_eq_true] at c
    have c := c (t (n + 1) (h n + 1)).val (List.mem_range.2 (Fin.isLt _))
    rw [List.all_eq_true] at c
    have c := c (cR (h n + 1)) (List.mem_range.2 (bR _ (by omega)))
    have e1 := eR (h n + 1) (by omega)
    rw [show h n + 1 - 1 = h n by omega, ← ho _ (by omega)] at e1
    rw [← e1] at c
    simp only [show bit (A.row (q n).val (t n (h n)).val (τ (h n)) (cL (h n))) (cR (h n)) = true from im, hok, Bool.cond_true, Bool.and_eq_true] at c
    obtain ⟨c1, c2⟩ := c
    refine ⟨fun x => if x = h n + 1 then A.dL (τ (h n)) y.val (cL (h n)) else cL x, cR, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [hh] at hx
      by_cases h2 : x = h n + 1
      · simp only [ite_eq_left h2]; exact Nat.le_of_ble_eq_true c1
      · simp only [ite_eq_right h2]; exact bL _ (by omega)
    · intro x hx; rw [hh] at hx; exact bR _ (by omega)
    · intro x hx
      rw [hh] at hx
      by_cases h2 : x = h n
      · subst h2
        simp only [ite_true]
        rw [ite_eq_right (by omega), hy]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ho _ h2]; exact eL _ (by omega)
    · intro x hx; rw [hh] at hx; rw [ho _ (by omega)]; exact eR _ (by omega)
    · rw [hh]; simp only [ite_true]; exact c2
  | false =>
    simp only at c
    rw [ite_eq_right (by decide)] at hh
    rw [List.all_eq_true] at c
    have c := c _ (hn (h n - 1))
    rw [show h n - 1 + 1 = h n by omega] at c
    simp only [bb, Bool.cond_true] at c
    rw [List.all_eq_true] at c
    have c := c (t (n + 1) (h n - 1)).val (List.mem_range.2 (Fin.isLt _))
    rw [List.all_eq_true] at c
    have c := c (cL (h n - 1)) (List.mem_range.2 (bL _ (by omega)))
    have e1 := eL (h n - 1) (by omega)
    rw [show h n - 1 + 1 = h n by omega, ← ho _ (by omega)] at e1
    simp only [← e1, bb, Bool.cond_true] at c
    rw [List.all_eq_true] at c
    have c := c (cR (h n)) (List.mem_range.2 (bR _ (Int.le_refl _)))
    simp only [show bit (A.row (q n).val (t n (h n)).val (τ (h n)) (cL (h n))) (cR (h n)) = true from im, hok, Bool.cond_true, Bool.and_eq_true] at c
    obtain ⟨c1, c2⟩ := c
    refine ⟨cL, fun x => if x = h n - 1 then A.dR (τ (h n)) y.val (cR (h n)) else cR x, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; rw [hh] at hx; exact bL _ (by omega)
    · intro x hx
      rw [hh] at hx
      by_cases h2 : x = h n - 1
      · simp only [ite_eq_left h2]; exact Nat.le_of_ble_eq_true c1
      · simp only [ite_eq_right h2]; exact bR _ (by omega)
    · intro x hx; rw [hh] at hx; rw [ho _ (by omega)]; exact eL _ (by omega)
    · intro x hx
      rw [hh] at hx
      by_cases h2 : x = h n
      · subst h2
        simp only [ite_true]
        rw [ite_eq_right (by omega), hy]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ho _ h2]; exact eR _ (by omega)
    · rw [hh]; simp only [ite_true]; exact c2

theorem inv_until {A : Aut} {ok} (hc : ∀ q, A.chk ok q = true) {τ : ℤ → ℕ} (hτ : ∀ x, τ x < A.nT) (hn : ∀ x, (τ x, τ (x + 1)) ∈ A.nx)
    {q h t} {n0 : ℕ} (hp : ∀ n, n0 ≤ n → StepAt q h t n) (h0 : ∃ cL cR, A.Inv τ (q n0) (h n0) (t n0) cL cR) (n : ℕ) (hn0 : n0 ≤ n)
    (hok : ∀ m, n0 ≤ m → m < n → ∀ cL cR, A.Inv τ (q m) (h m) (t m) cL cR → ok (q m).val (t m (h m)).val (τ (h m)) (cL (h m)) (cR (h m)) = true) :
    ∃ cL cR, A.Inv τ (q n) (h n) (t n) cL cR := by
  induction n with
  | zero => obtain rfl : n0 = 0 := by omega
            exact h0
  | succ n ih =>
    by_cases h2 : n0 = n + 1
    · rw [← h2]; exact h0
    · obtain ⟨cL, cR, i⟩ := ih (by omega) (fun m h1 h2 => hok m h1 (by omega))
      exact inv_step hc hτ hn (hp n (by omega)) i (hok n (by omega) (by omega) cL cR i)
end Aut
end M16x12.F
