import IntermediateMachine.M16x12.RunBase
/-! The closed-set theorem of `RunBase` for larger tables. -/

namespace M16x12.F
open IntermediateMachine
theorem bit_tb (n k : ℕ) : Aut.bit n k = n.testBit k := by
  unfold Aut.bit
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  apply Bool.eq_iff_iff.2
  rw [decide_eq_true_iff]
  exact ⟨Nat.eq_of_beq_eq_true, fun h => by rw [h]; rfl⟩

structure AutR where
  nT : ℕ
  nL : ℕ
  nR : ℕ
  nx : List (ℕ × ℕ)
  tL : ℕ
  tR : ℕ

  iL : ℕ
  iR : ℕ
  row : ℕ → ℕ → ℕ → ℕ → ℕ

namespace AutR
export Aut (bit)
def dL (A : AutR) (t s l : ℕ) : ℕ := (A.tL >>> (7 * ((t * 12 + s) * A.nL + l))) &&& 127
def dR (A : AutR) (t s r : ℕ) : ℕ := (A.tR >>> (7 * ((t * 12 + s) * A.nR + r))) &&& 127
def vL (A : AutR) (t s l : ℕ) : ℕ := (A.iL >>> (A.nL * ((t * 12 + s) * A.nL + l))) &&& (2 ^ A.nL - 1)
def vR (A : AutR) (t s r : ℕ) : ℕ := (A.iR >>> (A.nR * ((t * 12 + s) * A.nR + r))) &&& (2 ^ A.nR - 1)
def mem (A : AutR) (q s t l r : ℕ) : Bool := bit (A.row q s t l) r
def sub (a b : ℕ) : Bool := Nat.beq (a &&& b) a
theorem sub_bit {a b k : ℕ} (h : sub a b = true) (ha : bit a k = true) : bit b k = true := by
  have e := Nat.eq_of_beq_eq_true h
  rw [bit_tb] at *
  rw [← e, Nat.testBit_and, Bool.and_eq_true] at ha
  exact ha.2

def Comp (A : AutR) : Prop := (∀ t, t < A.nT → ∀ s, s < 12 → ∀ l, l < A.nL → A.dL t s l < A.nL → bit (A.vL t s (A.dL t s l)) l = true) ∧
  ∀ t, t < A.nT → ∀ s, s < 12 → ∀ r, r < A.nR → A.dR t s r < A.nR → bit (A.vR t s (A.dR t s r)) r = true

def chk1 (A : AutR) (ok : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (q s t l : ℕ) (i : Option (Fin 12 × Bool × Fin 16)) : Bool :=
  let w := A.row q s t l
  bif Nat.beq w 0 then true else
  match i with
  | none => true
  | some (y, true, p) =>
    let l' := A.dL t y.val l
    A.nx.all fun e => bif Nat.beq e.1 t then
      (List.range A.nR).all fun r => bif bit w r then bif ok q s t l r then
        Nat.blt l' A.nL && (List.range 12).all fun s' => sub (A.vR e.2 s' r) (A.row p.val s' e.2 l') else true else true
      else true
  | some (y, false, p) =>
    A.nx.all fun e => bif Nat.beq e.2 t then
      (List.range 12).all fun s' => let v := A.vL e.1 s' l
        bif Nat.beq v 0 then true else (List.range A.nL).all fun l' => bif bit v l' then
          let w' := A.row p.val s' e.1 l'
          (List.range A.nR).all fun r => bif bit w r then bif ok q s t l r then let r' := A.dR t y.val r
            Nat.blt r' A.nR && bit w' r' else true else true
        else true
      else true
def chk (A : AutR) (ok : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (q : Fin 16) : Bool :=
  (List.finRange 12).all fun s => (List.range A.nT).all fun t => (List.range A.nL).all fun l => chk1 A ok q.val s.val t l (M q s)

structure Inv (A : AutR) (τ : ℤ → ℕ) (q : Fin 16) (h : ℤ) (t : ℤ → Fin 12) (cL cR : ℤ → ℕ) : Prop where
  bL : ∀ x, x ≤ h → cL x < A.nL
  bR : ∀ x, h ≤ x → cR x < A.nR
  eL : ∀ x, x < h → cL (x + 1) = A.dL (τ x) (t x).val (cL x)
  eR : ∀ x, h < x → cR (x - 1) = A.dR (τ x) (t x).val (cR x)
  m : A.mem q.val (t h).val (τ h) (cL h) (cR h) = true

theorem inv_step {A : AutR} {ok} (hk : A.Comp) (hc : ∀ q, A.chk ok q = true) {τ : ℤ → ℕ} (hτ : ∀ x, τ x < A.nT) (hn : ∀ x, (τ x, τ (x + 1)) ∈ A.nx)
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
    have c := c (cR (h n)) (List.mem_range.2 (bR _ (Int.le_refl _)))
    have e1 := eR (h n + 1) (by omega)
    rw [show h n + 1 - 1 = h n by omega, ← ho _ (by omega)] at e1
    simp only [show bit (A.row (q n).val (t n (h n)).val (τ (h n)) (cL (h n))) (cR (h n)) = true from im, hok, Bool.cond_true, Bool.and_eq_true] at c
    obtain ⟨c1, c⟩ := c
    rw [List.all_eq_true] at c
    have c := c (t (n + 1) (h n + 1)).val (List.mem_range.2 (Fin.isLt _))
    have c2 : bit (A.row (q (n + 1)).val (t (n + 1) (h n + 1)).val (τ (h n + 1)) (A.dL (τ (h n)) y.val (cL (h n)))) (cR (h n + 1)) = true := by
      refine sub_bit c ?_
      rw [e1]
      exact hk.2 _ (hτ _) _ (Fin.isLt _) _ (bR _ (by omega)) (by rw [← e1]; exact bR _ (Int.le_refl _))
    have c : Nat.blt (A.dL (τ (h n)) y.val (cL (h n))) A.nL = true ∧ _ := ⟨c1, c2⟩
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
    have e1 := eL (h n - 1) (by omega)
    rw [show h n - 1 + 1 = h n by omega, ← ho _ (by omega)] at e1
    have hv : bit (A.vL (τ (h n - 1)) (t (n + 1) (h n - 1)).val (cL (h n))) (cL (h n - 1)) = true := by
      rw [e1]
      exact hk.1 _ (hτ _) _ (Fin.isLt _) _ (bL _ (by omega)) (by rw [← e1]; exact bL _ (Int.le_refl _))
    have v0 : Nat.beq (A.vL (τ (h n - 1)) (t (n + 1) (h n - 1)).val (cL (h n))) 0 = false := by
      apply Bool.eq_false_iff.2
      intro hb
      rw [Nat.eq_of_beq_eq_true hb] at hv; simp [bit] at hv
    simp only [v0, Bool.cond_false] at c
    rw [List.all_eq_true] at c
    have c := c (cL (h n - 1)) (List.mem_range.2 (bL _ (by omega)))
    simp only [hv, Bool.cond_true] at c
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

theorem inv_until {A : AutR} {ok} (hk : A.Comp) (hc : ∀ q, A.chk ok q = true) {τ : ℤ → ℕ} (hτ : ∀ x, τ x < A.nT) (hn : ∀ x, (τ x, τ (x + 1)) ∈ A.nx)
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
      exact inv_step hk hc hτ hn (hp n (by omega)) i (hok n (by omega) (by omega) cL cR i)
end AutR
end M16x12.F
