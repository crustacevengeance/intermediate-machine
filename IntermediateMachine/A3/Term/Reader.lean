import IntermediateMachine.A3.Term.SKStep
/-! The reader `E`: it reads a program from a stream of bits, as `A3.readF` does. -/
namespace A3.Term
open A3 (Tm readF)

/-- The last `n` binary digits of `x`, followed by zeros. -/
def textBits (x n : ℕ) : ℕ → Prop := fun i => i < n ∧ x.testBit (n - 1 - i) = true
theorem textBits_succ (x n) : (fun i => textBits x (n + 1) (i + 1)) = textBits x n := by
  funext i; unfold textBits
  rw [show n + 1 - 1 - (i + 1) = n - 1 - i by omega]; simp
theorem textBits_zero (x) : (fun i => textBits x 0 (i + 1)) = textBits x 0 := by
  funext i; unfold textBits; simp
theorem textBits_pred (x n) : (fun i => textBits x n (i + 1)) = textBits x (n - 1) := by
  cases n with
  | zero => exact textBits_zero x
  | succ n => exact textBits_succ x n

theorem readF_length_le (x) : ∀ f n, (readF x f n).2 ≤ n := by
  intro f
  induction f with
  | zero => intro n; simp [readF]
  | succ f ih =>
    intro n
    cases n with
    | zero => simp [readF]
    | succ n =>
      rw [readF]; split
      · exact ((ih _).trans (ih _)).trans (Nat.le_succ _)
      · simp only; omega

abbrev yC : Cl := .mk cY []
abbrev envE : List Cl := [consC, yC]
abbrev fixE : Cl := fixC (.mk cE envE)

open Classical in
/-- Reading `0 b`. -/
theorem read_leaf {x n c p s} (hp : BitStream (textBits x n) p) (h0 : ¬ textBits x n 0) :
    Fut (.mk cE envE, fixE :: c :: p :: s) fun B => ∃ X p', B = (c, X :: p' :: s) ∧ TmRep (if textBits x (n - 1) 0 then .K else .S) X ∧
      BitStream (textBits x (n - 1 - 1)) p' := by
  adv; refine hp.out.use fun b T hb hT => ?_
  rw [textBits_pred] at hT
  adv; refine use_eq (hb.1 h0 _ _ _) ?_
  adv; refine hT.out.use fun b T hb hT => ?_
  rw [textBits_pred] at hT
  adv; refine fut_now ⟨_, _, rfl, ?_, hT⟩
  split
  · rename_i h; exact KRep.red (fun s => by adv; exact hb.2 h _ _ _) (krep_code _)
  · rename_i h; exact SRep.red (fun s => by adv; exact hb.1 h _ _ _) (srep_code _ _ _ _ _ _ _)

open Classical in
theorem reader (x : ℕ) : ∀ f n, n ≤ f → ∀ c p s, BitStream (textBits x n) p →
    Fut (.mk cE envE, fixE :: c :: p :: s) fun B => ∃ X p', B = (c, X :: p' :: s) ∧ TmRep (readF x f n).1 X ∧
      BitStream (textBits x (readF x f n).2) p' := by
  intro f
  induction f with
  | zero =>
    intro n hn c p s hp
    obtain rfl : n = 0 := by omega
    have := read_leaf (c := c) (s := s) hp (by simp [textBits])
    simpa [textBits, readF] using this
  | succ f ih =>
    intro n hn c p s hp
    cases n with
    | zero =>
      have := read_leaf (c := c) (s := s) hp (by simp [textBits])
      simpa [textBits, readF] using this
    | succ n =>
      by_cases h : x.testBit n = true
      · have h0 : textBits x (n + 1) 0 := ⟨by omega, by simpa using h⟩
        rw [show readF x (f + 1) (n + 1) = (.app (readF x f n).1 (readF x f (readF x f n).2).1,
          (readF x f (readF x f n).2).2) by rw [readF, ite_eq_left h]]
        adv; refine hp.out.use fun b T hb hT => ?_
        rw [textBits_succ] at hT
        adv; refine use_eq (hb.2 h0 _ _ _) ?_
        adv until cE
        refine (ih n (by omega) _ _ _ hT).andThen ?_
        rintro _ ⟨X, p1, rfl, hX, hp1⟩
        adv until cE
        refine (ih _ ((readF_length_le x f n).trans (by omega)) _ _ _ hp1).andThen ?_
        rintro _ ⟨Y, p2, rfl, hY, hp2⟩
        adv; exact fut_now ⟨_, _, rfl, apprep_code hX hY _ _ _ _ _ _, hp2⟩
      · have h0 : ¬ textBits x (n + 1) 0 := by rintro ⟨_, h'⟩; exact h (by simpa using h')
        have := read_leaf (c := c) (s := s) hp h0
        rw [show readF x (f + 1) (n + 1) = (if 0 < n ∧ x.testBit (n - 1) then .K else .S, n - 1) by
          rw [readF, ite_eq_right h]]
        simpa [textBits] using this
end A3.Term
