import IntermediateMachine.A3.Term.Main
/-! # All bit strings

Every bit string is either an input `input n q`, for exactly one pair `(n, q)`, or has no `false` at an even position.
On every string of the second kind the term applied to the string has a weak head normal form. -/
namespace A3.Term

/-- No `false` at an even position (positions start at 0). -/
def NoMarker (w : List Bool) : Prop := ∀ i, w[2 * i]? ≠ some false

theorem noMarker_cons_cons (a b : Bool) (l : List Bool) : NoMarker (a :: b :: l) ↔ a = true ∧ NoMarker l := by
  constructor
  · intro h
    refine ⟨?_, fun i => ?_⟩
    · have := h 0; cases a <;> simp at this ⊢
    · have := h (i + 1)
      rwa [show 2 * (i + 1) = 2 * i + 1 + 1 by omega, List.getElem?_cons_succ, List.getElem?_cons_succ] at this
  · rintro ⟨rfl, h⟩ i
    cases i with
    | zero => simp
    | succ i =>
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega, List.getElem?_cons_succ, List.getElem?_cons_succ]
      exact h i

theorem not_noMarker_false (l : List Bool) : ¬ NoMarker (false :: l) := fun h => h 0 rfl

theorem input_nil (q : List Bool) : input [] q = false :: q := rfl
theorem input_snoc (n : List Bool) (b : Bool) (q : List Bool) : input (n ++ [b]) q = true :: b :: input n q := by
  simp [input]

theorem input_or_noMarker : ∀ w : List Bool, (∃ n q, w = input n q) ∨ NoMarker w
  | [] => .inr fun i => by simp
  | false :: q => .inl ⟨[], q, rfl⟩
  | [true] => .inr fun i => by cases i <;> simp [Nat.mul_add]
  | true :: b :: l => by
    rcases input_or_noMarker l with ⟨n, q, h⟩ | h
    · exact .inl ⟨n ++ [b], q, by rw [input_snoc, h]⟩
    · exact .inr ((noMarker_cons_cons _ _ _).2 ⟨rfl, h⟩)

theorem not_noMarker_input (n q : List Bool) : ¬ NoMarker (input n q) := by
  induction n using List.reverseRecOn with
  | nil => exact not_noMarker_false q
  | append_singleton n b ih =>
    rw [input_snoc, noMarker_cons_cons]
    exact fun h => ih h.2

theorem input_inj {n q n' q' : List Bool} (h : input n q = input n' q') : n = n' ∧ q = q' := by
  induction n using List.reverseRecOn generalizing n' with
  | nil =>
    cases n' using List.reverseRecOn with
    | nil => exact ⟨rfl, (List.cons.inj h).2⟩
    | append_singleton m c => rw [input_nil, input_snoc] at h; cases h
  | append_singleton n b ih =>
    cases n' using List.reverseRecOn with
    | nil => rw [input_nil, input_snoc] at h; cases h
    | append_singleton m c =>
      rw [input_snoc, input_snoc] at h
      simp only [List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := ih h.2
      exact ⟨by rw [h.1], rfl⟩

/-- Every bit string is `input n q` for exactly one pair `(n, q)`, or it has no `false` at an even position,
and not both. -/
theorem words_dichotomy (w : List Bool) :
    ((∃! p : List Bool × List Bool, w = input p.1 p.2) ∧ ¬ NoMarker w) ∨
    ((¬ ∃ n q, w = input n q) ∧ NoMarker w) := by
  rcases input_or_noMarker w with ⟨n, q, rfl⟩ | h
  · refine .inl ⟨⟨(n, q), rfl, ?_⟩, not_noMarker_input n q⟩
    rintro ⟨n', q'⟩ h
    obtain ⟨rfl, rfl⟩ := input_inj h
    rfl
  · refine .inr ⟨?_, h⟩
    rintro ⟨n, q, rfl⟩
    exact not_noMarker_input n q h

/-! ### The strings with no marker -/

theorem final_of_fut {A : St} (h : Fut A Final) : Halts A := h

theorem loop_noMarker : ∀ w : List Bool, NoMarker w → ∀ (g p : Cl) (e : List Cl),
    Halts (.mk cW envW, [fixC (.mk cW envW), g, p, .mk (listTerm w) e])
  | [], _, g, p, e => by
    apply final_of_fut
    adv
    exact fut_now ⟨_, _, rfl⟩
  | false :: q, h, _, _, _ => absurd h (not_noMarker_false q)
  | [true], _, g, p, e => by
    apply final_of_fut
    adv
    exact fut_now ⟨_, _, rfl⟩
  | true :: b :: l, h, g, p, e => by
    apply final_of_fut
    have ih := loop_noMarker l ((noMarker_cons_cons _ _ _).1 h).2
    adv until cW
    rw [arg_listTerm]
    exact ih _ _ _

/-- On every bit string with no `false` at an even position, the term has a weak head normal form. -/
theorem mainTerm_noMarker (w : List Bool) (h : NoMarker w) : HasWHNF (.app mainTerm (listTerm w)) := by
  rw [halts_app mainTerm_closed (listTerm_closed _)]
  have start : Fut (.mk mainTerm [], [.mk (listTerm w) []])
      (· = (.mk cW envW, [fixC (.mk cW envW), .mk cGEN envW, dC, .mk (listTerm w) []])) := by
    adv until cW
    exact fut_now rfl
  exact Fut.halts start (loop_noMarker w h _ _ _)
end A3.Term
