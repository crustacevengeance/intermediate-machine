import IntermediateMachine.M16x12.Ruler
import IntermediateMachine.M22x18.SetA
import Mathlib.Data.List.Lemmas
/-! Coding of the queue on the tape and the shape invariant. -/

namespace M16x12Half
open D Relation
open M22x18 (Cell Cmd parse round roundDel)

def dg (b : Bool) : Fin 12 := bif b then 2 else 1
def ra (b : Bool) : Fin 12 := bif b then 4 else 3
def enc : Cell → Fin 12
  | .bit false => 3
  | .bit true => 4
  | .tok => 9
  | .spec => 7

def tl (J u : ℕ) (q : List Cell) : List (Fin 12) := List.replicate J 6 ++ (List.replicate u 5 ++ q.map enc)

def qq (s : Bool) (k : ℕ) (W : List Bool) : List Cell :=
  (bif s then [Cell.spec] else []) ++ (List.replicate k Cell.tok ++ W.map Cell.bit)

def Ok (J u : ℕ) (q : List Cell) : Prop := ∃ s k W, q = qq s k W ∧ (u = 0 → 1 ≤ k) ∧ (s = true → J = 0 ∧ u = 0)

theorem fa_dg {P : Fin 12 → Prop} (h1 : P 1) (h2 : P 2) (w : List Bool) : ∀ s ∈ w.map dg, P s := by
  intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.1 hs; cases b <;> assumption
theorem fa_ra {P : Fin 12 → Prop} (h1 : P 3) (h2 : P 4) (w : List Bool) : ∀ s ∈ w.map ra, P s := by
  intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.1 hs; cases b <;> assumption
theorem fa_rep {P : Fin 12 → Prop} {a : Fin 12} (h : P a) (n : ℕ) : ∀ s ∈ List.replicate n a, P s := by
  intro s hs; rw [List.eq_of_mem_replicate hs]; exact h
theorem fa_enc {P : Fin 12 → Prop} (h1 : P 3) (h2 : P 4) (h3 : P 9) (q : List Cell) (hq : Cell.spec ∉ q) : ∀ s ∈ q.map enc, P s := by
  intro s hs; obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hs
  rcases c with (_ | _) | _ | _
  · exact h1
  · exact h2
  · exact h3
  · exact absurd hc hq
theorem fa_app {P : Fin 12 → Prop} {v w : List (Fin 12)} (h1 : ∀ s ∈ v, P s) (h2 : ∀ s ∈ w, P s) : ∀ s ∈ v ++ w, P s :=
  List.forall_mem_append.2 ⟨h1, h2⟩
theorem fa_rev {P : Fin 12 → Prop} {v : List (Fin 12)} (h1 : ∀ s ∈ v, P s) : ∀ s ∈ v.reverse, P s :=
  fun s hs => h1 s (List.mem_reverse.1 hs)

theorem enc_bit (W : List Bool) : (W.map Cell.bit).map enc = W.map ra := by
  rw [List.map_map]; congr 1; funext b; cases b <;> rfl
theorem qq_enc (s k W) : (qq s k W).map enc = (bif s then [7] else []) ++ (List.replicate k 9 ++ W.map ra) := by
  cases s <;> simp [qq, enc, ← enc_bit]
theorem qq_snoc (s k W) (x : Bool) : qq s k W ++ [Cell.bit x] = qq s k (W ++ [x]) := by simp [qq]

theorem spec_not_data (k : ℕ) (W : List Bool) : Cell.spec ∉ List.replicate k Cell.tok ++ W.map Cell.bit := by
  simp [List.mem_append, List.mem_replicate]

theorem Ok.sp {J u q} (h : Ok J u q) : Cell.spec ∉ q.tail := by
  obtain ⟨s, k, W, rfl, _, _⟩ := h
  cases s
  · exact fun hm => spec_not_data k W (List.mem_of_mem_tail hm)
  · exact spec_not_data k W
theorem Ok.s0 {J u q} (h : Ok J u q) : ∀ q', q = Cell.spec :: q' → J = 0 ∧ u = 0 := by
  obtain ⟨s, k, W, rfl, _, h2⟩ := h
  intro q' e
  cases s
  · exfalso
    have : Cell.spec ∈ List.replicate k Cell.tok ++ W.map Cell.bit := by
      have e' : List.replicate k Cell.tok ++ W.map Cell.bit = Cell.spec :: q' := e
      rw [e']; simp
    exact spec_not_data k W this
  · exact h2 rfl

theorem Ok.del {J u c q} (h : Ok J u (c :: q)) : Ok J (u + 1) q := by
  obtain ⟨s, k, W, e, _, _⟩ := h
  cases s with
  | true =>
    obtain ⟨-, rfl⟩ := List.cons.inj e
    exact ⟨false, k, W, rfl, by omega, by simp⟩
  | false =>
    cases k with
    | succ k =>
      obtain ⟨-, rfl⟩ := List.cons.inj e
      exact ⟨false, k, W, rfl, by omega, by simp⟩
    | zero =>
      cases W with
      | nil => cases e
      | cons b W =>
        obtain ⟨-, rfl⟩ := List.cons.inj e
        exact ⟨false, 0, W, rfl, by omega, by simp⟩
theorem Ok.app {J u c q} (h : Ok J u (c :: q)) (x : Bool) : Ok J u (if c.one then (c :: q) ++ [.bit x] else c :: q) := by
  split
  · obtain ⟨s, k, W, e, h1, h2⟩ := h
    exact ⟨s, k, W ++ [x], by rw [e, qq_snoc], h1, h2⟩
  · exact h

theorem ok_split {J u q} (h : Ok J u q) : ∃ Dd z rest, (∀ s ∈ Dd, idL 8 s) ∧ (z = 5 ∨ z = 9) ∧ (∀ s ∈ rest, idL 9 s) ∧
    (q.map enc).reverse ++ (List.replicate u 5 ++ List.replicate J 6) = Dd ++ z :: rest := by
  obtain ⟨s, k, W, rfl, h1, h2⟩ := h
  have hs : ∀ x ∈ (bif s then [(7 : Fin 12)] else []), idL 9 x := by cases s <;> simp <;> decide
  cases k with
  | zero =>
    obtain ⟨u, rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
    have : s = false := by cases s <;> simp_all
    subst this
    refine ⟨(W.map ra).reverse, 5, List.replicate u 5 ++ List.replicate J 6, fa_rev (fa_ra (by decide) (by decide) _), .inl rfl,
      fa_app (fa_rep (by decide) _) (fa_rep (by decide) _), ?_⟩
    simp [qq_enc, List.replicate_succ]
  | succ k =>
    refine ⟨(W.map ra).reverse, 9, List.replicate k 9 ++ ((bif s then [7] else []) ++ (List.replicate u 5 ++ List.replicate J 6)),
      fa_rev (fa_ra (by decide) (by decide) _), .inr rfl,
      fa_app (fa_rep (by decide) _) (fa_app hs (fa_app (fa_rep (by decide) _) (fa_rep (by decide) _))), ?_⟩
    cases s <;> simp [qq_enc, List.replicate_succ']

theorem tl_first {J u q} (h : Ok J u q) : ∃ s r, tl J u q = s :: r ∧ (s = 6 ∨ s = 5 ∨ s = 9 ∨ (s = 7 ∧ ∃ r', r = 9 :: r')) := by
  cases J with
  | succ J => exact ⟨6, _, by simp only [tl, List.replicate_succ, List.cons_append]; rfl, by simp⟩
  | zero =>
    cases u with
    | succ u => exact ⟨5, _, by simp only [tl, List.replicate_succ, List.cons_append, List.replicate_zero, List.nil_append]; rfl, by simp⟩
    | zero =>
      obtain ⟨s, k, W, rfl, h1, _⟩ := h
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := h1 rfl; omega⟩
      cases s
      · exact ⟨9, _, by simp [tl, qq_enc, List.replicate_succ]; rfl, by simp⟩
      · exact ⟨7, _, by simp [tl, qq_enc, List.replicate_succ]; rfl, .inr (.inr (.inr ⟨rfl, _, rfl⟩))⟩

theorem tl_snoc (J u q) (b : Bool) : tl J u q ++ [enc (.bit b)] = tl J u (q ++ [.bit b]) := by simp [tl]
theorem tl_del (J u : ℕ) (q : List Cell) (w : List Bool) :
    (w.map dg ++ (List.replicate J 6 ++ List.replicate u 5)) ++ (5 :: q.map enc) = w.map dg ++ tl J (u + 1) q := by
  simp [tl, List.replicate_succ']
end M16x12Half
