import IntermediateMachine.M22x18.Term.WatchedTexts
/-! The `2^n` texts of the row `n`, watched during one budget. -/
namespace M22x18.Term
open A3.Term
open M22x18 (Cell haltsBy text X S Mprice xRun finalRun)

/-- `n` doublings of `f` give `2^n` applications of `f`. -/
theorem doubles {J base e} : ∀ (n : ℕ) (cc : Cp), IterC (.mk cTwo e) J n cc →
    ∀ i z, IterC J base i (fun s => (z, s)) → IterC J base (2 ^ n + i) fun s => cc (z :: s)
  | 0, cc, h, i, z, hz => by
    rw [show 2 ^ 0 + i = i + 1 by omega]
    exact ⟨z, hz, fun s => h _⟩
  | n + 1, cc, ⟨X, hX, h⟩, i, z, hz => by
    have h1 := doubles n _ hX i z hz
    have h2 := doubles n _ hX (2 ^ n + i) (.mk p17 (z :: X :: e)) (h1.pre fun s => by adv; exact fut_now rfl)
    rw [show 2 ^ (n + 1) + i = 2 ^ n + (2 ^ n + i) by rw [pow_succ]; omega]
    exact h2.pre fun s => use_eq (h _) (by adv; exact fut_now rfl)

/-- The `2^n` texts of the row `n`: `n+1` empty texts, then those of `n+1, …, 2^n - 1`. -/
def texts (n : ℕ) : List (List Bool) :=
  List.replicate (n + 1) [] ++ (List.range (2 ^ n - 1 - n)).map fun i => text (n + 1 + i)
theorem texts_length (n : ℕ) : (texts n).length = 2 ^ n := by
  have : n < 2 ^ n := Nat.lt_two_pow_self
  simp only [texts, List.length_append, List.length_replicate, List.length_map, List.length_range]; omega
theorem mem_texts {n l} : l ∈ texts n ↔ l = [] ∨ ∃ x ∈ X n, l = text x := by
  have : n < 2 ^ n := Nat.lt_two_pow_self
  simp only [texts, List.mem_append, List.mem_replicate, List.mem_map, List.mem_range, X, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro (⟨_, h⟩ | ⟨i, h, rfl⟩)
    · exact .inl h
    · exact .inr ⟨_, ⟨by omega, by omega⟩, rfl⟩
  · rintro (h | ⟨x, ⟨h1, h2⟩, rfl⟩)
    · exact .inl ⟨by omega, h⟩
    · exact .inr ⟨x - (n + 1), by omega, by congr 1; omega⟩
theorem runGo_nil : ∀ f q u T, M22x18.runGo [] q u T f = none
  | 0, _, _, _ => rfl
  | f + 1, q, u, T => by rw [M22x18.runGo]; exact runGo_nil f q u (T + 1)
theorem haltsBy_nil (f q) : haltsBy [] q f = none := runGo_nil f q 0 0
theorem sum_range (g : ℕ → ℕ) : ∀ k, ((List.range k).map g).sum = ∑ i ∈ Finset.range k, g i
  | 0 => rfl
  | k + 1 => by rw [List.range_succ, List.map_append, List.sum_append, sum_range g k, Finset.sum_range_succ]; simp
theorem sum_erasures (n f : ℕ) : ((texts n).map (eff f)).sum = S f n := by
  have h : n < 2 ^ n := Nat.lt_two_pow_self
  have e0 : eff f [] = 0 := by simp [eff, haltsBy_nil]
  have eX : X n = (Finset.range (2 ^ n - 1 - n)).map (addLeftEmbedding (n + 1)) := by
    ext x
    simp only [X, Finset.mem_filter, Finset.mem_range, Finset.mem_map, addLeftEmbedding_apply]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨x - (n + 1), by omega, by omega⟩
    · rintro ⟨i, h1, rfl⟩; omega
  unfold S
  rw [texts, List.map_append, List.sum_append, List.map_replicate, e0, List.sum_replicate, smul_zero, Nat.zero_add, List.map_map,
    sum_range, eX, Finset.sum_map]
  rfl
theorem price_le_iff (n f m : ℕ) : (∀ l ∈ texts n, ∀ T u, haltsBy l [.tok] f = some (T, u) → T ≤ m) ↔ Mprice f n ≤ m := by
  unfold Mprice
  rw [Finset.sup_le_iff]
  constructor
  · intro h x hx
    cases e : xRun x f with
    | none => simp
    | some p => exact h _ (mem_texts.2 (.inr ⟨x, hx, rfl⟩)) p.1 p.2 e
  · intro h l hl T u e
    rcases mem_texts.1 hl with rfl | ⟨x, hx, rfl⟩
    · rw [haltsBy_nil] at e; cases e
    · have := h x hx
      rw [show xRun x f = some (T, u) from e] at this; exact this

theorem pp_sl {e7 a6 a5 a4 a3 a2 eY a0} : ∀ i p Lam, SL (E7 e7 a6 a5 a4 a3 a2 eY a0) p Lam →
    PP ((List.range i).map fun i => text (p + 1 + i)) fun s => (Lam, s)
  | 0, _, _, _ => trivial
  | i + 1, p, Lam, h => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    intro k s
    refine (h.out k s).andThen ?_
    rintro _ ⟨h1, T, h2, h3, rfl⟩
    refine fut_now ⟨h1, T, h2, ?_, rfl⟩
    have := pp_sl i (p + 1) T h3
    refine (congrArg (fun g => PP ((List.range i).map g) fun s => (T, s)) ?_).mp this
    funext j; simp only [Function.comp]; congr 1; omega
theorem PP.pre {c c' : Cp} (h : ∀ s, Fut (c s) (· = c' s)) : ∀ {ls}, PP ls c' → PP ls c
  | [], _ => trivial
  | _ :: _, k => fun x s => use_eq (h _) (k x s)
/-- `cons I` adds an empty text. -/
theorem pp_empty {ls Lam e e'} {F : Cl} (hF : ∀ z s, Fut (F, z :: s) (· = (.mk cCons e, .mk cI e' :: z :: s))) (h : PP ls fun s => (Lam, s)) :
    PP ([] :: ls) fun s => (F, Lam :: s) := fun k s => by
  refine use_eq (hF _ _) ?_
  adv; exact fut_now ⟨_, _, DL.nil RB _, h, rfl⟩
theorem pp_iter {ls F z e e'} (hF : ∀ z s, Fut (F, z :: s) (· = (.mk cCons e, .mk cI e' :: z :: s))) (h : PP ls fun s => (z, s)) :
    ∀ n cc, IterC F z n cc → PP (List.replicate n [] ++ ls) cc
  | 0, _, k => h.pre k
  | n + 1, _, ⟨_, hX, k⟩ => (pp_empty hF (pp_iter hF h n _ hX)).pre k
end M22x18.Term
