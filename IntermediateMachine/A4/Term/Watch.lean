import IntermediateMachine.A4.Term.Step
/-! The watchers (one stream of ticks for all the watched trees), the enumeration of trees by depth, and the reader. -/
namespace A4.Term
open A3.Term

abbrev KI : Lam := .lam (.lam (.var 0))
/-- The computation halts exactly at tick `k`. -/
def StopsAt (c : Cfg) (k : ℕ) : Prop := HaltsWithin c k ∧ ∀ k' < k, ¬ HaltsWithin c k'
abbrev fixM (em : List Cl) : Cl := fixC (.mk tM em)

theorem BitStream.red {γ w Z} (h : BitStream γ w) (r : ∀ s, Fut (Z, s) (· = (w, s))) : BitStream γ Z :=
  BitStream.mk fun k s => use_eq (r _) (h.out k s)

theorem watcher {c γ Z} (h : ∀ s, Fut (Z, s) fun B => ∃ l w em eb, Sm (.mk tBW eb) c l [] ∧ BitStream γ w ∧
      B = (.mk tM em, fixM em :: l :: w :: s)) : BitStream (fun k => γ k ∨ StopsAt c k) Z := by
  refine ⟨fun β Z => BitStream β Z ∨ ∃ c γ, β = (fun k => γ k ∨ StopsAt c k) ∧
    ∀ s, Fut (Z, s) fun B => ∃ l w em eb, Sm (.mk tBW eb) c l [] ∧ BitStream γ w ∧ B = (.mk tM em, fixM em :: l :: w :: s),
    .inr ⟨c, γ, rfl, h⟩, ?_⟩
  rintro β Z (h | ⟨c, γ, rfl, h⟩)
  · exact h.out.mono (fun _ h => h) fun _ => .inl
  intro k s
  refine (h (k :: s)).andThen ?_
  rintro _ ⟨l, w, em, eb, hl, hw, rfl⟩
  adv; refine hw.out.use fun b w' hb hw' => ?_
  adv
  rcases sm_cases _ l [] _ c le_rfl hl with ⟨h0, h1⟩ | ⟨h0, c', h1, h2⟩
  · refine (h1 _).andThen ?_
    rintro _ ⟨v, rfl⟩
    adv
    refine fut_now ⟨_, _, ?_, .inl ?_, rfl⟩
    · refine ⟨fun h => absurd (.inr ⟨h0, fun _ h => absurd h (Nat.not_lt_zero _)⟩) h, fun _ x y s => ?_⟩
      adv; exact fut_now rfl
    · have : (fun i => γ (i + 1) ∨ StopsAt c (i + 1)) = fun i => γ (i + 1) := by
        funext i; apply propext
        exact ⟨fun h => h.resolve_right fun h => h.2 0 (Nat.succ_pos _) h0, .inl⟩
      rw [this]; exact hw'
  · refine (h2 _ _).andThen ?_
    rintro _ ⟨u, rfl, hu⟩
    adv
    refine fut_now ⟨_, _, ?_, .inr ⟨c', fun i => γ (i + 1), ?_, fun s => ?_⟩, rfl⟩
    · have : (γ 0 ∨ StopsAt c 0) = γ 0 := propext ⟨fun h => h.resolve_right fun h => h0 h.1, .inl⟩
      simp only [this]; exact hb
    · funext i; apply propext
      refine or_congr .rfl ⟨fun h => ⟨(h1 i).1 h.1, fun k hk a => h.2 (k + 1) (by omega) ((h1 k).2 a)⟩,
        fun h => ⟨(h1 i).2 h.1, fun k hk a => ?_⟩⟩
      cases k with
      | zero => exact h0 a
      | succ k => exact h.2 k (by omega) ((h1 k).1 a)
    · adv until tM; exact fut_now ⟨_, _, _, _, hu, hw', rfl⟩

/-! ### Enumeration of the trees of bounded depth -/
/-- `f` puts on a stream the ticks `Q t` of the tree `t` -/
def Handler (Q : Tree → ℕ → Prop) (f : Cl) : Prop := ∀ t V γ w Z, VRep t.tm V → BitStream γ w →
  (∀ s, Fut (Z, s) (· = (f, V :: w :: s))) → BitStream (fun k => γ k ∨ Q t k) Z
/-- `g` does it for all the trees of depth `≤ d` -/
def Enum (d : ℕ) (g : Cl) : Prop := ∀ Q f γ w Z, Handler Q f → BitStream γ w →
  (∀ s, Fut (Z, s) (· = (g, f :: w :: s))) → BitStream (fun k => γ k ∨ ∃ t : Tree, t.depth ≤ d ∧ Q t k) Z

theorem depth_pos (t : Tree) : 1 ≤ t.depth := by cases t <;> simp [Tree.depth]
theorem enum_zero (e) : Enum 0 (.mk KI e) := by
  intro Q f γ w Z hf hw hZ
  have : (fun k => γ k ∨ ∃ t : Tree, t.depth ≤ 0 ∧ Q t k) = γ := by
    funext k; apply propext
    exact ⟨fun h => h.resolve_right fun ⟨t, h, _⟩ => by have := depth_pos t; omega, .inl⟩
  rw [this]
  exact BitStream.red hw fun s => use_eq (hZ s) (by adv; exact fut_now rfl)

abbrev yC : Cl := .mk cY []
abbrev xC : Cl := .mk tX []
abbrev pC : Cl := .mk tP []
abbrev e0 : List Cl := [yC, xC, pC]
abbrev fixE : Cl := fixC (.mk tE e0)

theorem handler_y {Q f} (hf : Handler Q f) {t : Tree} {V} (hV : VRep t.tm V) (q) :
    Handler (fun u => Q (t ◇ u)) (.mk tPy (V :: q :: f :: [])) := by
  intro u U γ w Z hU hw hZ
  exact hf (t ◇ u) _ γ w Z ⟨V, U, hV, hU, rapp_code U V q f []⟩ hw fun s => use_eq (hZ s) (by adv; exact fut_now rfl)
theorem handler_x {Q f d g} (hf : Handler Q f) (hg : Enum d g) :
    Handler (fun t k => ∃ u : Tree, u.depth ≤ d ∧ Q (t ◇ u) k) (.mk tPx (g :: f :: [])) := by
  intro t V γ w Z hV hw hZ
  exact hg _ _ γ w Z (handler_y hf hV g) hw fun s => use_eq (hZ s) (by adv; exact fut_now rfl)
theorem enum_succ {d g} (hg : Enum d g) (b w0 k E) : Enum (d + 1) (.mk tG (b :: w0 :: g :: k :: E :: e0)) := by
  intro Q f γ w Z hf hw hZ
  have h1 := hg _ _ γ w (.mk (.app (.app (.app (.var 9) (.var 1)) (.var 4)) (.var 0)) (w :: f :: b :: w0 :: g :: k :: E :: e0))
    (handler_x hf hg) hw fun s => by adv; exact fut_now rfl
  have h2 := hf .X xC _ _ Z (rx_code _) h1 fun s => use_eq (hZ s) (by adv; exact fut_now rfl)
  refine (congrArg (fun β => BitStream β Z) ?_).mp h2
  funext i; apply propext
  constructor
  · rintro ((h | ⟨t, h1, u, h2, h⟩) | h)
    · exact .inl h
    · exact .inr ⟨t ◇ u, by simp only [Tree.depth]; omega, h⟩
    · exact .inr ⟨.X, by simp [Tree.depth], h⟩
  · rintro (h | ⟨t, h1, h⟩)
    · exact .inl (.inl h)
    · cases t with
      | X => exact .inr h
      | app t u => simp only [Tree.depth] at h1; exact .inl (.inr ⟨t, by omega, u, by omega, h⟩)

/-! ### The reader -/
/-- The text of a tree. -/
def text : Tree → List Bool
  | .X => [false]
  | .app t u => true :: (text t ++ text u)

theorem reader (t : Tree) : ∀ k G d e rest s, Enum d G →
    Fut (.mk tE e0, fixE :: k :: G :: .mk (listTerm (text t ++ rest)) e :: s) fun B => ∃ V G' e',
      B = (k, V :: G' :: .mk (listTerm rest) e' :: s) ∧ VRep t.tm V ∧ Enum (d + t.len) G' := by
  induction t with
  | X =>
    intro k G d e rest s hG
    adv
    rw [arg_listTerm]
    exact fut_now ⟨_, _, _, rfl, rx_code _, enum_succ hG _ _ _ _⟩
  | app t u ht hu =>
    intro k G d e rest s hG
    simp only [text, List.cons_append, List.append_assoc]
    adv until tE
    rw [arg_listTerm]
    refine (ht _ _ _ _ _ _ (enum_succ hG _ _ _ _)).andThen ?_
    rintro _ ⟨V, G', e', rfl, hV, hG'⟩
    adv until tE
    refine (hu _ _ _ _ _ _ hG').andThen ?_
    rintro _ ⟨U, G'', e'', rfl, hU, hG''⟩
    adv
    refine fut_now ⟨_, _, _, rfl, ⟨V, U, hV, hU, rapp_code _ _ _ _ _⟩, ?_⟩
    rw [show d + (Tree.app t u).len = d + 1 + t.len + u.len by simp only [Tree.len]; omega]
    exact hG''

/-! ### Splitting a word, by an automaton: (number of trees still to read, number read, rest) -/
def scan (s : ℕ × ℕ × List Bool) (c : Bool) : ℕ × ℕ × List Bool :=
  if s.1 = 0 then (0, s.2.1, s.2.2 ++ [c]) else (cond c (s.1 + 1) (s.1 - 1), 2 * s.2.1 + cond c 1 0, s.2.2)
theorem scan_text (t : Tree) : ∀ k a, (text t).foldl scan (k + 1, a, []) = (k, t.put a, []) := by
  induction t with
  | X => intro k a; simp [text, scan, Tree.put]
  | app t u ht hu =>
    intro k a
    rw [text, List.foldl_cons, List.foldl_append,
      show scan (k + 1, a, []) true = (k + 1 + 1, 2 * a + 1, []) by simp [scan], ht, hu]
    rfl
theorem scan_rest (q : List Bool) : ∀ a l, q.foldl scan (0, a, l) = (0, a, l ++ q) := by
  induction q with
  | nil => simp
  | cons c q ih => intro a l; rw [List.foldl_cons, show scan (0, a, l) c = (0, a, l ++ [c]) by simp [scan], ih]; simp

/-- A word begins with the text of a tree, or the term halts on it (and the automaton detects this). -/
theorem reader_or (n : ℕ) : ∀ w : List Bool, w.length ≤ n → (∃ t q, w = text t ++ q ∧ q.length < w.length) ∨
    ((∀ k G d e, Enum d G → Halts (.mk tE e0, [fixE, k, G, .mk (listTerm w) e])) ∧
      ∀ k a, (w.foldl scan (k + 1, a, [])).1 ≠ 0) := by
  have empty : (∀ k G d e, Enum d G → Halts (.mk tE e0, [fixE, k, G, .mk (listTerm []) e])) ∧
      ∀ k a, (([] : List Bool).foldl scan (k + 1, a, [])).1 ≠ 0 := by
    refine ⟨fun k G d e _ => final_of_fut ?_, fun k a => Nat.succ_ne_zero k⟩
    adv; exact fut_now ⟨_, _, rfl⟩
  induction n with
  | zero =>
    intro w h
    obtain rfl : w = [] := List.length_eq_zero_iff.1 (by omega)
    exact .inr empty
  | succ n ih =>
    intro w h
    match w, h with
    | [], _ => exact .inr empty
    | false :: r, _ => exact .inl ⟨.X, r, rfl, by simp⟩
    | true :: r, h =>
      simp only [List.length_cons] at h
      have s1 : ∀ k a, (true :: r).foldl scan (k + 1, a, []) = r.foldl scan (k + 1 + 1, 2 * a + 1, []) := fun k a => by
        rw [List.foldl_cons, show scan (k + 1, a, []) true = (k + 1 + 1, 2 * a + 1, []) by simp [scan]]
      have h1 : ∀ k G d e, Enum d G → Fut (.mk tE e0, [fixE, k, G, .mk (listTerm (true :: r)) e]) fun B => ∃ G' e' V,
            B = (.mk tE e0, [fixE, .mk tPx V, G', .mk (listTerm r) e']) ∧ Enum (d + 1) G' := by
          intro k G d e hG
          adv until tE
          rw [arg_listTerm]
          exact fut_now ⟨_, _, _, rfl, enum_succ hG _ _ _ _⟩
      rcases ih r (by omega) with ⟨t, r', rfl, hl⟩ | ⟨hr, hs⟩
      · rcases ih r' (by omega) with ⟨u, q, rfl, hl'⟩ | ⟨hr', hs'⟩
        · exact .inl ⟨t ◇ u, q, by simp [text], by simp only [List.length_cons]; omega⟩
        · refine .inr ⟨fun k G d e hG => ?_, fun k a => ?_⟩
          · have h2 : Fut (.mk tE e0, [fixE, k, G, .mk (listTerm (true :: (text t ++ r'))) e]) fun B => ∃ k' G' d' e',
                B = (.mk tE e0, [fixE, k', G', .mk (listTerm r') e']) ∧ Enum d' G' := by
              adv until tE
              rw [arg_listTerm]
              refine (reader t _ _ _ _ _ _ (enum_succ hG _ _ _ _)).andThen ?_
              rintro _ ⟨V, G', e', rfl, hV, hG'⟩
              adv until tE
              exact fut_now ⟨_, _, _, _, rfl, hG'⟩
            obtain ⟨i, k', G', d', e', hi, hG'⟩ := h2
            exact Fut.halts ⟨i, hi⟩ (hr' _ _ _ _ hG')
          · rw [s1, List.foldl_append, scan_text]; exact hs' _ _
      · refine .inr ⟨fun k G d e hG => ?_, fun k a => ?_⟩
        · obtain ⟨i, G', e', V, hi, hG'⟩ := h1 k G d e hG
          exact Fut.halts ⟨i, hi⟩ (hr _ _ _ _ hG')
        · rw [s1]; exact hs _ _
end A4.Term
