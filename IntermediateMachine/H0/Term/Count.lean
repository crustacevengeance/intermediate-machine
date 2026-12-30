import IntermediateMachine.H0.Term.Reader
import IntermediateMachine.A3.Term.RowLoop
/-! The counting stack of the term, and the test "`p` chooses `m` at stage `t`". -/
namespace H0.Term
open A3.Term
open scoped Classical

/-! ### Stacks of tokens -/
def StackR : ℕ → Cl → Prop
  | 0, X => ∀ a b s, Fut (X, a :: b :: s) (· = (a, s))
  | k + 1, X => ∀ a b s, Fut (X, a :: b :: s) fun B => ∃ S, StackR k S ∧ B = (b, S :: s)
theorem StackR.red {k X Y} (h : StackR k Y) (r : ∀ a b s, Fut (X, a :: b :: s) (· = (Y, a :: b :: s))) : StackR k X := by
  cases k with
  | zero => exact fun a b s => use_eq (r a b s) (h a b s)
  | succ k => exact fun a b s => use_eq (r a b s) (h a b s)
/-- `f` changes the number of tokens by `φ`. -/
def Acts (φ : ℕ → ℕ) (f : Cl) : Prop := ∀ Z x j, StackR j x → (∀ s, Fut (Z, s) (· = (f, x :: s))) → StackR (φ j) Z
theorem Acts.red {φ X Y} (h : Acts φ Y) (r : ∀ s, Fut (X, s) (· = (Y, s))) : Acts φ X :=
  fun Z x j hx hZ => h Z x j hx fun s => use_eq (hZ s) (r _)
theorem acts_push (e) : Acts (· + 1) (.mk cPush e) := by
  intro Z x j hx hZ a b s
  refine use_eq (hZ _) ?_
  adv; exact fut_now ⟨x, hx, rfl⟩
theorem acts_pop1 (e) : Acts (· - 1) (.mk cPop1 e) := by
  intro Z x j hx hZ
  cases j with
  | zero =>
    intro a b s
    refine use_eq (hZ _) ?_
    adv; refine use_eq (hx _ _ _) ?_
    adv; exact fut_now rfl
  | succ j =>
    cases j with
    | zero =>
      intro a b s
      refine use_eq (hZ _) ?_
      adv; refine (hx _ _ _).andThen ?_
      rintro _ ⟨S, h, rfl⟩
      adv; exact h _ _ _
    | succ j =>
      intro a b s
      refine use_eq (hZ _) ?_
      adv; refine (hx _ _ _).andThen ?_
      rintro _ ⟨S, h, rfl⟩
      adv; exact h _ _ _

/-! ### Church numerals and the row -/
def ChR : ℕ → Cl → Prop
  | 0, N => ∀ f x s, Fut (N, f :: x :: s) (· = (x, s))
  | k + 1, N => ∀ f x, ∃ N' Z, ChR k N' ∧ (∀ s, Fut (Z, s) (· = (N', f :: x :: s))) ∧ ∀ s, Fut (N, f :: x :: s) (· = (f, Z :: s))
theorem ch_zero (e) : ChR 0 (.mk p0 e) := fun f x s => by adv; exact fut_now rfl
theorem ChR.iter {Q : ℕ → Cl → Prop} {f : Cl} (red : ∀ i X Y, (∀ s, Fut (X, s) (· = (Y, s))) → Q i Y → Q i X)
    (step : ∀ i Z x, Q i x → (∀ s, Fut (Z, s) (· = (f, x :: s))) → Q (i + 1) Z) :
    ∀ k N x Z, ChR k N → Q 0 x → (∀ s, Fut (Z, s) (· = (N, f :: x :: s))) → Q k Z := by
  intro k
  induction k with
  | zero => intro N x Z hN hx hZ; exact red _ _ _ (fun s => use_eq (hZ s) (hN _ _ _)) hx
  | succ k ih =>
    intro N x Z hN hx hZ
    obtain ⟨N', Z', h1, h2, h3⟩ := hN f x
    exact step k Z Z' (ih N' x Z' h1 hx h2) fun s => use_eq (hZ s) (h3 s)
/-- the row `p` as a fold -/
def PR : List Bool → Cl → Prop
  | [], P => ∀ c z s, Fut (P, c :: z :: s) (· = (z, s))
  | b :: l, P => ∀ c z, ∃ B P' Z, BitIs b B ∧ PR l P' ∧ (∀ s, Fut (Z, s) (· = (P', c :: z :: s))) ∧
      ∀ s, Fut (P, c :: z :: s) (· = (c, B :: Z :: s))

theorem WRep.red {l X Y} (h : WRep l Y) (r : ∀ s, Fut (X, s) (· = (Y, s))) : WRep l X := by
  cases l with
  | nil => exact fun k a b s => use_eq (r _) (h _ _ _ _)
  | cons b l => exact fun k s => use_eq (r _) (h _ _)
theorem wrep_cons {b l c T Z ec} (hc : BitIs b c) (hT : WRep l T) (hZ : ∀ s, Fut (Z, s) (· = (consC ec, c :: T :: s))) :
    WRep (b :: l) Z := by
  intro k s
  refine use_eq (hZ _) ?_
  adv; exact fut_now ⟨c, T, hc, hT, rfl⟩
theorem fold_word {ec u z} (hz : WRep u z) : ∀ l P Z, PR l P → (∀ s, Fut (Z, s) (· = (P, consC ec :: z :: s))) → WRep (l ++ u) Z := by
  intro l
  induction l with
  | nil => intro P Z hP hZ; exact hz.red fun s => use_eq (hZ s) (hP _ _ _)
  | cons b l ih =>
    intro P Z hP hZ
    obtain ⟨B, P', Z', h1, h2, h3, h4⟩ := hP (consC ec) z
    exact wrep_cons h1 (ih P' Z' h2 h3) fun s => use_eq (hZ s) (h4 s)
theorem acts_pops (e e') : ∀ l P Z, PR l P → (∀ s, Fut (Z, s) (· = (P, .mk cFour e :: .mk cPop1 e' :: s))) → Acts (· - 4 ^ l.length) Z := by
  intro l
  induction l with
  | nil => intro P Z hP hZ; exact (acts_pop1 e').red fun s => use_eq (hZ s) (hP _ _ _)
  | cons b l ih =>
    intro P Z hP hZ
    obtain ⟨B, P', Z', h1, h2, h3, h4⟩ := hP (.mk cFour e) (.mk cPop1 e')
    have h5 := ih P' Z' h2 h3
    intro Y x j hx hY
    have a1 := h5 (.mk p10 (x :: Z' :: B :: e)) x j hx fun s => by adv; exact fut_now rfl
    have a2 := h5 (.mk p11 (x :: Z' :: B :: e)) _ _ a1 fun s => by adv; exact fut_now rfl
    have a3 := h5 (.mk p12 (x :: Z' :: B :: e)) _ _ a2 fun s => by adv; exact fut_now rfl
    have a4 := h5 Y _ _ a3 fun s => use_eq (hY s) (use_eq (hZ _) (use_eq (h4 _) (by adv; exact fut_now rfl)))
    have : j - 4 ^ (b :: l).length = j - 4 ^ l.length - 4 ^ l.length - 4 ^ l.length - 4 ^ l.length := by
      rw [List.length_cons, pow_succ]; omega
    show StackR (j - 4 ^ (b :: l).length) Y
    rw [this]; exact a4

/-! ### The number of words that satisfy a condition -/
/-- `G q x` removes `F A` tokens from the stack `x`, when `q` decides `A`. -/
def GenR (F : (List Bool → Prop) → ℕ) (G : Cl) : Prop :=
  ∀ A q k x Z, Dec A q → StackR k x → (∀ s, Fut (Z, s) (· = (G, q :: x :: s))) → StackR (k - F A) Z
def tree (F : (List Bool → Prop) → ℕ) : ℕ → (List Bool → Prop) → ℕ
  | 0, A => F A
  | i + 1, A => tree F i (fun v => A (false :: v)) + tree F i (fun v => A (true :: v))
theorem GenR.red {F X Y} (h : GenR F Y) (r : ∀ s, Fut (X, s) (· = (Y, s))) : GenR F X :=
  fun A q k x Z hq hx hZ => h A q k x Z hq hx fun s => use_eq (hZ s) (r _)
theorem bitIs_false (e) : BitIs false (.mk p3 e) := fun x y s => by adv; exact fut_now rfl
theorem bitIs_true (e) : BitIs true (.mk p0 e) := fun x y s => by adv; exact fut_now rfl
theorem gen_lv {F G ec e} (h : GenR F G) {Z} (hZ : ∀ s, Fut (Z, s) (· = (.mk cLv (consC ec :: e), G :: s))) :
    GenR (fun A => F (fun v => A (false :: v)) + F (fun v => A (true :: v))) Z := by
  intro A q k x Z' hq hx hZ'
  have h1 := h (fun v => A (true :: v)) (.mk p41 (x :: q :: G :: consC ec :: e)) k x (.mk p42 (x :: q :: G :: consC ec :: e))
    (fun l W hW y n s => by
      adv
      exact hq (true :: l) _ (wrep_cons (ec := ec) (bitIs_true _) hW fun s => by adv until cCons; exact fut_now rfl) y n s) hx
    (fun s => by adv; exact fut_now rfl)
  have h2 := h (fun v => A (false :: v)) (.mk p39 (x :: q :: G :: consC ec :: e)) _ _ Z'
    (fun l W hW y n s => by
      adv
      exact hq (false :: l) _ (wrep_cons (ec := ec) (bitIs_false _) hW fun s => by adv until cCons; exact fut_now rfl) y n s) h1
    (fun s => use_eq (hZ' s) (use_eq (hZ _) (by adv; exact fut_now rfl)))
  rw [Nat.sub_sub, Nat.add_comm] at h2; exact h2
theorem gen_tree {F G ec e k N Z} (hN : ChR k N) (hG : GenR F G)
    (hZ : ∀ s, Fut (Z, s) (· = (N, .mk cLv (consC ec :: e) :: G :: s))) : GenR (tree F k) Z :=
  ChR.iter (Q := fun i X => GenR (tree F i) X) (fun _ _ _ r h => h.red r) (fun _ _ _ h r => gen_lv h r) k N G Z hN hG hZ

theorem tree_leaf (c : ℕ) : ∀ s A, tree (fun A => if A [] then c else 0) s A = c * H0.cnt s A := by
  intro s
  induction s with
  | zero => intro A; simp only [tree, H0.cnt]; split <;> simp
  | succ s ih => intro A; rw [tree, ih, ih, H0.cnt, mul_add]
theorem tree_late (c s : ℕ) : ∀ m A, tree (fun A => if A [] then 0 else c * H0.cnt s A) m A =
    c * H0.cnt (m + s) (fun v => A v ∧ ¬ A (v.take m)) := by
  intro m
  induction m with
  | zero =>
    intro A
    simp only [tree, Nat.zero_add, List.take_zero]
    split
    · rename_i h; rw [H0.cnt_false (by simp [h])]; simp
    · rename_i h; simp [h]
  | succ m ih =>
    intro A
    rw [tree, ih, ih, show m + 1 + s = m + s + 1 by omega, H0.cnt, mul_add]
    simp only [List.take_succ_cons]

/-! ### The environment of the loop -/
/-- environment of the item: `cons`, then rest of the input, marker, whole input, row, self -/
abbrev envG (r0 mk0 w0 P self : Cl) : List Cl := consC [r0, mk0, w0, P, self] :: [r0, mk0, w0, P, self]
abbrev envL (g : List Cl) : List Cl := .mk cLen g :: .mk cE g :: .mk cLv g :: g
abbrev envM (M V : Cl) (g : List Cl) : List Cl := M :: V :: envL g
abbrev envS (S M V : Cl) (g : List Cl) : List Cl := S :: .mk cTry (envM M V g) :: envM M V g

variable {r0 mk0 w0 P self V M S : Cl} {p : List Bool} {m j : ℕ}

theorem wrep_tape (hP : PR p P) (hM : ChR m M) (hS : ChR j S) :
    WRep (H0.tape p m j) (.mk cTape (envS S M V (envG r0 mk0 w0 P self))) := by
  have q : ∀ (b : Bool) (l : List Bool) (f : Cl) (B : Cl), BitIs b B →
      (∀ x s, Fut (f, x :: s) (· = (consC [r0, mk0, w0, P, self], B :: x :: s))) →
      ∀ k N x Z, ChR k N → WRep l x → (∀ s, Fut (Z, s) (· = (N, f :: x :: s))) → WRep (List.replicate k b ++ l) Z := by
    intro b l f B hB hf k N x Z hN hx hZ
    exact ChR.iter (Q := fun i X => WRep (List.replicate i b ++ l) X) (fun _ _ _ r h => h.red r)
      (fun i Z x hx hZ => by
        rw [List.replicate_succ, List.cons_append]
        exact wrep_cons hB hx fun s => use_eq (hZ s) (hf _ _)) k N x Z hN hx hZ
  have h1 := q true [] (.mk p5 (envS S M V (envG r0 mk0 w0 P self))) (.mk p0 (envS S M V (envG r0 mk0 w0 P self))) (bitIs_true _)
    (fun x s => by adv until cCons; exact fut_now rfl) j S (.mk p6 (envS S M V (envG r0 mk0 w0 P self)))
    (.mk p7 (envS S M V (envG r0 mk0 w0 P self))) hS (fun k a b s => by adv; exact fut_now rfl) (fun s => by adv; exact fut_now rfl)
  have h2 := q false _ (.mk p4 (envS S M V (envG r0 mk0 w0 P self))) (.mk p3 (envS S M V (envG r0 mk0 w0 P self))) (bitIs_false _)
    (fun x s => by adv until cCons; exact fut_now rfl) m M _
    (.mk p8 (envS S M V (envG r0 mk0 w0 P self))) hM h1 (fun s => by adv; exact fut_now rfl)
  rw [List.append_nil] at h2
  exact fold_word (ec := [r0, mk0, w0, P, self]) h2 p P _ hP fun s => by adv; exact fut_now rfl

theorem gen_G1 (hP : PR p P) (x q : Cl) : GenR (fun A => if A [] then 4 ^ p.length else 0)
    (.mk cG1 (x :: q :: envS S M V (envG r0 mk0 w0 P self))) := by
  intro A q' k x' Z hq hx hZ
  have h1 := acts_pops (x' :: q' :: x :: q :: envS S M V (envG r0 mk0 w0 P self)) (x' :: q' :: x :: q :: envS S M V (envG r0 mk0 w0 P self))
    p P (.mk (.app (.app (.var 15) cFour) cPop1) (x' :: q' :: x :: q :: envS S M V (envG r0 mk0 w0 P self))) hP
    (fun s => by adv; exact fut_now rfl)
  have h2 := h1 (.mk cPop (x' :: q' :: x :: q :: envS S M V (envG r0 mk0 w0 P self))) x' k hx (fun s => ⟨1, rfl⟩)
  have h3 : ∀ s, Fut (Z, s) (· = (if A [] then .mk cPop (x' :: q' :: x :: q :: envS S M V (envG r0 mk0 w0 P self)) else x', s)) := by
    intro s
    refine use_eq (hZ s) ?_
    adv; exact hq [] _ (fun k a b s => by adv; exact fut_now rfl) _ _ _
  dsimp only
  by_cases h : A []
  · rw [ite_eq_left h] at h3 ⊢; exact h2.red fun _ _ _ => h3 _
  · rw [ite_eq_right h] at h3 ⊢; exact hx.red fun _ _ _ => h3 _

theorem gen_G0 (hP : PR p P) (hS : ChR j S) : GenR (fun A => if A [] then 0 else 4 ^ p.length * H0.cnt j A)
    (.mk cG0 (envS S M V (envG r0 mk0 w0 P self))) := by
  intro A q k x Z hq hx hZ
  have h1 := gen_tree (Z := .mk (.app (.app (.var 2) (.var 8)) cG1) (x :: q :: envS S M V (envG r0 mk0 w0 P self))) hS
    (gen_G1 (S := S) (M := M) (V := V) (r0 := r0) (mk0 := mk0) (w0 := w0) (self := self) hP x q)
    (ec := [r0, mk0, w0, P, self]) (e := [r0, mk0, w0, P, self]) (fun s => ⟨3, rfl⟩)
  have h2 := h1 A q k x (.mk p18 (x :: q :: envS S M V (envG r0 mk0 w0 P self))) hq hx (fun s => ⟨2, rfl⟩)
  rw [tree_leaf] at h2
  have h3 : ∀ s, Fut (Z, s) (· = (if A [] then x else .mk p18 (x :: q :: envS S M V (envG r0 mk0 w0 P self)), s)) := by
    intro s
    refine use_eq (hZ s) ?_
    adv; exact hq [] _ (fun k a b s => by adv; exact fut_now rfl) _ _ _
  dsimp only
  by_cases h : A []
  · rw [ite_eq_left h] at h3 ⊢; exact hx.red fun _ _ _ => h3 _
  · rw [ite_eq_right h] at h3 ⊢; exact h2.red fun _ _ _ => h3 _

theorem acts_pow {e} (c : ℕ) {k N f Z} (hN : ChR k N) (hf : Acts (· + c) f)
    (hZ : ∀ s, Fut (Z, s) (· = (N, .mk cTwo e :: f :: s))) : Acts (· + c * 2 ^ k) Z := by
  refine ChR.iter (Q := fun i X => Acts (· + c * 2 ^ i) X) (fun _ _ _ r h => h.red r) (fun i Z x hx hZ => ?_) k N f Z hN
    (by simpa using hf) hZ
  intro Y y j hy hY
  have h1 := hx (.mk p10 (y :: x :: e)) y j hy fun s => by adv; exact fut_now rfl
  have h2 := hx Y _ _ h1 fun s => use_eq (hY s) (use_eq (hZ _) (by adv; exact fut_now rfl))
  have : j + c * 2 ^ (i + 1) = j + c * 2 ^ i + c * 2 ^ i := by rw [pow_succ]; ring
  show StackR (j + c * 2 ^ (i + 1)) Y
  rw [this]; exact h2
theorem stack_start (hM : ChR m M) (hS : ChR j S) (g : List Cl) : StackR (2 ^ (m + j)) (.mk cStack (envS S M V g)) := by
  have h1 := acts_pow (e := envS S M V g) (Z := .mk p21 (.mk cTwo (envS S M V g) :: envS S M V g)) 1 hS (acts_push _)
    (fun s => by adv; exact fut_now rfl)
  have h2 := acts_pow (e := envS S M V g) (Z := .mk (.app (.app (.var 3) (.var 0)) p21) (.mk cTwo (envS S M V g) :: envS S M V g))
    _ hM h1 (fun s => ⟨3, rfl⟩)
  have h3 := h2 (.mk cStack (envS S M V g)) (.mk p3 (.mk cTwo (envS S M V g) :: envS S M V g)) 0
    (fun a b s => by adv; exact fut_now rfl) (fun s => ⟨3, rfl⟩)
  have : 2 ^ (m + j) = 0 + 1 * 2 ^ j * 2 ^ m := by rw [pow_add]; ring
  rw [this]; exact h3

/-- The test: with the two exits `a` (not cheap) and `b` (cheap). -/
theorem stack_test (hP : PR p P) (hM : ChR m M) (hS : ChR j S) :
    StackR (2 ^ (m + j) - 4 ^ p.length * H0.late m (m + j))
      (.mk (.app (.app (.app (.app (.var 2) (.var 6)) cG0) (.var 5)) cStack) (envS S M V (envG r0 mk0 w0 P self))) := by
  have h1 := gen_tree (Z := .mk (.app (.app (.var 2) (.var 6)) cG0) (envS S M V (envG r0 mk0 w0 P self))) hM
    (gen_G0 (S := S) (M := M) (V := V) (r0 := r0) (mk0 := mk0) (w0 := w0) (self := self) hP hS)
    (ec := [r0, mk0, w0, P, self]) (e := [r0, mk0, w0, P, self]) (fun s => ⟨3, rfl⟩)
  have h2 := h1 H0.E _ _ _ (.mk (.app (.app (.app (.app (.var 2) (.var 6)) cG0) (.var 5)) cStack) (envS S M V (envG r0 mk0 w0 P self)))
    (dec_E [r0, mk0, w0, P, self] [r0, mk0, w0, P, self]) (stack_start hM hS _) (fun s => ⟨2, rfl⟩)
  rw [tree_late] at h2
  unfold H0.late; exact h2
end H0.Term
