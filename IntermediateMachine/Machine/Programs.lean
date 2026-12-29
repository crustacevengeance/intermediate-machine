import Mathlib.Computability.Primrec.List
/-! Register programs: inc, clr, tch (touch without changing), sequence, bounded loop.
Every primitive recursive function is computed by such a program. -/
namespace Mach
open Function
set_option linter.all false

inductive Prog (I : Type) where
  | inc (i : I) | clr (i : I) | tch (i : I)
  | seq (p q : Prog I) | loop (i : I) (p : Prog I)

variable {I : Type} [DecidableEq I]

/-- `v` passes: the counter `i` goes down by 1, then `f` is executed. -/
def loopE (i : I) (f : (I → ℕ) → I → ℕ) : ℕ → (I → ℕ) → I → ℕ
  | 0, r => r
  | v + 1, r => loopE i f v (f (update r i v))

def Prog.eval : Prog I → (I → ℕ) → I → ℕ
  | .inc i, r => update r i (r i + 1)
  | .clr i, r => update r i 0
  | .tch _, r => r
  | .seq p q, r => q.eval (p.eval r)
  | .loop i p, r => loopE i p.eval (r i) r

/-- registers that the program may modify -/
def Prog.W : Prog I → I → Prop
  | .inc i, j => j = i
  | .clr i, j => j = i
  | .tch i, j => j = i
  | .seq p q, j => p.W j ∨ q.W j
  | .loop i p, j => j = i ∨ p.W j

/-- the body of a loop does not touch its counter -/
def Prog.WF : Prog I → Prop
  | .seq p q => p.WF ∧ q.WF
  | .loop i p => ¬ p.W i ∧ p.WF
  | _ => True

theorem Prog.frame (p : Prog I) (j : I) (h : ¬ p.W j) (r : I → ℕ) : p.eval r j = r j := by
  induction p generalizing r with
  | inc i => exact update_of_ne h _ _
  | clr i => exact update_of_ne h _ _
  | tch i => rfl
  | seq p q hp hq =>
    simp only [W, not_or] at h
    simp only [eval]; rw [hq h.2, hp h.1]
  | loop i p hp =>
    simp only [W, not_or] at h
    have : ∀ v r, loopE i p.eval v r j = r j := by
      intro v
      induction v with
      | zero => intro r; rfl
      | succ v ih => intro r; simp only [loopE]; rw [ih, hp h.2, update_of_ne h.1]
    exact this _ _

def copy (a o c : I) : Prog I :=
  .seq (.clr o) (.seq (.clr c) (.seq (.loop a (.seq (.inc o) (.inc c))) (.loop c (.inc a))))

theorem copy_eval {a o c : I} (h1 : o ≠ a) (h2 : c ≠ a) (h3 : c ≠ o) (r : I → ℕ) :
    (copy a o c).eval r = update (update r o (r a)) c 0 := by
  have l1 : ∀ v (r : I → ℕ), loopE a (Prog.eval (.seq (.inc o) (.inc c))) v r =
      if v = 0 then r else update (update (update r a 0) o (r o + v)) c (r c + v) := by
    intro v
    induction v with
    | zero => intro r; rfl
    | succ v ih =>
      intro r
      rw [loopE, ih]
      simp only [Prog.eval]
      funext j
      by_cases e1 : j = c <;> by_cases e2 : j = o <;> by_cases e3 : j = a <;> by_cases e4 : v = 0 <;>
        simp_all [update_apply, Ne.symm] <;> omega
  have l2 : ∀ v (r : I → ℕ), loopE c (Prog.eval (.inc a)) v r =
      if v = 0 then r else update (update r c 0) a (r a + v) := by
    intro v
    induction v with
    | zero => intro r; rfl
    | succ v ih =>
      intro r
      rw [loopE, ih]
      simp only [Prog.eval]
      funext j
      by_cases e1 : j = c <;> by_cases e3 : j = a <;> by_cases e4 : v = 0 <;>
        simp_all [update_apply, Ne.symm] <;> omega
  simp only [copy, Prog.eval] at l1 l2 ⊢
  rw [l1, l2]
  funext j
  by_cases e1 : j = c <;> by_cases e2 : j = o <;> by_cases e3 : j = a <;>
    by_cases e4 : r a = 0 <;> simp_all [update_apply, Ne.symm]

theorem copy_W {a o c j : I} : (copy a o c).W j ↔ j = a ∨ j = o ∨ j = c := by
  simp only [copy, Prog.W]; tauto
theorem copy_WF {a o c : I} (h1 : o ≠ a) (h2 : c ≠ a) (h3 : c ≠ o) : (copy a o c).WF := by
  simp only [copy, Prog.WF, Prog.W]
  refine ⟨trivial, trivial, ⟨?_, trivial, trivial⟩, h2, trivial⟩
  rintro (h | h)
  · exact h1 h.symm
  · exact h2 h.symm

/-- `p` computes `f`: arguments in the registers `a i < b`, result in `o < b`, scratch space from `b` on. -/
structure Comp {n : ℕ} (f : List.Vector ℕ n → ℕ) (a : Fin n → ℕ) (o b : ℕ) (p : Prog ℕ) : Prop where
  wf : p.WF
  w : ∀ j, p.W j → j = o ∨ b ≤ j ∨ ∃ i, j = a i
  out : ∀ r, p.eval r o = f (List.Vector.ofFn fun i => r (a i))
  keep : ∀ r j, j < b → j ≠ o → p.eval r j = r j

theorem compile {n : ℕ} {f : List.Vector ℕ n → ℕ} (hf : Nat.Primrec' f) :
    ∀ (a : Fin n → ℕ) (o b : ℕ), (∀ i, a i < b) → o < b → (∀ i, o ≠ a i) → ∃ p, Comp f a o b p := by
  induction hf with
  | zero =>
    intro a o b _ _ _
    exact ⟨.clr o, trivial, fun j h => .inl h, fun r => by simp [Prog.eval],
      fun r j _ h => by simp [Prog.eval, h]⟩
  | succ =>
    intro a o b ha ho hn
    have h2 : b ≠ a 0 := (ha 0).ne'
    have h3 : b ≠ o := ho.ne'
    refine ⟨.seq (copy (a 0) o b) (.inc o), ⟨copy_WF (hn 0) h2 h3, trivial⟩, ?_, ?_, ?_⟩
    · rintro j (h | h)
      · rcases copy_W.1 h with h | h | h
        · exact .inr (.inr ⟨0, h⟩)
        · exact .inl h
        · exact .inr (.inl h.ge)
      · exact .inl h
    · intro r
      simp [Prog.eval, copy_eval (hn 0) h2 h3, update_apply, h3.symm, List.Vector.ofFn]
    · intro r j hj hjo
      simp [Prog.eval, copy_eval (hn 0) h2 h3, update_apply, hjo, hj.ne]
  | get i =>
    intro a o b ha ho hn
    have h2 : b ≠ a i := (ha i).ne'
    have h3 : b ≠ o := ho.ne'
    refine ⟨copy (a i) o b, copy_WF (hn i) h2 h3, ?_, ?_, ?_⟩
    · intro j h
      rcases copy_W.1 h with h | h | h
      · exact .inr (.inr ⟨i, h⟩)
      · exact .inl h
      · exact .inr (.inl h.ge)
    · intro r
      simp [copy_eval (hn i) h2 h3, update_apply, h3.symm]
    · intro r j hj hjo
      simp [copy_eval (hn i) h2 h3, update_apply, hjo, hj.ne]
  | @comp m n f g _ _ ihf ihg =>
    intro a o b ha ho hn
    -- the intermediate results go to b, b+1, ..., b+n-1
    have key : ∀ l, l ≤ n → ∃ p : Prog ℕ, p.WF ∧ (∀ j, p.W j → b ≤ j ∨ ∃ i, j = a i) ∧
        (∀ r (i : Fin n), i.1 < l → p.eval r (b + i) = g i (List.Vector.ofFn fun i => r (a i))) ∧
        (∀ r j, j < b → p.eval r j = r j) := by
      intro l
      induction l with
      | zero => exact fun _ => ⟨.clr b, trivial, fun j h => .inl (Eq.ge h), fun _ _ h => absurd h (by omega),
          fun r j h => by simp [Prog.eval, h.ne]⟩
      | succ l ih =>
        intro hl
        obtain ⟨p, p1, p2, p3, p4⟩ := ih (by omega)
        obtain ⟨q, hq⟩ := ihg ⟨l, by omega⟩ a (b + l) (b + n) (fun i => by have := ha i; omega) (by omega)
          (fun i => by have := ha i; omega)
        refine ⟨.seq p q, ⟨p1, hq.wf⟩, ?_, ?_, ?_⟩
        · rintro j (h | h)
          · exact p2 j h
          · rcases hq.w j h with h | h | h
            · exact .inl (by omega)
            · exact .inl (by omega)
            · exact .inr h
        · intro r i hi
          simp only [Prog.eval]
          by_cases e : i.1 = l
          · obtain rfl : l = i.1 := e.symm
            refine (hq.out _).trans ?_
            show g i _ = _
            congr 2
            funext i; exact p4 r _ (ha i)
          · rw [hq.keep _ _ (by omega) (by omega)]
            exact p3 r i (by omega)
        · intro r j hj
          simp only [Prog.eval]
          rw [hq.keep _ _ (by omega) (by omega), p4 r j hj]
    obtain ⟨p, p1, p2, p3, p4⟩ := key n le_rfl
    obtain ⟨q, hq⟩ := ihf (fun i => b + i) o (b + n) (fun i => by omega) (by omega) (fun i => by omega)
    refine ⟨.seq p q, ⟨p1, hq.wf⟩, ?_, ?_, ?_⟩
    · rintro j (h | h)
      · exact .inr (p2 j h)
      · rcases hq.w j h with h | h | ⟨i, h⟩
        · exact .inl h
        · exact .inr (.inl (by omega))
        · exact .inr (.inl (by omega))
    · intro r
      simp only [Prog.eval]
      rw [hq.out]
      congr 2
      funext i; exact p3 r i i.2
    · intro r j hj hjo
      simp only [Prog.eval]
      rw [hq.keep _ _ (by omega) hjo, p4 r j hj]
  | @prec n f g _ _ ihf ihg =>
    intro a o b ha ho hn
    -- b: counter, b+1: y, b+2: value, b+3: new value
    let at' : Fin n → ℕ := fun i => a i.succ
    let ag : Fin (n + 2) → ℕ := Fin.cons (b + 1) (Fin.cons (b + 2) at')
    have hat : ∀ i, at' i < b := fun i => ha _
    have hag : ∀ i, ag i = b + 1 ∨ ag i = b + 2 ∨ ∃ i', ag i = at' i' := by
      intro i
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr ⟨i, rfl⟩)
    obtain ⟨pf, hpf⟩ := ihf at' (b + 2) (b + 4) (fun i => by have := hat i; omega) (by omega)
      (fun i => by have := hat i; omega)
    obtain ⟨pg, hpg⟩ := ihg ag (b + 3) (b + 4)
      (fun i => by rcases hag i with h | h | ⟨i', h⟩ <;> [omega; omega; (have := hat i'; omega)]) (by omega)
      (fun i => by rcases hag i with h | h | ⟨i', h⟩ <;> [omega; omega; (have := hat i'; omega)])
    let body : Prog ℕ := .seq pg (.seq (copy (b + 3) (b + 2) (b + 4)) (.inc (b + 1)))
    have ha0 := ha 0
    have ho0 := hn 0
    have hbody : ∀ r : ℕ → ℕ, body.eval r (b + 2) = g (r (b + 1) ::ᵥ r (b + 2) ::ᵥ List.Vector.ofFn fun i => r (at' i)) ∧
        body.eval r (b + 1) = r (b + 1) + 1 ∧ ∀ j, j ≤ b → body.eval r j = r j := by
      intro r
      have e : body.eval r = update (update (update (pg.eval r) (b + 2) (pg.eval r (b + 3))) (b + 4) 0) (b + 1)
          (pg.eval r (b + 1) + 1) := by
        simp only [body, Prog.eval]
        rw [copy_eval (by omega) (by omega) (by omega)]
        simp [update_apply]
      refine ⟨?_, ?_, ?_⟩
      · rw [e]
        rw [update_of_ne (by omega), update_of_ne (by omega), update_self, hpg.out]
        congr 1
      · rw [e, update_self, hpg.keep _ _ (by omega) (by omega)]
      · intro j hj
        rw [e]; simp only [update_apply]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hpg.keep _ _ (by omega) (by omega)]
    let F : List.Vector ℕ n → ℕ → ℕ := fun v y => y.rec (f v) fun y IH => g (y ::ᵥ IH ::ᵥ v)
    have hloop : ∀ v (r : ℕ → ℕ), r (b + 2) = F (List.Vector.ofFn fun i => r (at' i)) (r (b + 1)) →
        loopE b body.eval v r (b + 2) = F (List.Vector.ofFn fun i => r (at' i)) (r (b + 1) + v) ∧
        ∀ j, j < b → loopE b body.eval v r j = r j := by
      intro v
      induction v with
      | zero => intro r h; exact ⟨h, fun _ _ => rfl⟩
      | succ v ih =>
        intro r h
        obtain ⟨h1, h2, h3⟩ := hbody (update r b v)
        have hv : (fun i => body.eval (update r b v) (at' i)) = fun i => r (at' i) := by
          funext i; have := hat i
          rw [h3 _ (by omega), update_of_ne (by omega)]
        have hv' : (fun i => update r b v (at' i)) = fun i => r (at' i) := by
          funext i; have := hat i
          rw [update_of_ne (by omega)]
        rw [hv', update_of_ne (by omega), update_of_ne (by omega)] at h1
        rw [update_of_ne (by omega)] at h2
        obtain ⟨k1, k2⟩ := ih (body.eval (update r b v)) (by rw [hv, h1, h2, h])
        simp only [loopE]
        refine ⟨?_, fun j hj => ?_⟩
        · rw [k1, hv, h2, show r (b + 1) + 1 + v = r (b + 1) + (v + 1) by omega]
        · rw [k2 j hj, h3 _ hj.le, update_of_ne (by omega)]
    have hbW : ¬ body.W b := by
      rintro (h | h | h)
      · rcases hpg.w _ h with h | h | ⟨i, h⟩
        · omega
        · omega
        · rcases hag i with h' | h' | ⟨i', h'⟩ <;> [omega; omega; (have := hat i'; omega)]
      · rcases copy_W.1 h with h | h | h <;> omega
      · have : b = b + 1 := h
        omega
    have hbF : body.WF := ⟨hpg.wf, copy_WF (by omega) (by omega) (by omega), trivial⟩
    refine ⟨.seq (copy (a 0) b (b + 4)) (.seq (.clr (b + 1)) (.seq pf (.seq (.loop b body) (copy (b + 2) o (b + 4))))),
      ⟨copy_WF (by omega) (by omega) (by omega), trivial, hpf.wf, ⟨hbW, hbF⟩, copy_WF (by omega) (by omega) (by omega)⟩,
      ?_, ?_, ?_⟩
    · rintro j (h | h | h | (h | h | h | h) | h)
      · rcases copy_W.1 h with h | h | h
        · exact .inr (.inr ⟨0, h⟩)
        · exact .inr (.inl (by omega))
        · exact .inr (.inl (by omega))
      · have : j = b + 1 := h
        exact .inr (.inl (by omega))
      · rcases hpf.w j h with h | h | ⟨i, h⟩
        · exact .inr (.inl (by omega))
        · exact .inr (.inl (by omega))
        · exact .inr (.inr ⟨_, h⟩)
      · exact .inr (.inl (by omega))
      · rcases hpg.w _ h with h | h | ⟨i, h⟩
        · exact .inr (.inl (by omega))
        · exact .inr (.inl (by omega))
        · rcases hag i with h' | h' | ⟨i', h'⟩
          · exact .inr (.inl (by omega))
          · exact .inr (.inl (by omega))
          · exact .inr (.inr ⟨i'.succ, h.trans h'⟩)
      · rcases copy_W.1 h with h | h | h <;> exact .inr (.inl (by omega))
      · have : j = b + 1 := h
        exact .inr (.inl (by omega))
      · rcases copy_W.1 h with h | h | h
        · exact .inr (.inl (by omega))
        · exact .inl h
        · exact .inr (.inl (by omega))
    all_goals
      intro r
      have e1 : ∀ j, (Prog.clr (b + 1)).eval ((copy (a 0) b (b + 4)).eval r) j =
          if j = b + 1 then 0 else if j = b + 4 then 0 else if j = b then r (a 0) else r j := by
        intro j
        rw [copy_eval (by omega) (by omega) (by omega)]
        simp only [Prog.eval, update_apply]
      have e2 : ∀ j, j < b → pf.eval ((Prog.clr (b + 1)).eval ((copy (a 0) b (b + 4)).eval r)) j = r j := by
        intro j hj
        rw [hpf.keep _ _ (by omega) (by omega), e1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have e3 : (fun i => pf.eval ((Prog.clr (b + 1)).eval ((copy (a 0) b (b + 4)).eval r)) (at' i)) =
          fun i => r (at' i) := funext fun i => e2 _ (hat i)
      have e4 : pf.eval ((Prog.clr (b + 1)).eval ((copy (a 0) b (b + 4)).eval r)) (b + 1) = 0 := by
        rw [hpf.keep _ _ (by omega) (by omega), e1, ite_eq_left rfl]
      have e5 : pf.eval ((Prog.clr (b + 1)).eval ((copy (a 0) b (b + 4)).eval r)) b = r (a 0) := by
        rw [hpf.keep _ _ (by omega) (by omega), e1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
      have e6 : pf.eval ((Prog.clr (b + 1)).eval ((copy (a 0) b (b + 4)).eval r)) (b + 2) =
          f (List.Vector.ofFn fun i => r (at' i)) := by
        rw [hpf.out]
        congr 2
        funext i; have := hat i
        rw [e1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      simp only [Prog.eval] at e2 e3 e4 e5 e6 ⊢
      generalize pf.eval (update ((copy (a 0) b (b + 4)).eval r) (b + 1) 0) = r2 at e2 e3 e4 e5 e6 ⊢
      obtain ⟨k1, k2⟩ := hloop (r2 b) r2 (by rw [e6, e3, e4]; rfl)
      rw [copy_eval (by omega) (by omega) (by omega)]
    · rw [update_of_ne (by omega), update_self, k1, e3, e4, e5, Nat.zero_add]
      rfl
    · intro j hj hjo
      rw [update_of_ne (by omega), update_of_ne hjo, k2 j hj, e2 j hj]
end Mach
