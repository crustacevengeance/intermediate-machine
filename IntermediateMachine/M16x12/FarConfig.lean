import IntermediateMachine.M16x12.Descent
import IntermediateMachine.M16x12.RightConfig
/-! In a bad run with a clean left at every overflow, the head goes arbitrarily far right. -/

namespace M16x12.F
open IntermediateMachine Mach

section
variable {q : ℕ → Fin 16} {h : ℕ → ℤ} {t : ℕ → ℤ → Fin 12} {p : ℤ}

theorem far_pos (g : Bd q h t p) (h0 : Ov q h t 0) (hl : ∀ n, Ov q h t n → ∀ x, x < p → clp (t n x)) (hC : ∀ n, Ov q h t n → Ctg (t n) p) (b : ℤ) : ∃ m, b < h m := by
  apply Classical.byContradiction
  intro hno
  have hb : ∀ m, h m ≤ b := fun m => by
    by_cases k : h m ≤ b
    · exact k
    · exact absurd ⟨m, by omega⟩ hno
  have hp0 := g.ov 0 h0
  have h1 : h 1 = p + 1 := by
    obtain ⟨y, mv, e, _, hh⟩ := g.p_ 0
    rw [h0.1, h0.2] at e
    have : true = mv := by have := Option.some.inj e; simp only [Prod.mk.injEq] at this; exact this.2.1
    rw [← this, ite_eq_left rfl, hp0] at hh; exact hh

  obtain ⟨d, _, d1, d2⟩ := least (P := fun d => ∀ m, h m ≤ p + d) 0 ⟨(b - p).toNat, Nat.zero_le _, fun m => by have := hb m; have := hb 0; omega⟩
  have dpos : 0 < d := by have := d1 1; omega
  obtain ⟨m1, hm1⟩ : ∃ m1, h m1 = p + d := by
    apply Classical.byContradiction
    intro hn
    refine d2 (d - 1) (Nat.zero_le _) (by omega) (fun m => ?_)
    have a1 := d1 m
    have a2 : h m ≠ p + d := fun e => hn ⟨m, e⟩
    omega
  generalize hM : p + (d : ℤ) = M at *
  let t' : ℕ → ℤ → Fin 12 := fun n x => if M < x then 0 else t n x
  have ts : ∀ n x, x ≤ M → t' n x = t n x := fun n x hx => ite_eq_right (by omega)
  have tb : ∀ n x, M < x → t' n x = 0 := fun n x hx => ite_eq_left hx
  have ovi : ∀ n, Ov q h t' n ↔ Ov q h t n := fun n => by unfold Ov; rw [ts n _ (d1 n)]
  have g' : Bd q h t' p := by
    refine ⟨fun n => ?_, fun n => by rw [ts n p (by omega)]; exact g.k n, g.o, g.a, fun n hn => g.ov n ((ovi n).1 hn), fun n => ?_, fun n => ?_⟩
    · obtain ⟨y, mv, e, ht, hh⟩ := g.p_ n
      refine ⟨y, mv, by rw [ts n _ (d1 n)]; exact e, fun x => ?_, hh⟩
      by_cases k : M < x
      · rw [tb _ x k, ite_eq_right (by have := d1 n; omega), tb _ x k]
      · rw [ts _ x (by omega), ts _ x (by omega)]; exact ht x
    · obtain ⟨m, a1, a2⟩ := g.i n; exact ⟨m, a1, (ovi m).2 a2⟩
    · obtain ⟨a, c, a1, a2, a3, a4⟩ := g.f n
      refine ⟨a, c, a1, a2, fun x hx => by rw [ts n x (by have := d1 n; omega)]; exact a3 x hx, fun x hx => ?_⟩
      by_cases k : M < x
      · exact tb n x k
      · rw [ts n x (by omega)]; exact a4 x hx
  obtain ⟨n1, a1, a2⟩ := g.next m1
  have G : Glob q h t' p n1 M := by
    refine ⟨g', by omega, fun j _ => d1 j, fun n _ o x hx => by rw [ts n x (by omega)]; exact hl n ((ovi n).1 o) x hx, fun n hn o x hx => ?_, fun n _ _ x hx => tb n x hx⟩
    by_cases k : M < x
    · exact .inl (tb n x k)
    · rw [ts n x (by omega)]
      obtain ⟨j, j1, j2, j3⟩ := passes g.p_ (n := 0) (x := x) (by omega) m1 (by rw [Nat.zero_add]; omega)
      exact (visited g h0 (hl 0 h0) n (Nat.zero_le _) ((ovi n).1 o)).2 x hx ⟨j, j1, by omega, j3⟩
  obtain ⟨a, _, b1, _, b3, _⟩ := g'.f n1
  have o1 := (ovi n1).2 a2
  refine bounded_contra G _ n1 (min a p) (Nat.le_refl _) o1 (fun u v uv up u0 => ?_) (by omega) (fun x hx => b3 x (by omega)) rfl
  rw [ts _ _ (by omega)] at u0 ⊢
  exact hC n1 a2 u v uv up u0
end

theorem ma_ctg {c : Cfg 16 11} (h : M16x12Over.ma c = 0) : ∀ k k' : ℕ, k < k' → c.2.1.getD k 0 = 0 → c.2.1.getD k' 0 = 0 := by
  have h0 := strip_nil _ (List.length_eq_zero_iff.1 h)
  have tab : ∀ s : Fin 12, M16x12Over.estR s = true → s ≠ 0 := by decide
  have gen : ∀ L : List (Fin 12), (∀ s ∈ L.dropWhile M16x12Over.estR, s = 0) → ∀ k k' : ℕ, k < k' → L.getD k 0 = 0 → L.getD k' 0 = 0 := by
    have zer : ∀ L : List (Fin 12), (∀ s ∈ L, s = 0) → ∀ k, L.getD k 0 = 0 := fun L hL k => by
      by_cases hk : k < L.length
      · rw [List.getD_eq_getElem _ _ hk]; exact hL _ (List.getElem_mem hk)
      · rw [List.getD_eq_default _ _ (by omega)]
    intro L
    induction L with
    | nil => intro _ k k' _ _; rfl
    | cons s L ih =>
      intro hL k k' hk hz
      by_cases e : M16x12Over.estR s = true
      · rw [List.dropWhile_cons_of_pos e] at hL
        cases k with
        | zero => exact absurd hz (tab s e)
        | succ k =>
          obtain ⟨k', rfl⟩ : ∃ j, k' = j + 1 := ⟨k' - 1, by omega⟩
          exact ih hL k k' (by omega) hz
      · rw [List.dropWhile_cons_of_neg e] at hL
        exact zer _ hL k'
  exact gen _ h0

theorem far (c : Cfg 16 11) (hb : M16x12Over.Bad c) (ha : ∀ m, M16x12.Overflowing (it M m c) → M16x12Over.ma (it M m c) = 0) : Far c := by
  have hr := (M16x12Over.bad_run hb).1
  obtain ⟨T0, p, hB, hO⟩ := border_bad c hb
  have pp := pas_pos hr
  obtain ⟨n0, n01, n02⟩ := hb.2.2.2 T0
  have dov : ∀ n, M16x12.Overflowing (it M (n + n0) c) → Ov (fun n => (it M (n + n0) c).1) (fun n => pos (fun n => it M n c) (n + n0)) (fun n => tape (fun n => it M n c) (n + n0)) n := fun n hd =>
    ⟨hd.1, by beta_reduce; rw [tape_head]; exact hd.2⟩
  have ov : ∀ n, Ov (fun n => (it M (n + n0) c).1) (fun n => pos (fun n => it M n c) (n + n0)) (fun n => tape (fun n => it M n c) (n + n0)) n → M16x12.Overflowing (it M (n + n0) c) := fun n hn => by
    refine ⟨hn.1, ?_⟩
    have := hn.2; beta_reduce at this; rwa [tape_head] at this
  have g : Bd (fun n => (it M (n + n0) c).1) (fun n => pos (fun n => it M n c) (n + n0)) (fun n => tape (fun n => it M n c) (n + n0)) p := by
    refine ⟨fun n => ?_, fun n => hB.1 _ (by omega), fun n => (hO _ (by omega)).1, fun n => (hO _ (by omega)).2, fun n hn => hB.2 (n + n0) (by omega) (ov n hn), fun n => ?_, fun n => finite_tape _ _⟩
    · have := pp (n + n0); unfold StepAt at *; beta_reduce; rw [show n + 1 + n0 = n + n0 + 1 by omega]; exact this
    · obtain ⟨m, h1, h2⟩ := hb.2.2.2 (n + n0)
      refine ⟨m - n0, by omega, dov _ ?_⟩
      rw [show m - n0 + n0 = m by omega]; exact h2
  have left : ∀ n, Ov (fun n => (it M (n + n0) c).1) (fun n => pos (fun n => it M n c) (n + n0)) (fun n => tape (fun n => it M n c) (n + n0)) n → ∀ x, x < p →
      tape (fun n => it M n c) (n + n0) x = (it M (n + n0) c).2.1.getD (p - 1 - x).toNat 0 := fun n hn x hx => by
    have hp := g.ov n hn
    have hp : pos (fun n => it M n c) (n + n0) = p := hp
    unfold tape cell
    rw [hp, ite_eq_left hx]
  intro b
  obtain ⟨m, hm⟩ := far_pos g (dov 0 (by rw [Nat.zero_add]; exact n02)) (fun n hn x hx => by beta_reduce; rw [left n hn x hx]; exact ma_clp (ha _ (ov n hn)) _)
    (fun n hn u v uv up u0 => by
      beta_reduce at u0 ⊢
      rw [left n hn u up] at u0
      rw [left n hn v (by omega)]
      exact ma_ctg (ha _ (ov n hn)) _ _ (by omega) u0) b
  exact ⟨m + n0, hm⟩

theorem right_bad (c : Cfg 16 11) (hb : M16x12Over.Bad c) (ha : ∀ m, M16x12.Overflowing (it M m c) → M16x12Over.ma (it M m c) = 0) :
    ∃ m, M16x12.Overflowing (it M m c) ∧ M16x12Over.mr (it M m c) = 0 := right_far c hb ha (far c hb ha)
end M16x12.F
