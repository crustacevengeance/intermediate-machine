import IntermediateMachine.M22x18.Loop
import IntermediateMachine.M22x18.PhaseSystem
/-! Passing to numbers: numbered letters, phases in `Z/M`. -/
namespace M22x18.Cop
open Mach Relation Function

abbrev bt (k : ℕ) : ℕ := 2 * k + 3

theorem exists_cod (S : Type) [Finite S] (k : ℕ) : ∃ L : ℕ, Nat.Coprime 2 (bt k * L) ∧ Nat.Coprime (bt k) L ∧ 0 < L ∧
    ∃ cod : Msg S k → ZMod L, Injective cod ∧ cod (.push 0) = 0 := by
  let f : Msg S k → Fin (k + 1) ⊕ S ⊕ (ZMod 2 × Bool) := fun x => match x with
    | .push w => .inl w | .flip s => .inr (.inl s) | .par B c => .inr (.inr (B, c))
  have hf : Injective f := by
    intro x y h
    cases x <;> cases y <;> simp_all [f]
  have : Finite (ZMod 2) := inferInstanceAs (Finite (Fin 2))
  have := Finite.of_injective f hf
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Msg S k)
  cases n with
  | zero => exact (e (.push 0)).elim0
  | succ n =>
    let e' := e.trans (Equiv.swap (e (.push 0)) 0)
    let L := 2 * (bt k * (n + 1)) + 1
    have c1 : Nat.Coprime (bt k) L := by
      have : L = bt k * (2 * (n + 1)) + 1 := by simp only [L]; ring
      rw [this]; simp
    have c2 : Nat.Coprime 2 (bt k * L) := by
      refine Nat.Coprime.mul_right ?_ ?_
      · rw [show bt k = 2 * (k + 1) + 1 by simp only [bt]; ring]; simp
      · simp [L]
    have hL : n + 1 ≤ L := by
      have : 1 * (n + 1) ≤ bt k * (n + 1) := Nat.mul_le_mul_right _ (by simp only [bt]; omega)
      simp only [L]; omega
    refine ⟨L, c2, c1, by omega, fun x => ((e' x).val : ZMod L), fun x y h => ?_, by simp [e']⟩
    have : NeZero L := ⟨by omega⟩
    have h2 := congrArg ZMod.val h
    simp only [ZMod.val_natCast] at h2
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (e' x).isLt hL), Nat.mod_eq_of_lt (lt_of_lt_of_le (e' y).isLt hL)] at h2
    exact e'.injective (Fin.ext h2)

theorem exists_num (S : Type) [Finite S] (k : ℕ) : ∃ (F : ℕ) (np : Pl S k ≃ ℕ), ∀ j, np (.I j) = F + j := by
  let T := Fin 3 ⊕ (S × Bool × Fin (k + 1)) ⊕ S ⊕ (ZMod 2 × Bool × S) ⊕ (ZMod 2 × Bool × S)
  have : Finite (ZMod 2) := inferInstanceAs (Finite (Fin 2))
  obtain ⟨F, ⟨e⟩⟩ := Finite.exists_equiv_fin T
  let g : Pl S k ≃ T ⊕ ℕ :=
    { toFun := fun a => match a with
        | .x => .inl (.inl 0) | .y => .inl (.inl 1) | .Z => .inl (.inl 2) | .I j => .inr j
        | .P s f w => .inl (.inr (.inl (s, f, w))) | .F s => .inl (.inr (.inr (.inl s)))
        | .H B c s => .inl (.inr (.inr (.inr (.inl (B, c, s))))) | .R B c s => .inl (.inr (.inr (.inr (.inr (B, c, s)))))
      invFun := fun a => match a with
        | .inl (.inl 0) => .x | .inl (.inl 1) => .y | .inl (.inl 2) => .Z | .inr j => .I j
        | .inl (.inr (.inl (s, f, w))) => .P s f w | .inl (.inr (.inr (.inl s))) => .F s
        | .inl (.inr (.inr (.inr (.inl (B, c, s))))) => .H B c s | .inl (.inr (.inr (.inr (.inr (B, c, s))))) => .R B c s
      left_inv := fun a => by cases a <;> rfl
      right_inv := fun a => by
        rcases a with (a | ⟨s, f, w⟩ | s | ⟨B, c, s⟩ | ⟨B, c, s⟩) | j
        · match a with
          | 0 => rfl
          | 1 => rfl
          | 2 => rfl
        all_goals rfl }
  let h : Fin F ⊕ ℕ ≃ ℕ :=
    { toFun := fun a => match a with | .inl i => i.val | .inr j => F + j
      invFun := fun n => if h : n < F then .inl ⟨n, h⟩ else .inr (n - F)
      left_inv := fun a => by rcases a with i | j <;> simp
      right_inv := fun n => by by_cases h : n < F <;> simp [h]; omega }
  exact ⟨F, g.trans ((Equiv.sumCongr e (Equiv.refl ℕ)).trans h), fun j => rfl⟩

section
variable {S : Type} {k L : ℕ} [NeZero L] (np : Pl S k ≃ ℕ) (φ : G (bt k) L ≃+ ZMod (2 * (bt k * L))) (σ : Sys S k (bt k) L)
def enc : La S k → ℕ | .o => 0 | .e => 1 | .pl a => 2 + 2 * np a | .ht a => 3 + 2 * np a
def dec' : ℕ → La S k | 0 => .o | 1 => .e | n + 2 => if n % 2 = 0 then .pl (np.symm (n / 2)) else .ht (np.symm (n / 2))
theorem dec_enc (a : La S k) : dec' np (enc np a) = a := by
  cases a with
  | o => rfl
  | e => rfl
  | pl a =>
    show dec' np (2 + 2 * np a) = _
    rw [show 2 + 2 * np a = 2 * np a + 2 by ring, dec', ite_eq_left (by omega), show 2 * np a / 2 = np a by omega, np.symm_apply_apply]
  | ht a =>
    show dec' np (3 + 2 * np a) = _
    rw [show 3 + 2 * np a = (2 * np a + 1) + 2 by ring, dec', ite_eq_right (by omega), show (2 * np a + 1) / 2 = np a by omega, np.symm_apply_apply]

noncomputable def psy (F : ℕ) : PS where
  r := 2 + 2 * (F + σ.m + 1)
  M := 2 * (bt k * L)
  wt n := (φ (σ.l (dec' np n))).val
  W h n := (σ.W (φ.symm (h : ZMod (2 * (bt k * L)))) (dec' np n)).map (enc np)

instance neM : NeZero (2 * (bt k * L)) := ⟨by have := NeZero.pos L; positivity⟩
theorem step_im {F} (X X' : Cf S k (bt k) L) (h : σ.st X = some X') :
    (psy np φ σ F).step (X.1.map (enc np), (φ X.2).val) = (X'.1.map (enc np), (φ X'.2).val) := by
  obtain ⟨v, h0⟩ := X
  cases v with
  | nil => cases h
  | cons a v =>
    obtain rfl := Option.some.inj h
    simp only [List.map_cons, PS.step, psy, dec_enc, ZMod.natCast_zmod_val, AddEquiv.symm_apply_apply, List.map_append, map_add, ZMod.val_add]
theorem halts_im {F} (X : Cf S k (bt k) L) : (psy np φ σ F).Halts (X.1.map (enc np)) (φ X.2).val ↔ Hal σ.st X := by
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing X with
    | zero => exact ⟨0, .stop (by obtain ⟨v, h⟩ := X; have : v = [] := by simpa using hn
                                  subst this; rfl)⟩
    | succ n ih =>
      cases h : σ.st X with
      | none => exact ⟨0, .stop h⟩
      | some X' =>
        rw [iterate_succ_apply, step_im np φ σ X X' h] at hn
        obtain ⟨m, hm⟩ := ih X' hn
        exact ⟨m + 1, .next h hm⟩
  · rintro ⟨n, hn⟩
    induction hn with
    | @stop X e =>
      refine ⟨0, ?_⟩
      obtain ⟨v, h⟩ := X
      cases v with
      | nil => rfl
      | cons a v => cases e
    | @next _ X X' h _ ih =>
      obtain ⟨m, hm⟩ := ih
      exact ⟨m + 1, by rw [iterate_succ_apply, step_im np φ σ X X' h]; exact hm⟩

/-! ### emitted letters -/
theorem nx_ne (B s f r j) : σ.nx B s f r ≠ .I j := by
  unfold Sys.nx
  split
  · split
    · split
      · split <;> simp
      all_goals simp
    · split
      · split <;> simp
      all_goals simp
  · simp
theorem wp_I {h : G (bt k) L} {a : Pl S k} {j} (hb : Pl.I j ∈ σ.wp h a) : ∃ j', a = .I j' ∧ j ≤ j' := by
  cases a with
  | x => simp only [Sys.wp] at hb; split at hb <;> simp at hb
  | y =>
    simp only [Sys.wp] at hb
    split at hb
    · split at hb <;> simp at hb
    · simp at hb
    · split at hb <;> simp at hb
  | Z =>
    simp only [Sys.wp] at hb
    split at hb
    · simp at hb
    · simp at hb
    · split at hb <;> simp at hb
  | I j' =>
    refine ⟨j', rfl, ?_⟩
    simp only [Sys.wp, List.mem_cons, List.mem_replicate] at hb
    rcases hb with hb | hb
    · split at hb <;> cases hb; omega
    · cases hb.2
  | P s f w =>
    simp only [Sys.wp, List.mem_cons, List.mem_replicate] at hb
    rcases hb with hb | hb
    · exact absurd hb.symm (nx_ne σ _ _ _ _ _)
    · cases hb.2
  | F s => simp [Sys.wp] at hb
  | H B c s => simp only [Sys.wp] at hb; split at hb <;> simp at hb
  | R B c s => simp [Sys.wp] at hb
variable {np} {F : ℕ} (hF : ∀ j, np (.I j) = F + j)
include hF
theorem not_I {a : Pl S k} (h : np a < F) (j) : a ≠ .I j := by rintro rfl; rw [hF] at h; omega
theorem lt_F {a : Pl S k} (h : ∀ j, a ≠ .I j) : np a < F := by
  by_contra h'
  refine h (np a - F) (np.injective ?_)
  rw [hF]; omega
theorem small {m : ℕ} {a : Pl S k} (h : ∀ j, a = .I j → j ≤ m) : np a < F + m + 1 := by
  by_cases h' : ∃ j, a = .I j
  · obtain ⟨j, rfl⟩ := h'; have := h j rfl; rw [hF]; omega
  · push Not at h'; have := lt_F hF h'; omega
theorem psy_WF : (psy np φ σ F).WF := by
  refine ⟨NeZero.pos (2 * (bt k * L)), by simp only [psy]; omega, fun h _ a ha b hb => ?_⟩
  simp only [psy, List.mem_map] at ha hb ⊢
  obtain ⟨c, hc, rfl⟩ := hb
  have good : ∀ c : Pl S k, (∀ j, c = .I j → j ≤ σ.m) → enc np (.pl c) < 2 + 2 * (F + σ.m + 1) ∧ enc np (.ht c) < 2 + 2 * (F + σ.m + 1) := by
    intro c hc; have := small hF hc; simp only [enc]; omega
  have gC : ∀ c ∈ C0 σ, enc np c < 2 + 2 * (F + σ.m + 1) := by
    intro c hc
    simp only [C0, dbl, mir, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact (good _ (by rintro j ⟨⟩; exact le_rfl)).1
    · exact (good _ (by rintro j ⟨⟩)).1
    · exact (good _ (by rintro j ⟨⟩)).2
    · exact (good _ (by rintro j ⟨⟩; exact le_rfl)).2
  have em : ∀ h n, n < F + σ.m + 1 → ∀ c ∈ σ.wp h (np.symm n), ∀ j, c = .I j → j ≤ σ.m := by
    rintro h n hn c hc j rfl
    obtain ⟨j', e, le⟩ := wp_I σ hc
    have : n = F + j' := by rw [← hF, ← e, np.apply_symm_apply]
    omega
  match a, ha, hc with
  | 0, _, hc =>
    simp only [dec', Sys.W] at hc
    split at hc
    · exact gC c hc
    · simp at hc
  | 1, _, hc => exact gC c hc
  | n + 2, ha, hc =>
    simp only [dec'] at hc
    split at hc
    · simp only [Sys.W, List.mem_map] at hc
      obtain ⟨c, hc', rfl⟩ := hc
      exact (good c (em _ _ (by omega) c hc')).1
    · simp only [Sys.W, mir, List.mem_map, List.mem_reverse] at hc
      obtain ⟨c, hc', rfl⟩ := hc
      exact (good c (em _ _ (by omega) c hc')).2
omit hF
theorem wp_len (h : G (bt k) L) (a : Pl S k) : (σ.wp h a).length ≤ bt k := by
  cases a with
  | x => simp only [Sys.wp]; split <;> simp
  | y =>
    simp only [Sys.wp]
    split
    · split <;> simp
    · simp
    · split <;> simp
  | Z =>
    simp only [Sys.wp]
    split
    · simp
    · simp
    · split <;> simp
  | I j => have := (σ.D j).isLt; simp [Sys.wp]; omega
  | P s f w => have := w.isLt; simp [Sys.wp]; omega
  | F s => simp [Sys.wp]
  | H B c s => simp only [Sys.wp]; split <;> simp
  | R B c s => simp [Sys.wp]
theorem psy_len (h a) : ((psy np φ σ F).W h a).length ≤ bt k + 4 := by
  simp only [psy, List.length_map]
  cases dec' np a with
  | o => simp only [Sys.W]; split <;> simp [C0, dbl, mir]
  | e => simp [Sys.W, C0, dbl, mir]
  | pl a => have := wp_len σ (φ.symm (h : ZMod (2 * (bt k * L)))) a; simp only [Sys.W, List.length_map]; omega
  | ht a => have := wp_len σ (φ.symm (h : ZMod (2 * (bt k * L))) - σ.lp a) a; simp only [Sys.W, mir, List.length_map, List.length_reverse]; omega
end
end M22x18.Cop
