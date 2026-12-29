import IntermediateMachine.M22x18.Copies
import Mathlib.Data.List.Count
/-! One instruction of the register machine with copies = several passes. -/
namespace M22x18.Cop
open Mach Relation Function
variable {S : Type} {k β L : ℕ} (σ : Sys S k β L)

abbrev KC (S : Type) (k : ℕ) := S × (Fin k → ℕ) × ℕ
def hal (c : Bool) (K : ℕ) : ℕ := if c then (K + 1) / 2 else K / 2
/-- one step; `none` = no copy is left -/
def kst (δ : S → KI S k) : KC S k → Option (KC S k) := fun (s, r, K) => match δ s with
  | .inc i s' => some (s', update r i (r i + 1), K)
  | .dec i nz z => if r i = 0 then some (z, r, K) else some (nz, update r i (r i - 1), K)
  | .hlv c s0 s1 => if hal c K = 0 then none else some (if (K : ZMod 2) = 0 then s0 else s1, r, hal c K)
  | .idle => some (s, r, K)

/-! ### tape = list of nonzero digits -/
abbrev Bd (k : ℕ) := List (Fin (k + 1))
def num (β : ℕ) : Bd k → ℕ | [] => 0 | d :: a => d.val + β * num β a
def ps (w : Fin (k + 1)) (b : Bd k) : Bd k := if w = 0 then b else w :: b
theorem pw_num (b : Bd k) (w) : pw β (num β b) w = num β (ps w b) := by
  unfold pw ps; split
  · rfl
  · simp [num, add_comm]
theorem num_div (hβ : k < β) (d : Fin (k + 1)) (a : Bd k) : num β (d :: a) / β = num β a := by
  have := d.isLt
  rw [num, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
theorem num_mod [NeZero β] (hβ : k < β) (d : Fin (k + 1)) (a : Bd k) : ((num β (d :: a) : ℕ) : ZMod β).val = d.val := by
  have := d.isLt
  rw [ZMod.val_natCast, num, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- K copies, control letter π, remaining `a`, output `b` -/
def cf (K : ℕ) (B : ZMod 2) (π : Pl S k) (a b : Bd k) : Cf S k β L := (cp K (vf (num β a) π (num β b)), (B, 0, 0))
structure Enc (c : KC S k) (X : Cf S k β L) : Prop where
  K : 1 ≤ c.2.2
  e : ∃ (a : Bd k) (B : ZMod 2), 0 ∉ a ∧ (∀ i : Fin k, a.count i.succ = c.2.1 i) ∧ X = cf c.2.2 B (.P c.1 false 0) a []

variable [NeZero β] (hc : Injective σ.cod) (h0 : σ.cod (.push 0) = 0) (hβ : k < β)
include hc
theorem passP {K : ℕ} (hK : 1 ≤ K) (B) (s f w) (a b : Bd k) (h : isH (σ.nx B s f ((num β a : ℕ) : ZMod β).val) = isH (σ.nx B s f ((num β a : ℕ) : ZMod β).val)) :
    Tr σ (cf K B (.P s f w) a b) (cp K (vf (num β a / β) (σ.nx B s f ((num β a : ℕ) : ZMod β).val) (num β (ps w b))), (B, 0, 0)) := by
  have p := pass_cp σ (a := num β a) (b := num β b) (π := .P s f w) rfl hK (B, 0, 0)
  rwa [ep_push σ hc (w := w) (π' := σ.nx B s f ((num β a : ℕ) : ZMod β).val) rfl rfl, pw_num] at p
theorem passNil {K : ℕ} (hK : 1 ≤ K) (B) (s f w) (b : Bd k) :
    Tr σ (cf K B (.P s f w) [] b) (cf K B (σ.nx B s f 0) [] (ps w b)) := by
  have p := passP σ hc hK B s f w [] b rfl
  simpa [num, cf] using p
theorem passF {K : ℕ} (hK : 1 ≤ K) (B) (s) (b : Bd k) : Tr σ (cf K B (.F s) [] b) (cf K B (.P s false 0) b []) := by
  have p := pass_cp σ (a := 0) (b := num β b) (π := .F s) rfl hK (B, 0, 0)
  rwa [ep_flip σ hc] at p
include hβ
theorem passC {K : ℕ} (hK : 1 ≤ K) (B) (s f w d) (a b : Bd k) :
    Tr σ (cf K B (.P s f w) (d :: a) b) (cf K B (σ.nx B s f d.val) a (ps w b)) := by
  have p := passP σ hc hK B s f w (d :: a) b rfl
  rwa [num_div hβ, num_mod hβ] at p

/-- copying the whole tape -/
theorem recopie {K : ℕ} (hK : 1 ≤ K) (B) (s : S) : ∀ (a b : Bd k) (f : Bool) (w : Fin (k + 1)), 0 ∉ a →
    ∃ f' w' b' rem, Red σ.st (cf K B (.P s f w) a b) (cf K B (.P s f' w') [] b') ∧ (rem ++ ps w' b').Perm (a ++ ps w b) ∧
      ((f' = f ∧ rem = [] ∧ ∀ i nz z, σ.δ s = .dec i nz z → f = false → i.succ ∉ a) ∨
        (f' = true ∧ f = false ∧ ∃ i nz z, σ.δ s = .dec i nz z ∧ rem = [i.succ] ∧ i.succ ∈ a)) := by
  intro a
  induction a with
  | nil => intro b f w _; exact ⟨f, w, b, [], .refl, .refl _, .inl ⟨rfl, rfl, by simp⟩⟩
  | cons d a ih =>
    intro b f w h0
    simp only [List.mem_cons, not_or] at h0
    have hd : d.val ≠ 0 := fun h => h0.1 (Fin.ext h).symm
    have hd0 : d ≠ 0 := fun h => h0.1 h.symm
    have p := passC σ hc hβ hK B s f w d a b
    -- ordinary case: the digit is copied
    have ord : σ.nx B s f d.val = .P s f d → (∀ i nz z, σ.δ s = .dec i nz z → f = false → i.succ ≠ d) →
        ∃ f' w' b' rem, Red σ.st (cf K B (.P s f w) (d :: a) b) (cf K B (.P s f' w') [] b') ∧ (rem ++ ps w' b').Perm (d :: a ++ ps w b) ∧
        ((f' = f ∧ rem = [] ∧ ∀ i nz z, σ.δ s = .dec i nz z → f = false → i.succ ∉ d :: a) ∨
        (f' = true ∧ f = false ∧ ∃ i nz z, σ.δ s = .dec i nz z ∧ rem = [i.succ] ∧ i.succ ∈ d :: a)) := by
      intro e hne
      rw [e] at p
      obtain ⟨f', w', b', rem, h1, h2, h3⟩ := ih (ps w b) f d h0.2
      refine ⟨f', w', b', rem, p.to_reflTransGen.trans h1, h2.trans ?_, ?_⟩
      · rw [show ps d (ps w b) = d :: ps w b by simp only [ps, hd0, ite_false]]
        exact List.perm_middle
      · rcases h3 with ⟨x1, x2, x3⟩ | ⟨x1, x2, i, nz, z, x3, x4, x5⟩
        · refine .inl ⟨x1, x2, fun i nz z h hf => ?_⟩
          simp only [List.mem_cons, not_or]; exact ⟨hne i nz z h hf, x3 i nz z h hf⟩
        · exact .inr ⟨x1, x2, i, nz, z, x3, x4, by simp [x5]⟩
    have hlt := d.isLt
    cases hi : σ.δ s with
    | inc i s' => rw [hi] at ord; exact ord (by simp [Sys.nx, hlt, hd, hi]) (by simp)
    | hlv c s0 s1 => rw [hi] at ord; exact ord (by simp [Sys.nx, hlt, hd, hi]) (by simp)
    | idle => rw [hi] at ord; exact ord (by simp [Sys.nx, hlt, hd, hi]) (by simp)
    | dec i nz z =>
      by_cases hf : f = false ∧ d.val = i.val + 1
      · -- the digit is erased
        obtain ⟨rfl, hdi⟩ := hf
        have hdi' : d = i.succ := Fin.ext hdi
        have e : σ.nx B s false d.val = .P s true 0 := by simp [Sys.nx, hi, hdi]
        rw [e] at p
        obtain ⟨f', w', b', rem, h1, h2, h3⟩ := ih (ps w b) true 0 h0.2
        have : f' = true ∧ rem = [] := by
          rcases h3 with ⟨x1, x2, _⟩ | ⟨_, x2, _⟩
          · exact ⟨x1, x2⟩
          · cases x2
        obtain ⟨rfl, rfl⟩ := this
        refine ⟨true, w', b', [i.succ], p.to_reflTransGen.trans h1, ?_, .inr ⟨rfl, rfl, i, nz, z, rfl, rfl, by simp [hdi']⟩⟩
        rw [hdi']
        exact List.Perm.cons _ (by simpa [ps] using h2)
      · rw [hi] at ord
        refine ord (by simp only [Sys.nx, hlt, hd, hi, dite_true, ite_false, hf]) ?_
        intro i' nz' z' h hff he
        cases h
        exact hf ⟨hff, by rw [← he]; rfl⟩

include h0
/-- ONE INSTRUCTION -/
theorem instr {c : KC S k} {X : Cf S k β L} (h : Enc c X) :
    match kst σ.δ c with
    | none => ∃ g, Tr σ X ([], g)
    | some c' => ∃ X', Tr σ X X' ∧ Enc c' X' := by
  obtain ⟨s, r, K⟩ := c
  obtain ⟨hK, a, B, ha, hr, rfl⟩ := h
  simp only at hK ha hr
  obtain ⟨f', w', b', rem, h1, h2, h3⟩ := recopie σ hc hβ hK B s a [] false 0 ha
  rw [show a ++ ps 0 [] = a by simp [ps]] at h2
  have p := passNil σ hc hK B s f' w' b'
  have z1 : 0 ∉ ps w' b' := fun h => ha (h2.subset (by simp [h]))
  have nxt : ∀ s' (b : Bd k) (r' : Fin k → ℕ), 0 ∉ b → (∀ i : Fin k, b.count i.succ = r' i) →
      σ.nx B s f' 0 = .F s' → b = ps w' b' → ∃ X', Tr σ (cf K B (.P s false 0) a []) X' ∧ Enc (s', r', K) X' := by
    intro s' b r' hb hr' e e2
    rw [e, ← e2] at p
    exact ⟨_, .trans_right h1 (p.trans (passF σ hc hK B s' b)), hK, b, B, hb, hr', rfl⟩
  cases hi : σ.δ s with
  | idle =>
    simp only [kst, hi]
    have hrem : rem = [] := by
      rcases h3 with ⟨_, h, _⟩ | ⟨_, _, _, _, _, h, _⟩
      · exact h
      · rw [hi] at h; cases h
    subst hrem
    exact nxt s _ r z1 (fun i => by rw [← hr i]; exact h2.count_eq _) (by simp [Sys.nx, hi]) rfl
  | dec i nz z =>
    simp only [kst, hi]
    rcases h3 with ⟨rfl, rfl, h4⟩ | ⟨rfl, _, i', nz', z', h4, rfl, h5⟩
    · have : r i = 0 := by rw [← hr i]; exact List.count_eq_zero.2 (h4 i nz z hi rfl)
      rw [ite_eq_left this]
      exact nxt z _ r z1 (fun i => by rw [← hr i]; exact h2.count_eq _) (by simp [Sys.nx, hi]) rfl
    · rw [hi] at h4; cases h4
      have hp : r i ≠ 0 := by rw [← hr i]; exact fun h => List.count_eq_zero.1 h h5
      rw [ite_eq_right hp]
      refine nxt nz _ _ z1 (fun j => ?_) (by simp [Sys.nx, hi]) rfl
      have := h2.count_eq j.succ
      rw [hr j] at this
      by_cases hj : j = i
      · subst hj; simp at this ⊢; omega
      · have hj' : ¬ i.succ = j.succ := fun h => hj (Fin.succ_injective _ h).symm
        simp [hj, List.count_cons, hj'] at this ⊢; omega
  | inc i s' =>
    simp only [kst, hi]
    rcases h3 with ⟨rfl, rfl, _⟩ | ⟨_, _, _, _, _, h, _⟩
    swap
    · rw [hi] at h; cases h
    have e1 : σ.nx B s false 0 = .P s true i.succ := by simp [Sys.nx, hi]
    have e2 : σ.nx B s true 0 = .F s' := by simp [Sys.nx, hi]
    rw [e1] at p
    have q := passNil σ hc hK B s true i.succ (ps w' b')
    rw [e2] at q
    have e3 : ps i.succ (ps w' b') = i.succ :: ps w' b' := by simp only [ps, Fin.succ_ne_zero, ite_false]
    rw [e3] at q
    refine ⟨_, .trans_right h1 (p.trans (q.trans (passF σ hc hK B s' _))), hK, _, B, ?_, fun j => ?_, rfl⟩
    · simp only [List.mem_cons, not_or]; exact ⟨(Fin.succ_ne_zero i).symm, z1⟩
    · have := h2.count_eq j.succ
      rw [hr j] at this
      by_cases hj : j = i
      · subst hj; simp at this ⊢; omega
      · have hj' : ¬ i.succ = j.succ := fun h => hj (Fin.succ_injective _ h).symm
        simp [hj, List.count_cons, hj'] at this ⊢; omega
  | hlv c s0 s1 =>
    simp only [kst, hi]
    rcases h3 with ⟨rfl, rfl, _⟩ | ⟨_, _, _, _, _, h, _⟩
    swap
    · rw [hi] at h; cases h
    have e1 : σ.nx B s false 0 = .H B c s := by simp [Sys.nx, hi]
    rw [e1] at p
    have q := pass_H σ hc (num β (ps w' b')) s B c hK
    have pq := p.trans q
    change Tr σ _ (cp (hal c K) _, _) at pq
    by_cases hz : hal c K = 0
    · rw [ite_eq_left hz]
      rw [hz] at pq
      exact ⟨_, .trans_right h1 pq⟩
    · rw [ite_eq_right hz]
      have hK' : 1 ≤ hal c K := by omega
      have t := pass_cp σ (a := 0) (b := num β (ps w' b')) (π := .R B c s) rfl hK' (B + (K : ZMod 2), 0, 0)
      rw [ep_R σ hc h0, show σ.br s (B + (K : ZMod 2) - B) = if (K : ZMod 2) = 0 then s0 else s1 by
        rw [add_sub_cancel_left]; simp [Sys.br, hi]] at t
      have u := passF σ hc hK' (B + (K : ZMod 2)) (if (K : ZMod 2) = 0 then s0 else s1) (ps w' b')
      exact ⟨_, .trans_right h1 (pq.trans (t.trans u)), hK', _, _, z1, fun j => by show _ = r j; rw [← hr j]; exact h2.count_eq _, rfl⟩

/-- the phase system halts iff the machine dies -/
theorem hal_iff {c : KC S k} {X : Cf S k β L} (h : Enc c X) : Hal σ.st X ↔ Hal (kst σ.δ) c := by
  constructor
  · intro hX
    by_contra hn
    refine not_hal (P := fun X => ∃ c, Enc c X ∧ ¬ Hal (kst σ.δ) c) ?_ ⟨c, h, hn⟩ hX
    rintro X ⟨c, h, hn⟩
    have i := instr σ hc h0 hβ h
    cases e : kst σ.δ c with
    | none => exact absurd ⟨0, .stop e⟩ hn
    | some c' =>
      rw [e] at i
      obtain ⟨X', h1, h2⟩ := i
      exact ⟨X', h1, c', h2, fun ⟨n, hn'⟩ => hn ⟨n + 1, .next e hn'⟩⟩
  · rintro ⟨n, hn⟩
    induction hn generalizing X with
    | stop e =>
      have i := instr σ hc h0 hβ h
      rw [e] at i
      obtain ⟨g, i⟩ := i
      exact (Hal.iff_red i.to_reflTransGen).2 ⟨0, .stop rfl⟩
    | next e _ ih =>
      have i := instr σ hc h0 hβ h
      rw [e] at i
      obtain ⟨X', h1, h2⟩ := i
      exact (Hal.iff_red h1.to_reflTransGen).2 (ih h2)

/-! ### loading -/
/-- `D 1 ... D m` = the initial tape -/
def Sys.bande : ℕ → Bd k | 0 => [] | j + 1 => σ.D (j + 1) :: Sys.bande j
theorem charge {K : ℕ} (hK : 1 ≤ K) (B) : ∀ (j : ℕ) (b : Bd k), (∀ i, i ≤ j → σ.D i ≠ 0) →
    ∃ b', Tr σ (cf K B (.I j) [] b) (cf K B (.F σ.s0) [] b') ∧ b'.Perm (((List.range (j + 1)).map σ.D) ++ b) := by
  intro j
  have one : ∀ j b, σ.D j ≠ 0 → Tr σ (cf K B (.I j) [] b) (cf K B (if j = 0 then .F σ.s0 else .I (j - 1)) [] (σ.D j :: b)) := by
    intro j b hj
    have p := pass_cp σ (a := 0) (b := num β b) (π := .I j) rfl hK (B, 0, 0)
    rw [ep_push σ hc (w := σ.D j) (π' := if j = 0 then .F σ.s0 else .I (j - 1)) rfl (by simp [Sys.wp]), pw_num] at p
    simpa [cf, num, ps, hj] using p
  induction j with
  | zero => intro b h; exact ⟨_, one 0 b (h 0 le_rfl), by simp⟩
  | succ j ih =>
    intro b h
    obtain ⟨b', h1, h2⟩ := ih (σ.D (j + 1) :: b) fun i hi => h i (by omega)
    refine ⟨b', (one (j + 1) b (h _ le_rfl)).trans (by simpa using h1), h2.trans ?_⟩
    rw [List.range_succ (n := j + 1), List.map_append]; simp

/-- start -/
theorem depart_ok (r : Fin k → ℕ) (hD : ∀ i, i ≤ σ.m → σ.D i ≠ 0)
    (hr : ∀ i : Fin k, ((List.range (σ.m + 1)).map σ.D).count i.succ = r i) {K : ℕ} (hK : 1 ≤ K) (B : ZMod 2) :
    Hal σ.st (((List.replicate K (C0 σ)).flatten, (B, 0, 0)) : Cf S k β L) ↔ Hal (kst σ.δ) (σ.s0, r, K) := by
  obtain ⟨b', h1, h2⟩ := charge σ hc h0 hβ hK B σ.m [] hD
  have h3 := h1.trans (passF σ hc hK B σ.s0 b')
  rw [List.append_nil] at h2
  have e : (((List.replicate K (C0 σ)).flatten, (B, 0, 0)) : Cf S k β L) = cf K B (.I σ.m) [] [] := by simp [cf, cp, C0, vf, num]
  rw [e, Hal.iff_red h3.to_reflTransGen]
  refine hal_iff σ hc h0 hβ ⟨hK, b', B, fun h => ?_, fun i => by rw [h2.count_eq]; exact hr i, rfl⟩
  have := h2.subset h
  simp only [List.mem_map, List.mem_range] at this
  obtain ⟨i, hi, h⟩ := this
  exact hD i (by omega) h
theorem depart_X (hX : σ.X = true) (r : Fin k → ℕ) (hD : ∀ i, i ≤ σ.m → σ.D i ≠ 0)
    (hr : ∀ i : Fin k, ((List.range (σ.m + 1)).map σ.D).count i.succ = r i) :
    Hal σ.st (([.o], 0) : Cf S k β L) ↔ Hal (kst σ.δ) (σ.s0, r, 1) := by
  rw [← depart_ok σ hc h0 hβ r hD hr le_rfl 0]
  refine Hal.iff_red (.single ?_)
  simp [Sys.st, Sys.W, Sys.l, hX]; rfl
theorem depart_fin (hX : σ.X = false) (r : Fin k → ℕ) (hD : ∀ i, i ≤ σ.m → σ.D i ≠ 0)
    (hr : ∀ i : Fin k, ((List.range (σ.m + 1)).map σ.D).count i.succ = r i) {s : ℕ} (hs : 1 ≤ s) :
    Hal σ.st ((.o :: .e :: List.replicate (s - 1) .o, 0) : Cf S k β L) ↔ Hal (kst σ.δ) (σ.s0, r, s) := by
  rw [← depart_ok σ hc h0 hβ r hD hr hs 1]
  have key : ∀ n, em σ ((1, 0, 0) : G β L) (List.replicate n .o) = (List.replicate n (C0 σ)).flatten ∧ lw σ (List.replicate n .o) = 0 := by
    intro n
    induction n with
    | zero => simp [em, lw]
    | succ n ih =>
      rw [List.replicate_succ, em, lw, show σ.l .o = 0 from rfl, add_zero, ih.1, ih.2]
      simp [Sys.W, List.replicate_succ]
  have p := run σ (.o :: .e :: List.replicate (s - 1) .o) [] 0
  have e1 : (0 : G β L) + σ.l .o + σ.l .e = (1, 0, 0) := by simp [Sys.l]
  have e2 : em σ (0 : G β L) (.o :: .e :: List.replicate (s - 1) .o) = (List.replicate s (C0 σ)).flatten := by
    obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
    rw [em, em, e1, Nat.add_sub_cancel, (key n).1]
    simp [Sys.W, hX, List.replicate_succ]
  have e3 : (0 : G β L) + lw σ (.o :: .e :: List.replicate (s - 1) .o) = (1, 0, 0) := by
    rw [lw, lw, (key _).2, ← add_assoc, ← add_assoc, e1, add_zero]
  rw [e2, e3] at p
  simpa using Hal.iff_red p
end M22x18.Cop
