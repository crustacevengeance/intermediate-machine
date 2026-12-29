import IntermediateMachine.Machine.Rounds
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
/-! REGISTER MACHINE WITH COPIES, inside an abstract phase system (phases in a group).
A copy is `V V^` (V followed by its mirror); V = x^a π y^b Z; the tape is read from `a` in base β and copied into `b`. -/
namespace M22x18.Cop
open Mach Relation

/-- instructions: `hlv c s0 s1` halves the number of copies (`c`: rounded up) and branches on the parity -/
inductive KI (S : Type) (k : ℕ) | inc (i : Fin k) (s : S) | dec (i : Fin k) (nz z : S) | hlv (c : Bool) (s0 s1 : S) | idle
inductive Msg (S : Type) (k : ℕ) | push (w : Fin (k + 1)) | flip (s : S) | par (B : ZMod 2) (c : Bool)
/-- simple letters -/
inductive Pl (S : Type) (k : ℕ) | x | y | Z | I (j : ℕ) | P (s : S) (f : Bool) (w : Fin (k + 1)) | F (s : S)
  | H (B : ZMod 2) (c : Bool) (s : S) | R (B : ZMod 2) (c : Bool) (s : S)
inductive La (S : Type) (k : ℕ) | o | e | pl (a : Pl S k) | ht (a : Pl S k)
abbrev G (β L : ℕ) := ZMod 2 × ZMod β × ZMod L

structure Sys (S : Type) (k β L : ℕ) where
  δ : S → KI S k
  cod : Msg S k → ZMod L
  D : ℕ → Fin (k + 1)
  m : ℕ
  s0 : S
  X : Bool

def alive (h B : ZMod 2) (c : Bool) : Prop := if c then h = B else h ≠ B
instance (h B c) : Decidable (alive h B c) := by unfold alive; infer_instance

variable {S : Type} {k β L : ℕ} (σ : Sys S k β L)
instance : Nonempty (Msg S k) := ⟨.push 0⟩
noncomputable def Sys.dm (μ : ZMod L) : Msg S k := Function.invFun σ.cod μ

/-- next control letter, after reading the digit `r` -/
def Sys.nx (B : ZMod 2) (s : S) (f : Bool) (r : ℕ) : Pl S k :=
  if h : r < k + 1 then
    if r = 0 then match σ.δ s with
      | .inc i s' => if f then .F s' else .P s true i.succ
      | .dec _ nz z => .F (if f then nz else z)
      | .hlv c _ _ => .H B c s
      | .idle => .F s
    else match σ.δ s with
      | .dec i _ _ => if f = false ∧ r = i.val + 1 then .P s true 0 else .P s f ⟨r, h⟩
      | _ => .P s f ⟨r, h⟩
  else .Z
/-- state after a halving, depending on the parity -/
def Sys.br (s : S) (κ : ZMod 2) : S := match σ.δ s with
  | .hlv _ s0 s1 => if κ = 0 then s0 else s1
  | _ => s

noncomputable def Sys.wp (h : G β L) : Pl S k → List (Pl S k)
  | .x => if h.2.1.val = β - 1 then [.x] else []
  | .y => match σ.dm h.2.2 with
    | .push w => if w = 0 then [.y] else List.replicate β .y
    | .flip _ => [.x]
    | .par B c => if alive h.1 B c then [.y] else []
  | .Z => match σ.dm h.2.2 with
    | .push _ => [.Z]
    | .flip s => [.P s false 0, .Z]
    | .par B c => if alive h.1 B c then [.Z] else []
  | .I j => (if j = 0 then .F σ.s0 else .I (j - 1)) :: List.replicate (σ.D j).val .y
  | .P s f w => σ.nx h.1 s f h.2.1.val :: List.replicate w.val .y
  | .F _ => []
  | .H B c s => if alive h.1 B c then [.R B c s] else []
  | .R B _ s => [.F (σ.br s (h.1 - B))]
def Sys.lp : Pl S k → G β L
  | .x => (0, 1, 0)
  | .I j => (0, 0, σ.cod (.push (σ.D j)))
  | .P _ _ w => (0, 0, σ.cod (.push w))
  | .F s => (0, 0, σ.cod (.flip s))
  | .H B c _ => (0, 0, σ.cod (.par B c))
  | _ => 0
def eps : Pl S k → G β L | .H _ _ _ => (1, 0, 0) | _ => 0

def mir (V : List (Pl S k)) : List (La S k) := V.reverse.map .ht
def dbl (V : List (Pl S k)) : List (La S k) := V.map .pl ++ mir V
def C0 : List (La S k) := dbl [.I σ.m, .Z]
noncomputable def Sys.W (h : G β L) : La S k → List (La S k)
  | .o => if σ.X ∨ h.1 = 1 then C0 σ else []
  | .e => C0 σ
  | .pl a => (σ.wp h a).map .pl
  | .ht a => mir (σ.wp (h - σ.lp a) a)
def Sys.l : La S k → G β L
  | .o => 0 | .e => (1, 0, 0) | .pl a => σ.lp a | .ht a => - σ.lp a + eps a

abbrev Cf (S : Type) (k β L : ℕ) := List (La S k) × G β L
noncomputable def Sys.st : Cf S k β L → Option (Cf S k β L)
  | ([], _) => none
  | (a :: v, h) => some (v ++ σ.W h a, h + σ.l a)

/-! ### reading a word -/
noncomputable def em (h : G β L) : List (La S k) → List (La S k)
  | [] => []
  | a :: v => σ.W h a ++ em (h + σ.l a) v
def lw : List (La S k) → G β L
  | [] => 0
  | a :: v => σ.l a + lw v
theorem em_app (h) (u v : List (La S k)) : em σ h (u ++ v) = em σ h u ++ em σ (h + lw σ u) v := by
  induction u generalizing h with
  | nil => simp [em, lw]
  | cons a u ih => simp [em, lw, ih, add_assoc]
theorem lw_app (u v : List (La S k)) : lw σ (u ++ v) = lw σ u + lw σ v := by
  induction u with
  | nil => simp [lw]
  | cons a u ih => simp [lw, ih, add_assoc]
theorem run (v u : List (La S k)) (h) : Red σ.st (v ++ u, h) (u ++ em σ h v, h + lw σ v) := by
  induction v generalizing u h with
  | nil => simp only [em, lw, List.append_nil, List.nil_append, add_zero]; exact .refl
  | cons a v ih =>
    refine .head (b := (v ++ (u ++ σ.W h a), h + σ.l a)) (by simp [Sys.st]) ?_
    have := ih (u ++ σ.W h a) (h + σ.l a)
    simpa [em, lw, add_assoc] using this
/-- one pass -/
theorem pass {v : List (La S k)} (hv : v ≠ []) (h) : TransGen (fun a b => σ.st a = some b) (v, h) (em σ h v, h + lw σ v) := by
  cases v with
  | nil => exact absurd rfl hv
  | cons a v =>
    refine .head' (b := (v ++ σ.W h a, h + σ.l a)) rfl ?_
    have := run σ v (σ.W h a) (h + σ.l a)
    simpa [em, lw, add_assoc] using this

/-! ### one copy -/
noncomputable def ep (h : G β L) : List (Pl S k) → List (Pl S k)
  | [] => []
  | a :: v => σ.wp h a ++ ep (h + σ.lp a) v
def lq : List (Pl S k) → G β L
  | [] => 0
  | a :: v => σ.lp a + lq v
theorem ep_app (h) (u v : List (Pl S k)) : ep σ h (u ++ v) = ep σ h u ++ ep σ (h + lq σ u) v := by
  induction u generalizing h with
  | nil => simp [ep, lq]
  | cons a u ih => simp [ep, lq, ih, add_assoc]
theorem em_pl (h) (V : List (Pl S k)) : em σ h (V.map .pl) = (ep σ h V).map .pl := by
  induction V generalizing h with
  | nil => rfl
  | cons a V ih => simp [em, ep, ih, Sys.W, Sys.l]
theorem lw_pl (V : List (Pl S k)) : lw σ (V.map .pl) = lq σ V := by
  induction V with
  | nil => rfl
  | cons a V ih => simp [lw, lq, ih, Sys.l]
theorem mir_app (u v : List (Pl S k)) : mir (u ++ v) = mir v ++ mir u := by simp [mir]
theorem em_mir (V : List (Pl S k)) (hV : ∀ a ∈ V, eps (β := β) (L := L) a = 0) (h) :
    em σ (h + lq σ V) (mir V) = mir (ep σ h V) ∧ lw σ (mir V) = - lq σ V := by
  induction V generalizing h with
  | nil => simp [mir, em, ep, lw, lq]
  | cons a V ih =>
    obtain ⟨i1, i2⟩ := ih (fun b hb => hV b (by simp [hb])) (h + σ.lp a)
    have ha := hV a (by simp)
    rw [show a :: V = [a] ++ V from rfl, mir_app, lw_app, i2, em_app, i2]
    constructor
    · rw [show h + lq σ ([a] ++ V) = h + σ.lp a + lq σ V by simp [lq, add_assoc], i1, ep_app, mir_app]
      simp only [mir, ep, lq, em, List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil, List.append_nil, Sys.W, add_zero]
      congr 3
      abel_nf
    · simp only [mir, lw, lq, List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil, Sys.l, ha, List.cons_append]
      abel
/-- LEMMA OF CLOSED COPIES -/
theorem em_dbl (a : Pl S k) (V : List (Pl S k)) (hV : ∀ a ∈ V, eps (β := β) (L := L) a = 0) (h) :
    em σ h (dbl (a :: V)) = dbl (ep σ h (a :: V)) ∧ lw σ (dbl (a :: V)) = eps a := by
  obtain ⟨i1, i2⟩ := em_mir σ V hV (h + σ.lp a)
  have e : mir (a :: V) = mir V ++ [.ht a] := by simp [mir]
  constructor
  · rw [dbl, em_app, em_pl, lw_pl, e, em_app, i2, show h + lq σ (a :: V) = h + σ.lp a + lq σ V by simp [lq, add_assoc], i1]
    rw [show a :: V = [a] ++ V from rfl, ep_app, dbl, mir_app]
    simp only [ep, lq, em, List.append_nil, Sys.W, add_zero]
    congr 5
    abel_nf
  · rw [dbl, lw_app, lw_pl, e, lw_app, i2]
    simp only [lw, lq, Sys.l]
    abel

/-! ### the form V = x^a π y^b Z -/
def vf (a : ℕ) (π : Pl S k) (b : ℕ) : List (Pl S k) := List.replicate a .x ++ π :: (List.replicate b .y ++ [.Z])
def isH : Pl S k → Bool | .H _ _ _ => true | _ => false
theorem eps_zero {a : Pl S k} (h : isH a = false) : eps (β := β) (L := L) a = 0 := by cases a <;> first | rfl | cases h

theorem lq_x (a : ℕ) : lq σ (List.replicate a .x) = (0, (a : ZMod β), 0) := by
  induction a with
  | zero => simp only [List.replicate_zero, lq, Nat.cast_zero]; rfl
  | succ a ih => rw [List.replicate_succ, lq, ih]; simp [Sys.lp, add_comm]
theorem ep_x [NeZero β] (a : ℕ) (B : ZMod 2) (μ) : ep σ (B, 0, μ) (List.replicate a .x) = List.replicate (a / β) .x := by
  have hβ := NeZero.pos β
  induction a with
  | zero => simp [ep]
  | succ a ih =>
    rw [List.replicate_succ', ep_app, ih, lq_x]
    simp only [ep, Sys.wp, Prod.mk_add_mk, zero_add, ZMod.val_natCast, List.append_nil]
    rw [Nat.succ_div]
    have : β ∣ a + 1 ↔ a % β = β - 1 := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
      have := Nat.mod_lt a hβ
      rcases Nat.lt_or_ge 1 β with h1 | h1
      · rw [Nat.mod_eq_of_lt h1]
        constructor
        · intro h
          by_contra h2
          rw [Nat.mod_eq_of_lt (by omega)] at h; omega
        · intro h; rw [h, Nat.sub_add_cancel hβ, Nat.mod_self]
      · obtain rfl : β = 1 := by omega
        simp [Nat.mod_one]
    by_cases h : a % β = β - 1
    · simp [h, this.2 h, List.replicate_succ']
    · simp [h, mt this.1 h]
theorem ep_y (b n : ℕ) (c : Pl S k) (h) (e : σ.wp h .y = List.replicate n c) : ep σ h (List.replicate b .y) = List.replicate (n * b) c := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [List.replicate_succ, ep, e, show h + σ.lp .y = h from add_zero h, ih, List.replicate_append_replicate]
    congr 1; ring
theorem lq_y (b : ℕ) : lq σ (List.replicate b .y) = 0 := by
  induction b with
  | zero => rfl
  | succ b ih => rw [List.replicate_succ, lq, ih, add_zero]; rfl
theorem ep_vf [NeZero β] (a b : ℕ) (π : Pl S k) (B : ZMod 2) : ep σ (B, 0, 0) (vf a π b) =
    List.replicate (a / β) .x ++ (σ.wp (B, (a : ZMod β), 0) π ++ (ep σ ((B, (a : ZMod β), 0) + σ.lp π) (List.replicate b .y) ++
      σ.wp ((B, (a : ZMod β), 0) + σ.lp π) .Z)) := by
  rw [vf, ep_app, ep_x, lq_x, ep, ep_app, lq_y]
  simp [ep]

variable (hc : Function.Injective σ.cod) (h0 : σ.cod (.push 0) = 0)
include hc
theorem dm_cod (μ) : σ.dm (σ.cod μ) = μ := Function.leftInverse_invFun hc μ

def pw (β b : ℕ) (w : Fin (k + 1)) : ℕ := if w = 0 then b else β * b + w.val
/-- a pass where π sends "push w" -/
theorem ep_push [NeZero β] {a b : ℕ} {π π' : Pl S k} {w : Fin (k + 1)} {B : ZMod 2} (h1 : σ.lp π = (0, 0, σ.cod (.push w)))
    (h2 : σ.wp (B, (a : ZMod β), 0) π = π' :: List.replicate w.val .y) : ep σ (B, 0, 0) (vf a π b) = vf (a / β) π' (pw β b w) := by
  rw [ep_vf, h1, h2]
  have hd : σ.dm ((B, (a : ZMod β), (0 : ZMod L)) + (0, 0, σ.cod (.push w))).2.2 = .push w := by simp [dm_cod σ hc]
  have hZ : σ.wp ((B, (a : ZMod β), (0 : ZMod L)) + (0, 0, σ.cod (.push w))) .Z = [.Z] := by simp only [Sys.wp, hd]
  have hy : σ.wp ((B, (a : ZMod β), (0 : ZMod L)) + (0, 0, σ.cod (.push w))) .y = List.replicate (if w = 0 then 1 else β) .y := by
    simp only [Sys.wp, hd]; split <;> simp
  rw [ep_y σ b _ _ _ hy, hZ]
  simp only [vf, List.cons_append]
  congr 2
  rw [← List.append_assoc, List.replicate_append_replicate]
  congr 2
  unfold pw; split
  · next h => subst h; simp
  · ring
theorem ep_flip [NeZero β] (b : ℕ) (s : S) (B : ZMod 2) : ep σ (B, 0, 0) (vf 0 (.F s) b) = vf b (.P s false 0) 0 := by
  rw [ep_vf]
  have hd : σ.dm ((B, ((0 : ℕ) : ZMod β), (0 : ZMod L)) + σ.lp (.F s)).2.2 = .flip s := by simp [Sys.lp, dm_cod σ hc]
  have hZ : σ.wp ((B, ((0 : ℕ) : ZMod β), (0 : ZMod L)) + σ.lp (.F s)) .Z = [.P s false 0, .Z] := by simp only [Sys.wp, hd]
  have hy : σ.wp ((B, ((0 : ℕ) : ZMod β), (0 : ZMod L)) + σ.lp (.F s)) .y = List.replicate 1 .x := by simp only [Sys.wp, hd]; rfl
  rw [ep_y σ b _ _ _ hy, hZ]
  simp [vf, Sys.wp]
theorem ep_par [NeZero β] (b : ℕ) (s : S) (B B' : ZMod 2) (c : Bool) : ep σ (B', 0, 0) (vf 0 (.H B c s) b) =
    if alive B' B c then vf 0 (.R B c s) b else [] := by
  rw [ep_vf]
  have hd : σ.dm ((B', ((0 : ℕ) : ZMod β), (0 : ZMod L)) + σ.lp (.H B c s)).2.2 = .par B c := by simp [Sys.lp, dm_cod σ hc]
  have hZ : σ.wp ((B', ((0 : ℕ) : ZMod β), (0 : ZMod L)) + σ.lp (.H B c s)) .Z = if alive B' B c then [.Z] else [] := by
    simp only [Sys.wp, hd]; simp [Sys.lp]
  have hy : σ.wp ((B', ((0 : ℕ) : ZMod β), (0 : ZMod L)) + σ.lp (.H B c s)) .y = List.replicate (if alive B' B c then 1 else 0) .y := by
    simp only [Sys.wp, hd]; by_cases h : alive B' B c <;> simp [Sys.lp, h]
  rw [ep_y σ b _ _ _ hy, hZ]
  by_cases h : alive B' B c <;> simp [h, vf, Sys.wp]
include h0
theorem ep_R [NeZero β] (b : ℕ) (s : S) (B B' : ZMod 2) (c : Bool) : ep σ (B', 0, 0) (vf 0 (.R B c s) b) = vf 0 (.F (σ.br s (B' - B))) b := by
  have := ep_push σ hc (a := 0) (b := b) (π := .R B c s) (π' := .F (σ.br s (B' - B))) (w := 0) (B := B') (by rw [h0]; rfl) (by simp [Sys.wp])
  simpa [pw] using this
omit hc h0

/-! ### K copies -/
def cp (K : ℕ) (V : List (Pl S k)) : List (La S k) := (List.replicate K (dbl V)).flatten
theorem cp_succ (K : ℕ) (V : List (Pl S k)) : cp (K + 1) V = dbl V ++ cp K V := by simp [cp, List.replicate_succ]
theorem vf_split (a : ℕ) {π : Pl S k} (h : isH π = false) (b : ℕ) : ∃ c V, vf a π b = c :: V ∧ isH c = false ∧ ∀ d ∈ V, isH d = false := by
  have all : ∀ d ∈ vf a π b, isH d = false := by
    intro d hd
    simp only [vf, List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hd
    rcases hd with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ | rfl <;> first | rfl | exact h
  cases h' : vf a π b with
  | nil => simp [vf] at h'
  | cons c V => rw [h'] at all; exact ⟨c, V, rfl, all c (by simp), fun d hd => all d (by simp [hd])⟩
theorem dbl_ne (a) (π : Pl S k) (b) : dbl (vf a π b) ≠ [] := by simp [dbl, vf]

abbrev Tr (a b : Cf S k β L) := TransGen (fun a b => σ.st a = some b) a b
/-- one pass over K copies, without halving -/
theorem pass_cp {a b : ℕ} {π : Pl S k} (hπ : isH π = false) {K : ℕ} (hK : 1 ≤ K) (h : G β L) :
    Tr σ (cp K (vf a π b), h) (cp K (ep σ h (vf a π b)), h) := by
  obtain ⟨c, V, e, h1, h2⟩ := vf_split a hπ b
  obtain ⟨e1, e2⟩ := em_dbl σ c V (fun d hd => eps_zero (h2 d hd)) h
  rw [eps_zero h1] at e2
  have : ∀ K, em σ h (cp K (vf a π b)) = cp K (ep σ h (vf a π b)) ∧ lw σ (cp K (vf a π b)) = 0 := by
    intro K
    induction K with
    | zero => simp [cp, em, lw]
    | succ K ih => rw [cp_succ, cp_succ, em_app, lw_app, e, e1, e2, add_zero, ← e, ih.1, ih.2]; simp
  have p := pass σ (v := cp K (vf a π b)) (by
    obtain ⟨K, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
    rw [cp_succ]; simp [dbl_ne]) h
  rwa [(this K).1, (this K).2, add_zero] at p

theorem two_ne : ∀ B : ZMod 2, B + 1 ≠ B := by decide
theorem two_two : ∀ B : ZMod 2, B + 1 + 1 = B := by decide
include hc
/-- the halving pass -/
theorem pass_H [NeZero β] (b : ℕ) (s : S) (B : ZMod 2) (c : Bool) {K : ℕ} (hK : 1 ≤ K) :
    Tr σ (cp K (vf 0 (.H B c s) b), (B, 0, 0)) (cp (if c then (K + 1) / 2 else K / 2) (vf 0 (.R B c s) b), (B + (K : ZMod 2), 0, 0)) := by
  have one : ∀ B', em σ (B', 0, 0) (dbl (vf 0 (.H B c s) b)) = dbl (if alive B' B c then vf 0 (.R B c s) b else []) ∧
      lw σ (dbl (vf 0 (.H B c s) b)) = (1, 0, 0) := by
    intro B'
    have := em_dbl σ (.H B c s) (List.replicate b .y ++ [.Z]) (by
      intro d hd; simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hd
      rcases hd with ⟨_, rfl⟩ | rfl <;> rfl) (B', 0, 0)
    rw [show Pl.H B c s :: (List.replicate b .y ++ [.Z]) = vf 0 (.H B c s) b by simp [vf], ep_par σ hc] at this
    exact this
  have d0 : dbl ([] : List (Pl S k)) = [] := rfl
  have two : ∀ K, (em σ (B, 0, 0) (cp K (vf 0 (.H B c s) b)) = cp (if c then (K + 1) / 2 else K / 2) (vf 0 (.R B c s) b) ∧
      em σ (B + 1, 0, 0) (cp K (vf 0 (.H B c s) b)) = cp (if c then K / 2 else (K + 1) / 2) (vf 0 (.R B c s) b)) ∧
      lw σ (cp K (vf 0 (.H B c s) b)) = ((K : ZMod 2), 0, 0) := by
    intro K
    induction K with
    | zero => simp [cp, em, lw]; rfl
    | succ K ih =>
      obtain ⟨⟨i1, i2⟩, i3⟩ := ih
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [cp_succ, em_app, (one B).1, (one B).2]
        simp only [Prod.mk_add_mk, add_zero]
        rw [i2]
        cases c
        · simp [alive, d0]
        · simp only [alive, ite_true]; rw [← cp_succ]; congr 1; omega
      · rw [cp_succ, em_app, (one _).1, (one B).2]
        simp only [Prod.mk_add_mk, add_zero, two_two]
        rw [i1]
        cases c
        · simp only [alive, Bool.false_eq_true, ite_false, ne_eq, two_ne, not_false_eq_true, ite_true]; rw [← cp_succ]; congr 1; omega
        · simp [alive, d0, two_ne]
      · rw [cp_succ, lw_app, (one B).2, i3]; simp [add_comm]
  have p := pass σ (v := cp K (vf 0 (.H B c s) b)) (by
    obtain ⟨K, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
    rw [cp_succ]; simp [dbl_ne]) (B, 0, 0)
  rw [(two K).1.1, (two K).2] at p
  simpa using p
end M22x18.Cop
