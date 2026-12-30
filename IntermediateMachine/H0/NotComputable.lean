import IntermediateMachine.H0.Watchers
import IntermediateMachine.H0.Primrec
import IntermediateMachine.A3.Main
/-! The set is not computable. The program of the row counts the zeros of its tape, one out of 35, up to the first one;
so it computes from the tape a number `j` with `m < 35 (j + 1)`, and then runs any code on `[j, y]`. -/
namespace H0
open StateTransition Relation
open A3.Term (rowNumber bitsOf rowNumber_prim)
open Turing.ToPartrec (Code)

/-! ### Numbers in binary -/
def bin (y : ℕ) : Tm := if y = 0 then .K else dg (decide (y % 2 = 1)) ⬝ bin (y / 2)
decreasing_by omega
theorem bin_zero : bin 0 = .K := by rw [bin]; simp
theorem bin_pos {y : ℕ} (h : y ≠ 0) : bin y = dg (decide (y % 2 = 1)) ⬝ bin (y / 2) := by rw [bin]; simp [h]
theorem rep_bin (y : ℕ) : RepN y (bin y) := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    by_cases h : y = 0
    · subst h; rw [bin_zero]; exact repN_zero
    · rw [bin_pos h]
      have := rep_dg (decide (y % 2 = 1)) (ih (y / 2) (by omega))
      rwa [show 2 * (y / 2) + (decide (y % 2 = 1)).toNat = y by
        rcases Nat.mod_two_eq_zero_or_one y with e | e <;> simp [e] <;> omega] at this
theorem noR_bin (y : ℕ) : NoR (bin y) := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    by_cases h : y = 0
    · subst h; rw [bin_zero]; trivial
    · rw [bin_pos h]
      refine ⟨?_, ih _ (by omega)⟩
      cases decide (y % 2 = 1) <;> simp [dg, Do, Du, DL, SC, I, NoR]
theorem text_bin_prim : Primrec fun y => text (bin y) := by
  have h : Primrec₂ fun (_ : Unit) y => text (bin y) := by
    refine Primrec.nat_strong_rec _ (g := fun _ l => some (
      if l.length = 0 then text .K else
        (if l.length % 2 = 1 then true :: text Du else true :: text Do) ++ l.getD (l.length / 2) [])) ?_ ?_
    · have l : Primrec fun p : Unit × List (List Bool) => p.2 := Primrec.snd
      have n := Primrec.list_length.comp l
      have g := (Primrec.list_getD ([] : List Bool)).comp l (Primrec.nat_div.comp n (Primrec.const 2))
      exact (Primrec.option_some.comp (Primrec.ite (Primrec.eq.comp n (Primrec.const 0)) (Primrec.const _)
        (Primrec.list_append.comp (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp n (Primrec.const 2))
          (Primrec.const 1)) (Primrec.const _) (Primrec.const _)) g))).to₂
    · intro _ y
      simp only [List.length_map, List.length_range]
      by_cases h : y = 0
      · subst h; simp [bin_zero]
      · have g : ((List.range y).map fun y => text (bin y)).getD (y / 2) [] = text (bin (y / 2)) := by
          simp [List.getD, show y / 2 < y by omega]
        rw [g, ite_eq_right h, bin_pos h]
        by_cases e : y % 2 = 1 <;> simp [e, dg, text]
  exact h.comp (Primrec.const ()) Primrec.id

/-! ### The loop -/
def NLoop (C : Tm) (y j : ℕ) (s : State) : Prop :=
  ∃ r x Y n, s = (nA C, [r, x, Y, n]) ∧ T0 r .R ∧ T0 x (nA C) ∧ RepN y Y ∧ RepN j n

theorem n_start (C : Tm) {y Y} (hY : RepN y Y) : ∃ s, RT (nV C ⬝ Y, [.R]) 6 s ∧ NLoop C y 0 s := by
  refine ⟨(nA C, [?r, ?x, ?Y, ?n]), ?e, ?r, ?x, ?Y, ?n, rfl, ?a, ?b, ?c, ?d⟩
  case e => unfold nV; tk; exact .refl _
  case a => intro s; tk; exact .refl _
  case b => intro s; tk; exact .refl _
  case c => exact hY.le fun s => by skh
  case d => exact repN_zero.le fun s => by skh

theorem n_round {C y j s} (h : NLoop C y j s) : ∃ D P, RT s 22 (.R, [D, P]) ∧
    (∃ L, RepL [j, y] L ∧ RT (P, []) 2 (C, [.K ⬝ .K, L])) ∧ ∃ s', RT (D, []) 12 s' ∧ NLoop C y (j + 1) s' := by
  obtain ⟨r, x, Y, n, rfl, hr, hx, hY, hn⟩ := h
  refine ⟨?D, ?P, ?a, ⟨?L, ?b, ?c⟩, (nA C, [?r', ?x', ?Y', ?n']), ?e, ?r', ?x', ?Y', ?n', rfl, ?f, ?g, ?h, ?i⟩
  case a => unfold nA nG; tk; refine (hr _).zero ?_; exact .refl _
  case c => tk; exact .refl _
  case e => tk; refine (hx _).zero ?_; exact .refl _
  case f => intro s; tk; exact hr s
  case g => intro s; tk; exact hx s
  case h => exact hY.le fun s => by skh
  case i =>
    refine repN_succ (N := ?N0) ?h0 ?r0
    case h0 => intro s; skh
    exact hn.le fun s => by skh
  case b =>
    refine repL_cons (N := ?N1) (V := ?V1) ?e1 ?f1 ?g1
    case e1 => intro s; skh
    · exact hn.le fun s => by skh
    · refine repL_cons (N := ?N2) (V := ?V2) ?e2 ?f2 ?g2
      case e2 => intro s; skh
      · exact hY.le fun s => by skh
      · exact repL_nil.le fun s => by skh

theorem code_halts (c : Code) {v L} (hL : RepL v L) (k0 : ℕ) :
    (∃ k, k0 ≤ k ∧ Halts (cmp c, [.K ⬝ .K, L]) (List.replicate k true)) ↔ (c.eval v).Dom := by
  rw [← cmp_dom c hL]
  refine ⟨fun ⟨k, _, h⟩ => dom_of_halts h, fun h => ?_⟩
  obtain ⟨k, hk⟩ := rt_of_reaches (cmp_final c hL ((cmp_dom c hL).1 h))
  exact ⟨k + k0, by omega, (hk.halts _).2 ⟨by simp, halts_K _⟩⟩

theorem drop_tape (k m s : ℕ) : (List.replicate m false ++ List.replicate s true).drop k =
    List.replicate (m - k) false ++ List.replicate (s - (k - m)) true := by
  simp [List.drop_append]

theorem loop_halts (c : Code) (y : ℕ) : ∀ m j st, NLoop (cmp c) y j st →
    ((∃ s, Halts st (List.replicate m false ++ List.replicate s true)) ↔ (c.eval [j + (m + 12) / 35, y]).Dom) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro j st h
    obtain ⟨D, P, h1, ⟨L, h2, h3⟩, s', h4, h5⟩ := n_round h
    by_cases hm : m ≤ 22
    · rw [show (m + 12) / 35 = 0 by omega, Nat.add_zero, ← code_halts c h2 0]
      constructor
      · rintro ⟨s, h⟩
        rw [h1.halts, drop_tape, show m - 22 = 0 by omega, List.replicate_zero, List.nil_append,
          halts_read (s0 := (D, [])) (s1 := (P, [])) rfl] at h
        obtain ⟨_, b, w, e, h⟩ := h
        cases hs : s - (22 - m) with
        | zero => simp [hs] at e
        | succ q =>
          rw [hs, List.replicate_succ] at e
          cases e
          rw [Bool.cond_true, h3.halts, List.drop_replicate] at h
          exact ⟨_, Nat.zero_le _, h.2⟩
      · rintro ⟨k, _, h⟩
        refine ⟨(22 - m) + (k + 2 + 1), ?_⟩
        rw [h1.halts, drop_tape, show m - 22 = 0 by omega, Nat.add_sub_cancel_left]
        refine ⟨by simp; omega, .read (s0 := (D, [])) (s1 := (P, [])) rfl ?_⟩
        rw [Bool.cond_true, h3.halts, List.drop_replicate]
        exact ⟨by simp, h⟩
    · rw [show j + (m + 12) / 35 = j + 1 + (m - 35 + 12) / 35 by omega, ← ih (m - 35) (by omega) _ _ h5]
      have e : ∀ s, Halts st (List.replicate m false ++ List.replicate s true) ↔
          12 ≤ m - 23 + s ∧ Halts s' (List.replicate (m - 35) false ++ List.replicate (s - (12 - (m - 23))) true) := by
        intro s
        rw [h1.halts, drop_tape, show 22 - m = 0 by omega, Nat.sub_zero, show m - 22 = m - 23 + 1 by omega,
          List.replicate_succ, List.cons_append, halts_read (s0 := (D, [])) (s1 := (P, [])) rfl]
        simp only [List.cons.injEq]
        constructor
        · rintro ⟨_, _, _, ⟨rfl, rfl⟩, h⟩
          rw [Bool.cond_false, h4.halts, drop_tape, show m - 23 - 12 = m - 35 by omega] at h
          exact ⟨by simpa using h.1, h.2⟩
        · rintro ⟨h, h'⟩
          refine ⟨by simp; omega, _, _, ⟨rfl, rfl⟩, ?_⟩
          rw [Bool.cond_false, h4.halts, drop_tape, show m - 23 - 12 = m - 35 by omega]
          exact ⟨by simpa using h, h'⟩
      constructor
      · rintro ⟨s, h⟩; exact ⟨_, ((e s).1 h).2⟩
      · rintro ⟨s, h⟩
        exact ⟨s + (12 - (m - 23)), (e _).2 ⟨by omega, by rwa [Nat.add_sub_cancel]⟩⟩

/-- the row that runs the code `c` on `[j, y]` -/
def rowOf (c : Code) (y : ℕ) : List Bool := text (nV (cmp c) ⬝ bin y)
theorem rowOf_prim (c : Code) : Primrec (rowOf c) :=
  (Primrec.list_append.comp (Primrec.const (true :: text (nV (cmp c)))) text_bin_prim).of_eq fun y => by
    simp [rowOf, text]
theorem rowOf_halts (c : Code) (y m : ℕ) :
    (∃ s, E (tape (rowOf c y) m s)) ↔ (c.eval [(m - 6 + 12) / 35, y]).Dom := by
  have nr : NoR (nV (cmp c) ⬝ bin y) := by
    refine ⟨?_, noR_bin y⟩
    simp [nV, nA, nG, SC, CN, I, NoR, noR_cmp c]
  obtain ⟨st, h1, h2⟩ := n_start (cmp c) (rep_bin y)
  have := loop_halts c y (m - 6) 0 st h2
  rw [Nat.zero_add] at this
  rw [← this]
  have e : ∀ s, E (tape (rowOf c y) m s) ↔ 6 ≤ m + s ∧
      Halts st (List.replicate (m - 6) false ++ List.replicate (s - (6 - m)) true) := fun s => by
    unfold tape rowOf
    rw [E_text _ nr, h1.halts, drop_tape]; simp
  constructor
  · rintro ⟨s, h⟩; exact ⟨_, ((e s).1 h).2⟩
  · rintro ⟨s, h⟩; exact ⟨s + (6 - m), (e _).2 ⟨by omega, by rwa [Nat.add_sub_cancel]⟩⟩

theorem Dnum_not_computable : ¬ ComputablePred (· ∈ Dnum) := by
  intro hD
  obtain ⟨c, hc⟩ := A3.code_re A3.Rows.halts_re
  have hR : ComputablePred fun p : ℕ × ℕ => Nat.pair (rowNumber (rowOf c p.1)) ((p.2 + 1) * 35) ∉ Dnum := by
    have hf : Primrec fun p : ℕ × ℕ => Nat.pair (rowNumber (rowOf c p.1)) ((p.2 + 1) * 35) :=
      Primrec₂.natPair.comp (rowNumber_prim.comp ((rowOf_prim c).comp Primrec.fst))
        (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd) (Primrec.const 35))
    obtain ⟨d, h1, h2⟩ := ComputablePred.computable_iff.1 hD
    refine ComputablePred.computable_iff.2 ⟨fun p => !(d (Nat.pair (rowNumber (rowOf c p.1)) ((p.2 + 1) * 35))),
      Primrec.not.to_comp.comp (h1.comp hf.to_comp), funext fun p => propext ?_⟩
    have := iff_of_eq (congrFun h2 (Nat.pair (rowNumber (rowOf c p.1)) ((p.2 + 1) * 35)))
    exact (not_congr this).trans (by simp)
  obtain ⟨e, he⟩ := PoC.fixed hR.to_re
  set p := rowOf c e with hp
  have mem : ∀ n, Nat.pair (rowNumber p) n ∈ Dnum ↔ ∃ t, Chooses p t ∧ tried p t < n := by
    intro n
    show (bitsOf (Nat.pair (rowNumber p) n).unpair.1, (Nat.pair (rowNumber p) n).unpair.2) ∈ D ↔ _
    rw [Nat.unpair_pair, bitsOf_rowNumber]; rfl
  have key : ∀ m, (∃ s, E (tape p m s)) ↔ ¬ ∃ t, Chooses p t ∧ tried p t < ((m - 6 + 12) / 35 + 1) * 35 := by
    intro m
    rw [hp, rowOf_halts, hc, he, ← hp, mem]
  by_cases h : ∃ t, Chooses p t
  · obtain ⟨t, ht⟩ := h
    exact (key (tried p t)).1 ⟨_, ht.1⟩ ⟨t, ht, by omega⟩
  · exact h (chooses_of_total fun m => (key m).2 fun ⟨t, ht, _⟩ => h ⟨t, ht⟩)

/-- The set of the pairs `(p, n)`, coded by numbers, has intermediate degree. -/
theorem Dnum_intermediate : IntermediateMachine.Intermediate Dnum := by
  obtain ⟨code, c, W⟩ := watch_exists
  exact degree E_prim W Dnum_not_computable
end H0
