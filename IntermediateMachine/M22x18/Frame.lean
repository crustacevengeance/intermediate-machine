import IntermediateMachine.M22x18.Table
import IntermediateMachine.M22x18.SetA
import IntermediateMachine.Machine.Assembly
import IntermediateMachine.Degree.ManyOne
import IntermediateMachine.Main
/-! THE FRAME: the halting problem of the 22 x 18 table is intermediate, GIVEN three named lemmas (`Suit`, `Trie`, `DegreA`).
The rest is proved here. The three lemmas are proved in `Lemma1`, `Lemma2` and `Main`. -/
namespace M22x18
open IntermediateMachine Mach

/-- general canonical start: ruler `ρ` (nearest to the edge first, `true` = mark), edge E, field 0^(k+1), `J` cells h,
and `p`, `p'` superfluous written blanks. State O on the first 0. -/
def depart (ρ : List Bool) (k J p p' : ℕ) : Cfg 22 17 :=
  (9, 11 :: (ρ.map (fun x => bif x then 9 else 6) ++ List.replicate p 0), 1,
    List.replicate k 1 ++ (List.replicate J 12 ++ List.replicate p' 0))

/-- LEMMA 1 (the table follows the definition): from a canonical start, it halts iff (n, m) ∈ A, m = distance to the mark -/
def Suit : Prop := ∀ ρ k J p p', true ∈ ρ → (Halts M (depart ρ k J p p') ↔ A (k + 1, ρ.findIdx id))

/-- infinite walk: state I on a blank, nothing to the left -/
def Marche (c : Cfg 22 17) : Prop := c.1 = 15 ∧ c.2.2.1 = 0 ∧ ∀ x ∈ c.2.1, x = 0

/-- LEMMA 2 (every configuration is sorted): it halts, loops, walks for ever, or becomes a canonical start -/
def Trie : Prop := ∀ c, ∃ m, step M (it M m c) = none ∨ (∃ j < m, it M j c = it M m c) ∨ Marche (it M m c) ∨
  ∃ ρ k J p p', true ∈ ρ ∧ it M m c = depart ρ k J p p'

def ASet : Set ℕ := {x | A x.unpair}

/-- LEMMA 3 (degrees) -/
def DegreA : Prop := REPred (· ∈ ASet) ∧ ¬ ComputablePred (· ∈ ASet) ∧
  TuringReducible (chi ASet) (chi K) ∧ ¬ TuringReducible (chi K) (chi ASet)

theorem not_A_one (m : ℕ) : ¬ A (1, m) := fun h => by have := h.1; simp at this

theorem it_add (m n : ℕ) (c : Cfg 22 17) : it M (m + n) c = it M m (it M n c) := Function.iterate_add_apply _ m n c

theorem halts_it {n : ℕ} {c : Cfg 22 17} (h : HaltsIn (step M) n c) : ∀ N, n ≤ N → step M (it M N c) = none := by
  induction h with
  | @stop c e =>
    intro N _
    have h0 : (fun c => (step M c).getD c) c = c := by show (step M c).getD c = c; rw [e]; rfl
    have : it M N c = c := Function.iterate_fixed (f := fun c => (step M c).getD c) h0 N
    rw [this]; exact e
  | next e _ ih =>
    intro N hN
    obtain ⟨N, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    have := ih N (by omega)
    rw [it_add N 1]
    simpa [it, e] using this

theorem boucle {c : Cfg 22 17} {j m : ℕ} (hj : j < m) (e : it M j c = it M m c) (hs : step M (it M m c) ≠ none) :
    ¬ Halts M c := by
  rintro ⟨n, h⟩
  have per : ∀ k, it M (k * (m - j) + m) c = it M m c := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e1 : (k + 1) * (m - j) + m = (k * (m - j) + (m - j)) + m := by rw [Nat.succ_mul]
      have e2 : k * (m - j) + (m - j) + j = k * (m - j) + m := by omega
      rw [e1, it_add, ← e, ← it_add, e2, ih, e]
  apply hs
  rw [← per n]
  exact halts_it h _ (by have : n * 1 ≤ n * (m - j) := Nat.mul_le_mul_left _ (by omega); omega)

theorem marche {c : Cfg 22 17} (h : Marche c) : ¬ Halts M c := by
  rintro ⟨n, hn⟩
  induction hn with
  | @stop c e =>
    obtain ⟨q, L, s, R⟩ := c
    obtain ⟨h1, h2, _⟩ := h
    simp only at h1 h2
    subst h1 h2
    revert e
    show ¬ (some _ = none)
    simp
  | @next n c d e _ ih =>
    apply ih
    obtain ⟨q, L, s, R⟩ := c
    obtain ⟨h1, h2, h3⟩ := h
    simp only at h1 h2 h3
    subst h1 h2
    have e' : some ((15 : Fin 22), L.tail, L.headD 0, (0 : Fin 18) :: R) = some d := e
    obtain rfl := Option.some.inj e'
    refine ⟨rfl, ?_, fun x hx => h3 x (List.mem_of_mem_tail hx)⟩
    cases L with
    | nil => rfl
    | cons a L => exact h3 a (by simp)

/-! ### the two reductions -/
theorem A_le (h1 : Suit) : (· ∈ ASet) ≤₀ Halts M := by
  let g : ℕ → Cfg 22 17 := fun x => depart (List.replicate x.unpair.2 false ++ [true]) (x.unpair.1 - 1) 0 0 0
  have rep : ∀ s : Fin 18, Primrec fun m : ℕ => List.replicate m s := fun s =>
    (Primrec.list_map Primrec.list_range (Primrec.const s).to₂).of_eq fun m => by simp
  have hg : Primrec g := by
    have e : ∀ x, g x = (9, 11 :: (List.replicate x.unpair.2 6 ++ [9]), 1, List.replicate (x.unpair.1 - 1) 1) := by
      intro x; simp [g, depart]
    refine Primrec.of_eq ?_ fun x => (e x).symm
    exact (Primrec.const _).pair ((Primrec.list_cons.comp (Primrec.const _) (Primrec.list_append.comp
      ((rep 6).comp (Primrec.snd.comp Primrec.unpair)) (Primrec.const _))).pair ((Primrec.const _).pair
      ((rep 1).comp (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 1)))))
  refine ⟨g, hg.to_comp, fun x => ?_⟩
  have hd : (List.replicate x.unpair.2 false ++ [true]).findIdx id = x.unpair.2 := by
    generalize x.unpair.2 = m
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ, List.cons_append, List.findIdx_cons, ih]; rfl
  rw [h1 _ _ _ _ _ (by simp), hd]
  show A (x.unpair.1, x.unpair.2) ↔ _
  rcases Nat.eq_zero_or_pos x.unpair.1 with h | h
  · rw [h]; exact ⟨fun a => by have := a.1; simp at this, fun a => by have := a.1; simp at this⟩
  · rw [Nat.sub_add_cancel h]

/-- witness of a search: (m, j, ρ, (k, J, p, p')) -/
abbrev Tem := ℕ × ℕ × List Bool × (ℕ × ℕ × ℕ × ℕ)

def dt (n : ℕ) : Tem := ((Encodable.decode n : Option Tem)).getD (0, 0, [], 0, 0, 0, 0)

instance (c : Cfg 22 17) : Decidable (Marche c) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

set_option maxHeartbeats 2000000 in
theorem halts_le (h1 : Suit) (h2 : Trie) {x0 x1 : ℕ} (hx0 : x0 ∉ ASet) (hx1 : x1 ∈ ASet) : Halts M ≤₀ (· ∈ ASet) := by
  have pit : Primrec fun z : Cfg 22 17 × ℕ => it M z.2 z.1 :=
    Primrec.nat_iterate Primrec.snd Primrec.fst ((Primrec.option_getD.comp ((step_prim M).comp Primrec.snd) Primrec.snd).to₂)
  have rep : ∀ s : Fin 18, Primrec fun m : ℕ => List.replicate m s := fun s =>
    (Primrec.list_map Primrec.list_range (Primrec.const s).to₂).of_eq fun m => by simp
  have pd : Primrec fun e : Tem => depart e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2 := by
    have a3 : Primrec fun e : Tem => e.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have a4 : Primrec fun e : Tem => e.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have a5 : Primrec fun e : Tem => e.2.2.2.2 := Primrec.snd.comp a4
    have a6 : Primrec fun e : Tem => e.2.2.2.2.2 := Primrec.snd.comp a5
    exact (Primrec.const _).pair ((Primrec.list_cons.comp (Primrec.const _) (Primrec.list_append.comp
      (Primrec.list_map a3 (Primrec.cond Primrec.snd (Primrec.const _) (Primrec.const _)).to₂)
      ((rep 0).comp (Primrec.fst.comp a6)))).pair ((Primrec.const _).pair
      (Primrec.list_append.comp ((rep 1).comp (Primrec.fst.comp a4))
        (Primrec.list_append.comp ((rep 12).comp (Primrec.fst.comp a5)) ((rep 0).comp (Primrec.snd.comp a6))))))
  let fin : Cfg 22 17 × Tem → Bool := fun z => !(step M (it M z.2.1 z.1)).isSome
  let can : Cfg 22 17 × Tem → Bool := fun z => z.2.2.2.1.any id &&
    decide (it M z.2.1 z.1 = depart z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2.1 z.2.2.2.2.2.2.2)
  let bou : Cfg 22 17 × Tem → Bool := fun z => decide (z.2.2.1 < z.2.1) && decide (it M z.2.2.1 z.1 = it M z.2.1 z.1)
  let mar : Cfg 22 17 × Tem → Bool := fun z => (decide ((it M z.2.1 z.1).1 = 15) && decide ((it M z.2.1 z.1).2.2.1 = 0)) &&
    !((it M z.2.1 z.1).2.1.any fun x => !decide (x = 0))
  let stp : Cfg 22 17 × Tem → Bool := fun z => (fin z || bou z) || (mar z || can z)
  let ans : Cfg 22 17 × Tem → ℕ := fun z => bif fin z then x1 else bif bou z || mar z then x0 else
    Nat.pair (z.2.2.2.2.1 + 1) (z.2.2.2.1.findIdx id)
  have b1 : Primrec fun z : Cfg 22 17 × Tem => it M z.2.1 z.1 := pit.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))
  have b2 : Primrec fun z : Cfg 22 17 × Tem => it M z.2.2.1 z.1 :=
    pit.comp (Primrec.fst.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have b3 : Primrec fun z : Cfg 22 17 × Tem => z.2.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have pfin : Primrec fin := Primrec.not.comp (Primrec.option_isSome.comp ((step_prim M).comp b1))
  have pcan : Primrec can := Primrec.and.comp (Primrec.list_any b3 Primrec.snd.to₂) (Primrec.eq.decide.comp b1 (pd.comp Primrec.snd))
  have pbou : Primrec bou := Primrec.and.comp
    (Primrec.nat_lt.decide.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.fst.comp Primrec.snd))
    (Primrec.eq.decide.comp b2 b1)
  have pmar : Primrec mar := Primrec.and.comp (Primrec.and.comp
      (Primrec.eq.decide.comp (Primrec.fst.comp b1) (Primrec.const _))
      (Primrec.eq.decide.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp b1))) (Primrec.const _)))
    (Primrec.not.comp (Primrec.list_any (Primrec.fst.comp (Primrec.snd.comp b1))
      ((Primrec.dom_finite fun x : Fin 18 => !decide (x = 0)).comp Primrec.snd).to₂))
  have pstp : Primrec stp := Primrec.or.comp (Primrec.or.comp pfin pbou) (Primrec.or.comp pmar pcan)
  have pans : Primrec ans := Primrec.cond pfin (Primrec.const _) (Primrec.cond (Primrec.or.comp pbou pmar) (Primrec.const _)
    (Primrec₂.natPair.comp
      (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
      (Primrec.list_findIdx b3 Primrec.snd.to₂)))
  have hmar : ∀ z, mar z = true → Marche (it M z.2.1 z.1) := by
    intro z h
    simp only [mar, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false] at h
    exact ⟨h.1.1, h.1.2, fun x hx => by simpa using h.2 x hx⟩
  have hred : ∀ n c, Halts M (it M n c) ↔ Halts M c := fun n c => (Hal.iff_red (it_red M n c)).symm
  have good : ∀ z, stp z = true → (Halts M z.1 ↔ ans z ∈ ASet) := by
    intro z hz
    cases hf : fin z with
    | true =>
      have e : step M (it M z.2.1 z.1) = none := by simpa [fin] using hf
      have : ans z = x1 := by simp only [ans, hf, Bool.cond_true]
      rw [this]
      exact ⟨fun _ => hx1, fun _ => (hred z.2.1 z.1).1 ⟨0, .stop e⟩⟩
    | false =>
      have e : step M (it M z.2.1 z.1) ≠ none := by intro e; simp [fin, e] at hf
      cases hb : bou z || mar z with
      | true =>
        have : ans z = x0 := by simp only [ans, hf, hb, Bool.cond_true, Bool.cond_false]
        rw [this]
        refine ⟨fun h => ?_, fun h => (hx0 h).elim⟩
        rcases Bool.or_eq_true _ _ ▸ hb with hb | hb
        · simp only [bou, Bool.and_eq_true, decide_eq_true_eq] at hb
          exact (boucle hb.1 hb.2 e h).elim
        · exact (marche (hmar z hb) ((hred _ _).2 h)).elim
      | false =>
        have : ans z = Nat.pair (z.2.2.2.2.1 + 1) (z.2.2.2.1.findIdx id) := by simp only [ans, hf, hb, Bool.cond_false]
        rw [this]
        obtain ⟨hb1, hb2⟩ := Bool.or_eq_false_iff.1 hb
        have hc : can z = true := by simpa [stp, hf, hb1, hb2] using hz
        simp only [can, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, id] at hc
        obtain ⟨⟨x, hx, rfl⟩, hc⟩ := hc
        rw [← hred z.2.1 z.1, hc, h1 _ _ _ _ _ hx]
        show _ ↔ A (Nat.unpair _)
        rw [Nat.unpair_pair]
  have ex : ∀ c, ∃ n, stp (c, dt n) = true := by
    intro c
    suffices h : ∃ e : Tem, stp (c, e) = true by
      obtain ⟨e, he⟩ := h
      exact ⟨Encodable.encode e, by rw [show dt (Encodable.encode e) = e by simp [dt]]; exact he⟩
    obtain ⟨m, h | ⟨j, hj, h⟩ | h | ⟨ρ, k, J, p, p', hρ, h⟩⟩ := h2 c
    · exact ⟨(m, 0, [], 0, 0, 0, 0), by simp [stp, fin, h]⟩
    · exact ⟨(m, j, [], 0, 0, 0, 0), by simp [stp, bou, hj, h]⟩
    · refine ⟨(m, 0, [], 0, 0, 0, 0), ?_⟩
      have : mar (c, (m, 0, [], 0, 0, 0, 0)) = true := by
        simp only [mar, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false]
        exact ⟨⟨h.1, h.2.1⟩, fun x hx => by simpa using h.2.2 x hx⟩
      simp only [stp, this, Bool.true_or, Bool.or_true]
    · refine ⟨(m, 0, ρ, k, J, p, p'), ?_⟩
      have : can (c, (m, 0, ρ, k, J, p, p')) = true := by
        simp only [can, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, id]
        exact ⟨⟨true, hρ, rfl⟩, h⟩
      simp only [stp, this, Bool.or_true]
  have pz : Primrec fun z : Cfg 22 17 × ℕ => (z.1, dt z.2) :=
    Primrec.fst.pair ((Primrec.option_getD.comp Primrec.decode (Primrec.const _)).comp Primrec.snd)
  refine ⟨fun c => ans (c, dt (Nat.find (ex c))), ?_, fun c => good _ (Nat.find_spec (ex c))⟩
  have p1 : Partrec fun c : Cfg 22 17 => Nat.rfind fun m => Part.some (stp (c, dt m)) :=
    Partrec.rfind ((pstp.comp pz).to_comp.partrec.to₂)
  have p2 : Computable fun z : Cfg 22 17 × ℕ => ans (z.1, dt z.2) := (pans.comp pz).to_comp
  refine (p1.map p2.to₂).of_eq_tot fun c => ?_
  refine Part.mem_map_iff _ |>.2 ⟨Nat.find (ex c), ?_, rfl⟩
  refine Nat.mem_rfind.2 ⟨?_, fun {m} hm => ?_⟩
  · rw [Nat.find_spec (ex c)]; exact Part.mem_some _
  · have := Nat.find_min (ex c) hm
    rw [Bool.not_eq_true] at this
    rw [this]; exact Part.mem_some _

/-- THEOREM (conditional): if the three lemmas hold, the halting problem of the 22 x 18 table has intermediate degree. -/
theorem table_intermediaire (h1 : Suit) (h2 : Trie) (h3 : DegreA) :
    REPred (· ∈ HaltSet M) ∧ ¬ ComputablePred (· ∈ HaltSet M) ∧
    TuringReducible (chi (HaltSet M)) (chi K) ∧ ¬ TuringReducible (chi K) (chi (HaltSet M)) := by
  obtain ⟨hre, hnc, hAK, hKA⟩ := h3
  have e1 : ∃ x, x ∈ ASet := by
    by_contra h
    push Not at h
    exact hnc ((ComputablePred.computable_iff.2 ⟨fun _ => false, Computable.const _, by funext x; simp [h x]⟩))
  have e0 : ∃ x, ¬ x ∈ ASet := by
    by_contra h
    push Not at h
    exact hnc ((ComputablePred.computable_iff.2 ⟨fun _ => true, Computable.const _, by funext x; simp [h x]⟩))
  obtain ⟨x1, hx1⟩ := e1
  obtain ⟨x0, hx0⟩ := e0
  have r1 : (· ∈ HaltSet M) ≤₀ (· ∈ ASet) := code_le (halts_le h1 h2 hx0 hx1) x0 hx0
  have r2 : (· ∈ ASet) ≤₀ (· ∈ HaltSet M) := le_code (A_le h1)
  refine ⟨?_, fun h => hnc (ComputablePred.computable_of_manyOneReducible r2 h),
    (ExplicitSet.turing_of_m r1).trans hAK, fun h => hKA (h.trans (ExplicitSet.turing_of_m r1))⟩
  obtain ⟨F, hF, hF'⟩ := r1
  have h : REPred fun x => F x ∈ ASet := Partrec.comp hre hF
  exact REPred.of_eq h fun x => (hF' x).symm
end M22x18
