import IntermediateMachine.A3.Texts
import IntermediateMachine.Statement
/-! # The set `A₃` has intermediate degree
`Univ` for the S/K machine, then the theorem, without hypothesis. The definitions to read are in `Rows.lean`, `Machine.lean` and
`IntermediateMachine/Statement.lean`. The theorem is about the set, not about the lambda term of the leaderboard. -/
namespace A3
open PoC StateTransition Relation Turing.ToPartrec

theorem haltsWithin_dom (s : State) : (∃ t, HaltsWithin s t) ↔ (eval nu s).Dom := by
  constructor
  · rintro ⟨t, h⟩
    induction h with
    | @halt s t h => exact Part.dom_iff_mem.2 ⟨s, mem_eval.2 ⟨.refl, by simp [nu, h]⟩⟩
    | @more s d s' t h _ ih =>
      have : Reaches nu s s' := .single (by simp [nu, h])
      rw [reaches_eval this]; exact ih
  · intro h
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.1 h
    obtain ⟨h1, h2⟩ := mem_eval.1 hb
    clear hb h
    induction h1 using ReflTransGen.head_induction_on with
    | refl => exact ⟨0, .halt (by simpa [nu] using h2)⟩
    | head h _ ih =>
      obtain ⟨t, ht⟩ := ih
      simp only [nu, Option.mem_def, Option.map_eq_some_iff] at h
      obtain ⟨⟨d, s'⟩, h, rfl⟩ := h
      exact ⟨d + t, .more h ht⟩

/-- every c.e. predicate is the domain of a code on the list `[j, y]` -/
theorem code_re {W : ℕ × ℕ → Prop} (hW : REPred W) : ∃ c : Code, ∀ y j, (c.eval [j, y]).Dom ↔ W (y, j) := by
  have h : Partrec₂ fun j y : ℕ => (Part.assert (W (y, j)) fun _ => Part.some ()).map fun _ => 0 :=
    (Partrec.map (Partrec.comp hW (Computable.snd.pair Computable.fst)) (Computable.const 0).to₂)
  obtain ⟨c, hc⟩ := Code.exists_code (Nat.Partrec'.part_iff₂.2 h)
  refine ⟨c, fun y j => ?_⟩
  have := hc ⟨[j, y], rfl⟩
  simp only at this
  rw [this]
  simp [List.Vector.head, List.Vector.tail, Part.assert]

/-- the program: on `s_j`, it runs the code `c` on `[j, y]` -/
def prog (c : Code) (y : ℕ) : Tm := MA (cmp c) ⬝ bin y

theorem prog_run (c : Code) (y j : ℕ) {N} (hN : RepS j N) :
    (eval nu (prog c y, [N])).Dom ↔ (c.eval [j, y]).Dom := by
  have key : ∃ L, RepL [j, y] L ∧ R (prog c y, [N]) (cmp c, [.K ⬝ .K, L]) := by
    refine ⟨?L, ?h, ?r⟩
    case r => unfold prog MA; sk
    refine repL_cons (N := ?N1) (V := ?V1) ?e1 ?f1 ?g1
    case e1 => intro s; sk
    · exact rep_conv j hN .rfl fun s => by sk
    · refine repL_cons (N := ?N2) (V := ?V2) ?e2 ?f2 ?g2
      case e2 => intro s; sk
      · exact (rep_bin y).le fun s => by sk
      · exact repL_nil.le fun s => by sk
  obtain ⟨L, h1, h2⟩ := key
  rw [reaches_eval h2, cmp_dom c h1]

theorem noNum_cmp (c : Code) : NoNum (cmp c) := by
  induction c <;> simp_all [cmp, cZ, cS, cT, cC, cP, cA, cF, TH, SC, CN, I, NoNum]
theorem noNum_prog (c : Code) (y : ℕ) : NoNum (prog c y) :=
  ⟨by have := noNum_cmp c; simp_all [MA, GA, CN, I, NoNum], noNum_bin y⟩

/-- the two programs: `w true` gives itself the argument `I = s_0` -/
def w (c : Code) (b : Bool) (y : ℕ) : Tm := if b then prog c y ⬝ I else prog c y

theorem universal : Rows.Univ mach := by
  intro W hW
  obtain ⟨c, hc⟩ := code_re hW
  refine ⟨fun b y => put 1 (w c b y), lb (MA (cmp c)) + lb I + 2 + (lb E0 + lb E1 + 1) + 2, ?_, fun b y => one_le_put _,
    ?_, ?_, ?_⟩
  · rintro (_ | _)
    · exact put_bin_prim (Primrec.const (put 3 (MA (cmp c))))
    · exact put_const_prim I (put_bin_prim (Primrec.const (put 7 (MA (cmp c)))))
  · intro b y
    have h1 : lg (put 1 (w c b y)) = lb (w c b y) := by simpa using lg_put (w c b y) 0 0 (by norm_num)
    have h2 : y < 2 ^ (lg y + 1) := by
      rcases Nat.eq_zero_or_pos y with rfl | h
      · positivity
      · exact (lg_spec h).2
    have h3 := lb_bin _ y h2
    have h4 : lb (w c b y) ≤ lb (MA (cmp c)) + lb (bin y) + 1 + lb I + 1 := by
      unfold w prog; split <;> simp only [lb] <;> omega
    rw [h1]
    refine h4.trans ?_
    generalize lb (MA (cmp c)) = a at *
    generalize lb E0 + lb E1 + 1 = e at *
    generalize lb I = i at *
    nlinarith [Nat.zero_le (a * lg y), Nat.zero_le (i * lg y), Nat.zero_le (lg y)]
  · intro y r r' hr
    simp only [mach, decide_eq_true_eq]
    rw [read_text (t := w c true y) ⟨noNum_prog c y, by simp [I, NoNum]⟩ hr, haltsWithin_dom, ← hc y 0,
      ← prog_run c y 0 repS_I]
    have : R (w c true y, []) (prog c y, [I]) := by unfold w; simp only [ite_true]; exact r_app r_refl
    rw [reaches_eval this]
  · intro y j
    simp only [mach, decide_eq_true_eq]
    have := read_text (t := w c false y) (noNum_prog c y) (r := 0) (r' := 0) (by norm_num)
    simp only [pow_zero, mul_one, add_zero] at this
    rw [this, haltsWithin_dom, ← hc y j, ← prog_run c y j (repS_num j)]
    rfl

/-- `A₃` is c.e., not computable, and does not compute the halting problem `K`. -/
theorem A₃_intermediate : IntermediateMachine.Intermediate A₃ :=
  Rows.degree ok universal
end A3
