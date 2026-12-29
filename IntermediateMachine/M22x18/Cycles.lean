import IntermediateMachine.M22x18.Lemma2
import IntermediateMachine.M22x18.Degree
import IntermediateMachine.M22x18.Universality
import IntermediateMachine.M22x18.CyclesStatement
/-! CYCLES: for the same machine, the set of the finite configurations that lead to a cycle has degree `0'`.
The statement is in `CyclesStatement.lean`. -/
namespace M22x18
open D Relation IntermediateMachine Mach

namespace Cy
abbrev Rs' (c d : Cfg 22 17) := ReflTransGen (fun a b => step M a = some b) c d
theorem after_red {c d : Cfg 22 17} (h : Rs' c d) : ∃ m, after M m c = some d := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head e _ ih => obtain ⟨m, hm⟩ := ih; exact ⟨m + 1, by rw [after, e]; exact hm⟩
theorem after_add (m p : ℕ) (c : Cfg 22 17) : after M (m + p) c = (after M m c).bind (after M p) := by
  induction m generalizing c with
  | zero => simp [after]
  | succ m ih =>
    rw [Nat.succ_add_eq_add_succ, Nat.add_succ, after, after]
    cases step M c with
    | none => rfl
    | some d => exact ih d

/-- following a run on the real machine -/
theorem suit_path {d e : D} (h : d ⟶* e) (c : Cfg 22 17) (hc : view c = nf d) : ∃ c', Rs' c c' ∧ view c' = nf e := by
  induction h with
  | refl => exact ⟨c, .refl, hc⟩
  | @tail b e _ h ih =>
    obtain ⟨c1, r, hm⟩ := ih
    have v := view_step c1
    rw [hm, ds_nf, dc_ds h] at v
    cases hs : step M c1 with
    | none => rw [hs] at v; cases v
    | some c' => rw [hs] at v; exact ⟨c', r.tail hs, Option.some.inj v⟩

theorem pg_cycles {c : Cfg 22 17} {e : D} (h : view c = nf e) (hp : Pg e) : after M 2 c = some c := by
  obtain ⟨L, R, s, hs, rfl⟩ := hp
  obtain ⟨q, L', x, R'⟩ := c
  simp only [view, nf, hd_cons, List.tail_cons, push_ne (show (9 : Fin 18) ≠ 0 by decide), D.Rt.injEq] at h
  obtain ⟨rfl, _, h⟩ := h
  have hx : x = 9 := by have := congrArg hd h; simpa using this
  subst hx
  have h2 : strip R' = s :: R := by have := congrArg List.tail h; simpa using this
  cases R' with
  | nil => cases h2
  | cons y R' =>
    have hy : y = s := by have := congrArg hd h2; simpa using this
    subst hy
    rcases hs with rfl | rfl <;> rfl

theorem tous_mono {m n t t' : ℕ} (h : t ≤ t') (hT : Tous m n t') : Tous m n t :=
  fun y hy T d hr => hT y hy T d (PB.xRun_mono h hr)

/-- if the price reaches `m` and `n` never acts, the run ends in the trap -/
theorem vers_piege {n m t1 : ℕ} (hn : 1 ≤ n) (na : ∀ t, ¬ acts n t) (h1 : ¬ Tous m n t1)
    (ρ : List Bool) (t J : ℕ) (hρ : true ∈ ρ) (hm : ρ.findIdx id = m) (ht : t ≤ cap ρ) (hT : Tous m n t) (hJ : JO n t J) :
    ∃ e, Ovf ρ n (J + S t n) t ⟶* e ∧ Pg e := by
  have htt : t < t1 := by by_contra h; exact h1 (tous_mono (by omega) hT)
  obtain ⟨J', j, b, hb, g1, g2⟩ := pas_etape hn hρ ht hJ (na t)
  obtain ⟨o1, o2, o3⟩ := suiv_ok hρ ht
  rw [hm] at g1 g2
  by_cases h : Tous m n (suiv ρ t).2
  · obtain ⟨e, k1, k2, _⟩ := g1 h
    obtain ⟨e', k3, k4⟩ := vers_piege hn na h1 _ _ J' o1 (o2.trans hm) o3 h j
    exact ⟨e', one hb (k1.trans (k2.trans k3)), k4⟩
  · obtain ⟨e, k1, k2⟩ := g2 h
    exact ⟨e, one hb k1, k2⟩
termination_by (t1 - cap ρ, cap ρ - t)
decreasing_by
  unfold suiv
  split
  · exact Prod.Lex.right _ (by simp only; omega)
  · exact Prod.Lex.left _ _ (by simp only [cap_app]; omega)

/-- otherwise the run extends without bound -/
theorem sans_borne {n m : ℕ} (hn : 1 ≤ n) (na : ∀ t, ¬ acts n t) (hT : ∀ t, Tous m n t) (T : ℕ)
    (ρ : List Bool) (t J : ℕ) (hρ : true ∈ ρ) (hm : ρ.findIdx id = m) (ht : t ≤ cap ρ) (htT : t ≤ T) (hJ : JO n t J) :
    ∃ e T', T ≤ T' ∧ (Ovf ρ n (J + S t n) t ⟶* e) ∧ Large e T' := by
  obtain ⟨J', j, b, hb, g1, _⟩ := pas_etape hn hρ ht hJ (na t)
  obtain ⟨o1, o2, o3⟩ := suiv_ok hρ ht
  rw [hm] at g1
  obtain ⟨e, k1, k2, k3⟩ := g1 (hT _)
  by_cases h1 : T ≤ t ∧ Large e t
  · exact ⟨e, t, h1.1, one hb k1, h1.2⟩
  by_cases h2 : T ≤ (suiv ρ t).2 ∧ Large e (suiv ρ t).2
  · exact ⟨e, _, h2.1, one hb k1, h2.2⟩
  have le : (suiv ρ t).2 ≤ T := by
    unfold suiv at h2 k3 ⊢
    split at h2 <;> rename_i hc <;> simp only [hc, ite_true, ite_false] at k3 ⊢
    · by_contra hh
      rcases k3 with k | k
      · exact h1 ⟨by omega, k⟩
      · exact h2 ⟨by simp only; omega, k⟩
    · exact Nat.zero_le _
  obtain ⟨e', T', a1, a2, a3⟩ := sans_borne hn na hT T _ _ J' o1 (o2.trans hm) o3 le j
  exact ⟨e', T', a1, one hb (k1.trans (k2.trans a2)), a3⟩
termination_by (T + 2 - cap ρ, cap ρ - t)
decreasing_by
  unfold suiv
  split
  · exact Prod.Lex.right _ (by simp only; omega)
  · exact Prod.Lex.left _ _ (by simp only [cap_app]; omega)

/-- a run that leads to a cycle visits finitely many configurations -/
theorem borne {c : Cfg 22 17} (h : Cycles M c) (f : Cfg 22 17 → ℕ) : ∃ B, ∀ c', Rs' c c' → f c' ≤ B := by
  obtain ⟨m, p, d, hp, h1, h2⟩ := h
  have per : ∀ k, after M (m + p * k) c = some d := by
    intro k
    induction k with
    | zero => exact h1
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, after_add, ih]; exact h2
  let g : ℕ → ℕ := fun i => ((after M i c).map f).getD 0
  refine ⟨(Finset.range (m + p)).sup g, fun c' hc => ?_⟩
  obtain ⟨i, hi⟩ := after_red hc
  have key : ∃ i < m + p, after M i c = some c' := by
    by_cases hlt : i < m + p
    · exact ⟨i, hlt, hi⟩
    · refine ⟨m + (i - m) % p, by have := Nat.mod_lt (i - m) hp; omega, ?_⟩
      have e : i = (m + p * ((i - m) / p)) + (i - m) % p := by have := Nat.div_add_mod (i - m) p; omega
      rw [e, after_add, per] at hi
      rw [after_add, h1]; exact hi
  obtain ⟨i, hlt, hi⟩ := key
  have := Finset.le_sup (f := g) (Finset.mem_range.2 hlt)
  simpa [g, hi] using this

/-- the start (n, m) -/
def dep (n m : ℕ) : Cfg 22 17 := (9, 11 :: (List.replicate m 6 ++ [9]), 1, List.replicate (n - 1) 1)
theorem dep_eq (n m) : dep n m = depart (List.replicate m false ++ [true]) (n - 1) 0 0 0 := by simp [dep, depart]
theorem idx (m : ℕ) : (List.replicate m false ++ [true]).findIdx id = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, List.cons_append, List.findIdx_cons, ih]; rfl
theorem dep_view {n : ℕ} (hn : 1 ≤ n) (m : ℕ) : view (dep n m) = Ovf (List.replicate m false ++ [true]) n (0 + S 0 n) 0 := by
  have s : ∀ w : List (Fin 18), (∀ s ∈ w, s ≠ 0) → strip w = w := fun w h => by simpa using strip_app w h 0
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have e1 := s (11 :: (List.replicate m 6 ++ [9])) (by
    intro s hs; simp only [List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | ⟨_, rfl⟩ | rfl <;> decide)
  have e2 := s (1 :: List.replicate k 1) (by
    intro s hs; simp only [List.mem_cons, List.mem_replicate] at hs
    rcases hs with rfl | ⟨_, rfl⟩ <;> decide)
  simp only [view, dep, Nat.add_sub_cancel, e1, e2, Ovf, rul_zero, S_zero]
  simp [List.replicate_succ]

theorem tous_zero (m n) : Tous m n 0 := fun y _ T d h => by simp [xRun, haltsBy, runGo] at h

/-- if `n` never acts: (n, m) leads to a cycle iff some witness of row `n` halts after at least `m` rounds -/
theorem cyc_iff {n : ℕ} (hn : 1 ≤ n) (na : ∀ t, ¬ acts n t) (m : ℕ) : Cycles M (dep n m) ↔ ∃ t, ¬ Tous m n t := by
  have hρ : true ∈ List.replicate m false ++ [true] := by simp
  have j0 : JO n 0 0 := fun _ => ⟨by simp, by simp⟩
  have v := dep_view hn m
  have v' : view (dep n m) = nf (Ovf (List.replicate m false ++ [true]) n (0 + S 0 n) 0) := v
  constructor
  · intro h
    by_contra hT
    push Not at hT
    obtain ⟨B, hB⟩ := borne h fun c => (strip (c.2.2.1 :: c.2.2.2)).length
    obtain ⟨e, T', h1, h2, q, ρ, T, t', b, R, rfl, _, h3⟩ := sans_borne hn na hT (B + 1) _ 0 0 hρ (idx m) (Nat.zero_le _) (Nat.zero_le _) j0
    obtain ⟨c', r, hc⟩ := suit_path h2 _ v'
    have := hB c' r
    have e : strip (c'.2.2.1 :: c'.2.2.2) = push (hd (rul ρ T t')) (b :: R) := by
      simp only [view, nf, D.Rt.injEq] at hc; exact hc.2.2
    simp only [e] at this
    have l : ∀ s : Fin 18, (push s (b :: R)).length = R.length + 2 := by intro s; unfold push; split <;> simp_all
    rw [l] at this; omega
  · rintro ⟨t1, h1⟩
    obtain ⟨e, h2, h3⟩ := vers_piege hn na h1 _ 0 0 hρ (idx m) (Nat.zero_le _) (tous_zero m n) j0
    obtain ⟨c', r, hc⟩ := suit_path h2 _ v'
    obtain ⟨i, hi⟩ := after_red r
    exact ⟨i, 2, c', by omega, hi, pg_cycles hc h3⟩

/-! ### the cycle set is c.e. -/
theorem after_prim : Primrec fun z : Cfg 22 17 × ℕ => after M z.2 z.1 := by
  have h : ∀ n c, after M n c = (fun o : Option (Cfg 22 17) => o.bind (step M))^[n] (some c) := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih =>
      intro c
      rw [Nat.add_comm n 1, Nat.add_comm 1 n]
      rw [show after M (n + 1) c = (after M n c).bind (step M) by
        rw [after_add]; congr 1; funext d; simp [after], ih, Function.iterate_succ_apply']
  refine (Primrec.nat_iterate Primrec.snd (Primrec.option_some.comp Primrec.fst)
    (Primrec.option_bind Primrec.snd ((step_prim M).comp Primrec.snd).to₂).to₂).of_eq fun z => (h _ _).symm
theorem cycles_re : REPred (Cycles M) := by
  let f : Cfg 22 17 → ℕ → Bool := fun c z =>
    decide (0 < z.unpair.2) && ((after M z.unpair.1 c).isSome && decide (after M (z.unpair.1 + z.unpair.2) c = after M z.unpair.1 c))
  have u1 : Primrec fun z : Cfg 22 17 × ℕ => z.2.unpair.1 := Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have u2 : Primrec fun z : Cfg 22 17 × ℕ => z.2.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have a1 : Primrec fun z : Cfg 22 17 × ℕ => after M z.2.unpair.1 z.1 := after_prim.comp (Primrec.fst.pair u1)
  have a2 : Primrec fun z : Cfg 22 17 × ℕ => after M (z.2.unpair.1 + z.2.unpair.2) z.1 :=
    after_prim.comp (Primrec.fst.pair (Primrec.nat_add.comp u1 u2))
  have hf : Primrec₂ f := Primrec.and.comp (Primrec.nat_lt.decide.comp (Primrec.const 0) u2)
    (Primrec.and.comp (Primrec.option_isSome.comp a1) (Primrec.eq.decide.comp a2 a1))
  refine (PB.re_exists_bool hf.to_comp).of_eq fun c => ?_
  constructor
  · rintro ⟨z, hz⟩
    simp only [f, Bool.and_eq_true, decide_eq_true_eq] at hz
    obtain ⟨h1, h2, h3⟩ := hz
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 h2
    refine ⟨_, _, d, h1, hd, ?_⟩
    rw [after_add, hd] at h3; exact h3
  · rintro ⟨m, p, d, h1, h2, h3⟩
    refine ⟨Nat.pair m p, ?_⟩
    have : after M (m + p) c = some d := by rw [after_add, h2]; exact h3
    simp [f, h1, h2, this]
theorem cycleSet_re : REPred (· ∈ CycleSet M) := by
  have h : Partrec fun x : ℕ => ((Encodable.decode x : Option (Cfg 22 17)) : Part _).bind fun c => Part.assert (Cycles M c) fun _ => Part.some () :=
    (Computable.ofOption Computable.decode).bind (cycles_re.comp Computable.snd)
  refine h.dom_re.of_eq fun x => ?_
  show _ ↔ ∃ c, _ ∧ _
  cases e : (Encodable.decode x : Option (Cfg 22 17)) with
  | none => simp
  | some c => simp [Part.assert]

/-! ### the cycle set computes the halting problem -/
theorem prix_borne (n : ℕ) : ∃ m, ∀ t, Tous (m + 1) n t := by
  obtain ⟨t0, _, h⟩ := PB.limit n
  refine ⟨Mprice t0 n, fun t => (tous_iff (Nat.succ_pos _)).2 (Nat.lt_succ_of_le ?_)⟩
  rcases le_total t t0 with ht | ht
  · exact M_mono n ht
  · exact (PB.M_congr (h t ht)).le

theorem K_le : Nat.RecursiveIn {PoC.chi (CycleSet M)} (PoC.chi PoC.K) := by
  classical
  let R : List.Vector ℕ 2 × ℕ × ℕ → Prop := fun q => PoC.halts q.1.head.unpair.1 q.1.head.unpair.2 q.2.2
  have hR : PrimrecPred R := by
    have h : Primrec fun q : List.Vector ℕ 2 × ℕ × ℕ => q.1.head.unpair := Primrec.unpair.comp (Primrec.vector_head.comp Primrec.fst)
    exact PoC.halts_prim.comp (((Primrec.fst.comp h).pair (Primrec.snd.comp h)).pair (Primrec.snd.comp Primrec.snd))
  obtain ⟨w, C, hw, hhead, hlen, hX, -⟩ := univ 2 R hR
  let y : ℕ → List.Vector ℕ 2 := fun e => ⟨[e, 3], rfl⟩
  have hy : Primrec y := Primrec.vector_toList_iff.1 (Primrec.list_cons.comp Primrec.id (Primrec.const [3]))
  -- the witness `x` and the row `n = 2^j - 1`, which never acts
  let x : ℕ → ℕ := fun e => PB.num (w true (y e))
  let n : ℕ → ℕ := fun e => 2 ^ ((w true (y e)).length - 1) - 1
  have hx : Primrec x := PB.num_prim.comp ((hw true).comp hy)
  have hn : Primrec n := Primrec.nat_sub.comp ((PoC.prim_pow 2).comp
    (Primrec.nat_sub.comp (Primrec.list_length.comp ((hw true).comp hy)) (Primrec.const 1))) (Primrec.const 1)
  have l3 : ∀ e, 3 ≤ (w true (y e)).length := by
    intro e
    have := (hlen true (y e)).1
    have e1 : (y e).toList.sum = e + 3 := by simp [y, List.Vector.toList]
    omega
  have n1 : ∀ e, 1 ≤ n e := by
    intro e
    have : 2 ^ 1 ≤ 2 ^ ((w true (y e)).length - 1) := Nat.pow_le_pow_right (by norm_num) (by have := l3 e; omega)
    show 1 ≤ 2 ^ _ - 1; omega
  have na : ∀ e t, ¬ acts (n e) t := fun e t h => ones_no_del _ (acts_del h)
  have xX : ∀ e, x e ∈ X (n e) := by
    intro e
    obtain ⟨_, h1, h2⟩ := PB.num_spec (hhead true (y e))
    obtain ⟨j, hj⟩ : ∃ j, (w true (y e)).length = j + 3 := ⟨(w true (y e)).length - 3, by have := l3 e; omega⟩
    have h3 : j + 3 ≤ n e := by
      show _ ≤ 2 ^ _ - 1
      rw [hj, show j + 3 - 1 = j + 2 by omega, pow_add]
      have : j < 2 ^ j := Nat.lt_two_pow_self
      omega
    simp only [X, Finset.mem_filter, Finset.mem_range]
    refine ⟨h2.trans_le ?_, ?_⟩
    · rw [hj]; exact Nat.pow_le_pow_right (by norm_num) h3
    · have : 0 < 2 ^ ((w true (y e)).length - 1) := by positivity
      show 2 ^ _ - 1 < PB.num _; omega
  have hK : ∀ e, e ∈ PoC.K ↔ ∃ t, (xRun (x e) t).isSome := by
    intro e
    have h := hX (y e)
    have e1 : text (x e) = w true (y e) := (PB.num_spec (hhead true (y e))).1
    show _ ↔ ∃ t, (haltsBy (text (x e)) [Cell.tok] t).isSome
    rw [e1, h]
    exact PoC.dom_iff _ _
  -- search for the first `m` without a cycle
  let c : ℕ → ℕ := fun q => Encodable.encode (dep (n q.unpair.1) (q.unpair.2 + 1))
  have rep : ∀ s : Fin 18, Primrec fun m : ℕ => List.replicate m s := fun s =>
    (Primrec.list_map Primrec.list_range (Primrec.const s).to₂).of_eq fun m => by simp
  have hc : Primrec c := by
    have a : Primrec fun q : ℕ => n q.unpair.1 := hn.comp (Primrec.fst.comp Primrec.unpair)
    have b : Primrec fun q : ℕ => q.unpair.2 + 1 := Primrec.succ.comp (Primrec.snd.comp Primrec.unpair)
    exact Primrec.encode.comp ((Primrec.const _).pair ((Primrec.list_cons.comp (Primrec.const _) (Primrec.list_append.comp
      ((rep 6).comp b) (Primrec.const _))).pair ((Primrec.const _).pair ((rep 1).comp (Primrec.nat_sub.comp a (Primrec.const 1))))))
  have cC : ∀ e m, c (Nat.pair e m) ∈ CycleSet M ↔ ∃ t, ¬ Tous (m + 1) (n e) t := by
    intro e m
    rw [← cyc_iff (n1 e) (na e)]
    show (∃ d, Encodable.decode (Encodable.encode _) = some d ∧ Cycles M d) ↔ _
    simp only [Nat.unpair_pair, Encodable.encodek]
    exact ⟨fun ⟨_, h, h'⟩ => Option.some.inj h ▸ h', fun h => ⟨_, rfl, h⟩⟩
  have ex : ∀ e, ∃ m, ¬ c (Nat.pair e m) ∈ CycleSet M := by
    intro e
    obtain ⟨m, hm⟩ := prix_borne (n e)
    exact ⟨m, fun h => by obtain ⟨t, ht⟩ := (cC e m).1 h; exact ht (hm t)⟩
  let μ : ℕ → ℕ := fun e => Nat.find (ex e)
  have hO : Nat.RecursiveIn {PoC.chi (CycleSet M)} fun q => Part.some (PoC.ch (CycleSet M) (c q)) :=
    PoC.rcompt (PoC.ch (CycleSet M)) (.oracle _ rfl) (PoC.rprim hc)
  have hμ : Nat.RecursiveIn {PoC.chi (CycleSet M)} fun e => Part.some (μ e) := by
    refine (Nat.RecursiveIn.rfind hO).of_eq fun e => ?_
    refine Part.eq_some_iff.2 (Nat.mem_rfind.2 ⟨?_, fun {k} hk => ?_⟩)
    · have : ¬ c (Nat.pair e (μ e)) ∈ CycleSet M := Nat.find_spec (ex e)
      simp [PoC.ch, this]
    · have : c (Nat.pair e k) ∈ CycleSet M := not_not.1 (Nat.find_min (ex e) hk)
      simp [PoC.ch, this]
  have hF : Primrec₂ fun e m : ℕ => if (xRun (x e) (m + 1)).isSome = true then 1 else 0 :=
    Primrec.ite (Primrec.eq.comp (Primrec.option_isSome.comp (PB.xRun_prim.comp ((hx.comp Primrec.fst).pair (Primrec.succ.comp Primrec.snd))))
      (Primrec.const true)) (Primrec.const 1) (Primrec.const 0)
  refine PoC.rwith hF hμ fun e => ?_
  have good : e ∈ PoC.K ↔ (xRun (x e) (μ e + 1)).isSome = true := by
    rw [hK]
    refine ⟨fun ⟨t, ht⟩ => ?_, fun h => ⟨_, h⟩⟩
    obtain ⟨⟨T, d⟩, hr⟩ := Option.isSome_iff_exists.1 ht
    have hT : Tous (μ e + 1) (n e) t := by
      by_contra h
      exact Nat.find_spec (ex e) ((cC e _).2 ⟨t, h⟩)
    have h1 : T < μ e + 1 := hT _ (xX e) T d hr
    have h2 : xRun (x e) T = some (T, d) := haltsBy_min _ _ _ _ _ hr
    rw [PB.xRun_mono h1.le h2]; rfl
  unfold PoC.ch
  simp only [good]
end Cy

end M22x18

/-- The cycles of the 22 x 18 machine are c.e. and have the degree of the halting problem. -/
theorem IntermediateMachine.machine22x18_cycles : M22x18.StatementCycles :=
  ⟨M22x18.Cy.cycleSet_re, RecursiveIn.iff_nat.2 (PoC.re_le_K M22x18.Cy.cycleSet_re), RecursiveIn.iff_nat.2 M22x18.Cy.K_le⟩
