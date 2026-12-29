import IntermediateMachine.M16x12.Queue
/-! One round of the interpreter performs `M22x18.round`. -/

namespace M16x12Half
open D Relation
open M22x18 (Cell Cmd parse round roundDel)

theorem retJ (A : List Bool) (b : Bool) (v : List (Fin 12)) (hv : ∀ s ∈ v, idL 9 s) (L R) :
    Lt 9 (v ++ ((b :: A).map ra ++ L)) R ⟶* Rt 1 ((b :: A).map ra ++ L) (v.reverse ++ R) := by
  refine (iL 9 v hv _ _).trans ?_
  cases b <;> exact one rfl .refl

theorem retIJ (A : List Bool) (b : Bool) (Dd : List (Fin 12)) (z : Fin 12) (rest : List (Fin 12)) (hD : ∀ s ∈ Dd, idL 8 s)
    (hz : z = 5 ∨ z = 9) (hr : ∀ s ∈ rest, idL 9 s) (L R) :
    Lt 8 (Dd ++ z :: (rest ++ ((b :: A).map ra ++ L))) R ⟶* Rt 1 ((b :: A).map ra ++ L) (rest.reverse ++ z :: (Dd.reverse ++ R)) := by
  refine (iL 8 Dd hD _ _).trans ?_
  refine one (b := Lt 9 (rest ++ ((b :: A).map ra ++ L)) (z :: (Dd.reverse ++ R))) (by rcases hz with rfl | rfl <;> rfl) ?_
  exact retJ A b rest hr L _

theorem app_run (x : Bool) (A : List Bool) (b : Bool) (w : List Bool) (L) (J u : ℕ) (c : Cell) (q : List Cell) (hq : Ok J u (c :: q)) :
    Rt (bif x then 5 else 3) ((b :: A).map ra ++ L) (w.map dg ++ tl J u (c :: q)) ⟶*
      Rt 1 ((b :: A).map ra ++ L) (w.map dg ++ tl J u (if c.one then (c :: q) ++ [.bit x] else c :: q)) := by
  have e : w.map dg ++ tl J u (c :: q) = (w.map dg ++ (List.replicate J 6 ++ List.replicate u 5)) ++ (enc c :: q.map enc) := by
    simp [tl]
  have a1 : ∀ s ∈ w.map dg ++ (List.replicate J 6 ++ List.replicate u 5), idR (bif x then 5 else 3) s := by
    cases x <;> exact fa_app (fa_dg (by decide) (by decide) _) (fa_app (fa_rep (by decide) _) (fa_rep (by decide) _))
  have a2 : ∀ s ∈ w.map dg ++ (List.replicate J 6 ++ List.replicate u 5), idL 9 s :=
    fa_app (fa_dg (by decide) (by decide) _) (fa_app (fa_rep (by decide) _) (fa_rep (by decide) _))
  rw [e]
  refine (iR _ _ a1 _ _).trans ?_
  by_cases hc : c.one = true
  ·
    obtain ⟨Dd, z, rest, hD, hz, hr, hsp⟩ := ok_split hq
    have key : Rt (bif x then 5 else 3) ((w.map dg ++ (List.replicate J 6 ++ List.replicate u 5)).reverse ++ ((b :: A).map ra ++ L)) (enc c :: q.map enc) ⟶*
        Lt 8 (((c :: q).map enc).reverse ++ ((w.map dg ++ (List.replicate J 6 ++ List.replicate u 5)).reverse ++ ((b :: A).map ra ++ L))) [enc (.bit x)] := by
      generalize (w.map dg ++ (List.replicate J 6 ++ List.replicate u 5)).reverse ++ ((b :: A).map ra ++ L) = X
      cases x with
      | false =>
        have a4 : ∀ s ∈ q.map enc, idR 4 s := fa_enc (by decide) (by decide) (by decide) _ hq.sp
        refine one (b := Rt 4 (enc c :: X) (q.map enc)) ?_ ?_
        · rcases c with (_ | _) | _ | _ <;> first | rfl | simp [Cell.one] at hc
        · have := iR 4 _ a4 (enc c :: X) []
          rw [List.append_nil] at this
          refine this.trans (one ?_ .refl)
          simp [ds, enc]; rfl
      | true =>
        have a4 : ∀ s ∈ q.map enc, idR 6 s := fa_enc (by decide) (by decide) (by decide) _ hq.sp
        refine one (b := Rt 6 (enc c :: X) (q.map enc)) ?_ ?_
        · rcases c with (_ | _) | _ | _ <;> first | rfl | simp [Cell.one] at hc
        · have := iR 6 _ a4 (enc c :: X) []
          rw [List.append_nil] at this
          refine this.trans (one ?_ .refl)
          simp [ds, enc]; rfl
    refine key.trans ?_
    have e1 : ((c :: q).map enc).reverse ++ ((w.map dg ++ (List.replicate J 6 ++ List.replicate u 5)).reverse ++ ((b :: A).map ra ++ L))
        = Dd ++ z :: ((rest ++ (w.map dg).reverse) ++ ((b :: A).map ra ++ L)) := by
      have : (w.map dg ++ (List.replicate J 6 ++ List.replicate u 5)).reverse
          = (List.replicate u 5 ++ List.replicate J 6) ++ (w.map dg).reverse := by simp
      have hsp' : ∀ Y, ((c :: q).map enc).reverse ++ (List.replicate u 5 ++ (List.replicate J 6 ++ Y)) = Dd ++ z :: (rest ++ Y) := by
        intro Y; have := congrArg (· ++ Y) hsp; simpa using this
      rw [this]; simp only [List.append_assoc]; exact hsp' _
    rw [e1]
    have r := retIJ A b Dd z (rest ++ (w.map dg).reverse) hD hz
      (fa_app hr (fa_rev (fa_dg (by decide) (by decide) _))) L [enc (.bit x)]
    have e2 : (rest ++ (w.map dg).reverse).reverse ++ z :: (Dd.reverse ++ [enc (.bit x)])
        = w.map dg ++ tl J u (if c.one then (c :: q) ++ [.bit x] else c :: q) := by
      have h3 := congrArg List.reverse hsp
      simp only [List.reverse_append, List.reverse_reverse, List.reverse_cons, List.reverse_replicate, List.append_assoc,
        List.singleton_append] at h3
      have h4 := congrArg (· ++ [enc (.bit x)]) h3
      simp only [List.append_assoc, List.cons_append] at h4
      rw [if_pos hc]
      simp only [List.reverse_append, List.reverse_reverse, List.append_assoc]
      rw [← tl_snoc, tl]
      simp only [List.append_assoc]
      exact congrArg (w.map dg ++ ·) h4.symm
    rw [e2] at r
    exact r
  ·
    obtain rfl : c = .bit false := by rcases c with (_ | _) | _ | _ <;> simp_all [Cell.one]
    have e2 : w.map dg ++ tl J u (if (Cell.bit false).one then (Cell.bit false :: q) ++ [.bit x] else Cell.bit false :: q)
        = (w.map dg ++ (List.replicate J 6 ++ List.replicate u 5)) ++ (3 :: q.map enc) := by
      simp [tl, Cell.one, enc]
    rw [e2]
    refine one (b := Lt 9 ((w.map dg ++ (List.replicate J 6 ++ List.replicate u 5)).reverse ++ ((b :: A).map ra ++ L)) (3 :: q.map enc))
      (by cases x <;> rfl) ?_
    simpa using retJ A b _ (fa_rev a2) L (3 :: q.map enc)

theorem emptied (q : Fin 16) (hq : q = 3 ∨ q = 5 ∨ q = 7) (A w : List Bool) (L) (J u : ℕ) :
    Rt q (A.map ra ++ L) (w.map dg ++ tl J u []) ⟶* Lt 13 L ((A.reverse ++ w).map dg ++ List.replicate (J + u) 6) := by
  have a1 : ∀ s ∈ w.map dg ++ (List.replicate J 6 ++ List.replicate u 5), idR q s := by
    rcases hq with rfl | rfl | rfl <;> exact fa_app (fa_dg (by decide) (by decide) _) (fa_app (fa_rep (by decide) _) (fa_rep (by decide) _))
  have e : w.map dg ++ tl J u [] = (w.map dg ++ (List.replicate J 6 ++ List.replicate u 5)) ++ [] := by simp [tl]
  rw [e]
  refine (iR _ _ a1 _ _).trans ?_
  refine one (b := Lt 13 ((w.map dg ++ (List.replicate J 6 ++ List.replicate u 5)).reverse ++ (A.map ra ++ L)) []) (by rcases hq with rfl | rfl | rfl <;> rfl) ?_
  let f : Fin 12 → Fin 12 := fun s => if s = 5 then 6 else if s = 3 then 1 else if s = 4 then 2 else s
  have h : ∀ s ∈ (w.map dg ++ (List.replicate J 6 ++ List.replicate u 5)).reverse ++ A.map ra, M16x12.M 13 s = some (f s, false, 13) ∧ f s ≠ 0 := by
    refine fa_app (fun s hs => ?_) ?_
    · exact fa_app (P := fun s => M16x12.M 13 s = some (f s, false, 13) ∧ f s ≠ 0) (fa_dg (by decide) (by decide) _)
        (fa_app (fa_rep (by decide) _) (fa_rep (by decide) _)) s (List.mem_reverse.1 hs)
    · intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.1 hs; cases b <;> decide
  have := swL 13 f _ h L []
  rw [List.append_assoc] at this
  refine this.trans ?_
  have e1 : (w.map dg).map f = w.map dg := by rw [List.map_map]; congr 1; funext b; cases b <;> rfl
  have e2 : (A.map ra).map f = A.map dg := by rw [List.map_map]; congr 1; funext b; cases b <;> rfl
  have e3 : f 6 = 6 := rfl
  have e4 : f 5 = 6 := rfl
  simp only [List.map_append, List.map_reverse, List.reverse_append, List.reverse_reverse, List.map_replicate, e1, e2, e3, e4,
    List.append_nil, List.replicate_append_replicate, List.append_assoc]
  exact .refl

theorem retK (A : List Bool) (v : List (Fin 12)) (hv : ∀ s ∈ v, idL 10 s) (L R) :
    Lt 10 (v ++ (A.map ra ++ L)) R ⟶* Lt 10 L (A.reverse.map dg ++ (v.reverse ++ R)) := by
  refine (iL 10 v hv _ _).trans ?_
  let f : Fin 12 → Fin 12 := fun s => if s = 3 then 1 else 2
  have h : ∀ s ∈ A.map ra, M16x12.M 10 s = some (f s, false, 10) ∧ f s ≠ 0 := by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.1 hs; cases b <;> decide
  have := swL 10 f _ h L (v.reverse ++ R)
  have e2 : (A.map ra).map f = A.map dg := by rw [List.map_map]; congr 1; funext b; cases b <;> rfl
  rw [e2, ← List.map_reverse] at this
  exact this

theorem same_start {a b c : D} (h : ds a = ds b) (h' : b ⟶* c) (ne : b ≠ c) : a ⟶* c := by
  rcases ReflTransGen.cases_head h' with e | ⟨d, e, r⟩
  · exact absurd e ne
  · exact one (h.trans e) r

theorem sweep_end (L) (J u : ℕ) (q) (A : List Bool) (h : Ok J u q) :
    Rt 1 (A.map ra ++ L) (tl J u q) ⟶* Lt 10 L (A.reverse.map dg ++ tl J u q) := by
  obtain ⟨s, r, e, hs⟩ := tl_first h
  rw [e]
  rcases hs with rfl | rfl | rfl | ⟨rfl, r', rfl⟩
  · exact one (b := Lt 10 (A.map ra ++ L) (6 :: r)) rfl (retK A [] (by simp) L _)
  · exact one (b := Lt 10 (A.map ra ++ L) (5 :: r)) rfl (retK A [] (by simp) L _)
  · exact one (b := Lt 10 (A.map ra ++ L) (9 :: r)) rfl (retK A [] (by simp) L _)
  · refine one (b := Rt 1 (7 :: (A.map ra ++ L)) (9 :: r')) rfl (one (b := Lt 10 (7 :: (A.map ra ++ L)) (9 :: r')) rfl ?_)
    exact retK A [7] (by simp; decide) L _

theorem del_run (A w : List Bool) (L) (J u : ℕ) (c : Cell) (q : List Cell) (q' : Fin 16) (hq : q' = bif c = Cell.tok then 10 else 9) :
    Rt 1 (A.map ra ++ L) ((false :: w).map dg ++ tl J u (c :: q)) ⟶*
      Lt q' ((w.map dg ++ (List.replicate J 6 ++ List.replicate u 5)).reverse ++ ((false :: A).map ra ++ L)) (5 :: q.map enc) := by
  have a1 : ∀ s ∈ w.map dg ++ (List.replicate J 6 ++ List.replicate u 5), idR 7 s :=
    fa_app (fa_dg (by decide) (by decide) _) (fa_app (fa_rep (by decide) _) (fa_rep (by decide) _))
  have e : w.map dg ++ tl J u (c :: q) = (w.map dg ++ (List.replicate J 6 ++ List.replicate u 5)) ++ (enc c :: q.map enc) := by
    simp [tl]
  refine one (b := Rt 7 ((false :: A).map ra ++ L) (w.map dg ++ tl J u (c :: q))) rfl ?_
  rw [e]
  refine (iR _ _ a1 _ _).trans (one ?_ .refl)
  subst hq
  rcases c with (_ | _) | _ | _ <;> rfl

theorem fullSweep (L) (J : ℕ) : ∀ (w A : List Bool) (q : List Cell) (u : ℕ), Ok J u q →
    match round (parse w) q u with
    | some (q', u') => Ok J u' q' ∧ u ≤ u' ∧ (Cmd.del ∈ parse w → u < u') ∧
        Rt 1 (A.map ra ++ L) (w.map dg ++ tl J u q) ⟶* Lt 10 L ((A.reverse ++ w).map dg ++ tl J u' q')
    | none => Rt 1 (A.map ra ++ L) (w.map dg ++ tl J u q) ⟶*
        Lt 13 L ((A.reverse ++ w).map dg ++ List.replicate (J + roundDel (parse w) q u) 6)
  | [], A, q, u, h => by
    simp only [parse, round]
    exact ⟨h, le_rfl, by simp, by simpa using sweep_end L J u q A h⟩
  | false :: w, A, [], u, h => by
    simp only [parse, round, roundDel]
    refine one (b := Rt 7 ((false :: A).map ra ++ L) (w.map dg ++ tl J u [])) rfl ?_
    simpa using emptied 7 (by simp) (false :: A) w L J u
  | false :: w, A, c :: q, u, h => by
    have a2 : ∀ s ∈ (w.map dg ++ (List.replicate J 6 ++ List.replicate u 5)).reverse, idL 9 s ∧ idL 10 s := fun s hs =>
      fa_app (P := fun s => idL 9 s ∧ idL 10 s) (fa_dg (by decide) (by decide) _) (fa_app (fa_rep (by decide) _) (fa_rep (by decide) _)) s (List.mem_reverse.1 hs)
    by_cases hc : c = Cell.tok
    · subst hc
      simp only [parse, round, ite_true]
      refine ⟨h.del, by omega, fun _ => by omega, (del_run A w L J u _ q 10 rfl).trans ?_⟩
      have := retK (false :: A) _ (fun s hs => (a2 s hs).2) L (5 :: q.map enc)
      rw [List.reverse_reverse, tl_del] at this
      simpa using this
    · have ih := fullSweep L J w (false :: A) q (u + 1) h.del
      have pre : Rt 1 (A.map ra ++ L) ((false :: w).map dg ++ tl J u (c :: q)) ⟶* Rt 1 ((false :: A).map ra ++ L) (w.map dg ++ tl J (u + 1) q) := by
        refine (del_run A w L J u c q 9 (by simp [hc])).trans ?_
        have := retJ A false _ (fun s hs => (a2 s hs).1) L (5 :: q.map enc)
        rwa [List.reverse_reverse, tl_del] at this
      simp only [parse, round, roundDel, ite_eq_right hc]
      revert ih
      cases round (parse w) q (u + 1) with
      | none => intro ih; simpa using pre.trans ih
      | some r => rintro ⟨h1, h2, _, h4⟩; exact ⟨h1, by omega, fun _ => by omega, by simpa using pre.trans h4⟩
  | true :: x :: w, A, [], u, h => by
    simp only [parse, round, roundDel]
    refine one (b := Rt 2 ((true :: A).map ra ++ L) ((x :: w).map dg ++ tl J u [])) rfl ?_
    refine one (b := Rt (bif x then 5 else 3) ((x :: true :: A).map ra ++ L) (w.map dg ++ tl J u [])) (by cases x <;> rfl) ?_
    simpa using emptied (bif x then 5 else 3) (by cases x <;> simp) (x :: true :: A) w L J u
  | true :: x :: w, A, c :: q, u, h => by
    have ih := fullSweep L J w (x :: true :: A) _ u (h.app x)
    have pre : Rt 1 (A.map ra ++ L) ((true :: x :: w).map dg ++ tl J u (c :: q)) ⟶*
        Rt 1 ((x :: true :: A).map ra ++ L) (w.map dg ++ tl J u (if c.one then (c :: q) ++ [.bit x] else c :: q)) := by
      refine one (b := Rt 2 ((true :: A).map ra ++ L) ((x :: w).map dg ++ tl J u (c :: q))) rfl ?_
      refine one (b := Rt (bif x then 5 else 3) ((x :: true :: A).map ra ++ L) (w.map dg ++ tl J u (c :: q))) (by cases x <;> rfl) ?_
      exact app_run x (true :: A) x w L J u c q h
    simp only [parse, round, roundDel]
    revert ih
    cases round (parse w) (if c.one then (c :: q) ++ [.bit x] else c :: q) u with
    | none => intro ih; simpa using pre.trans ih
    | some r => rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, fun hm => h3 (by simpa using hm), by simpa using pre.trans h4⟩
  | [true], A, q, u, h => by
    have s12 : ∀ L', ds (Rt 2 L' (tl J u q)) = ds (Rt 3 L' (tl J u q)) := by
      intro L'
      obtain ⟨s, r, e, hs⟩ := tl_first h
      rw [e]; rcases hs with rfl | rfl | rfl | ⟨rfl, _⟩ <;> rfl
    have st : ds (Rt 1 (A.map ra ++ L) ([true].map dg ++ tl J u q)) = some (Rt 2 ((true :: A).map ra ++ L) (tl J u q)) := rfl
    cases q with
    | nil =>
      simp only [parse, round, roundDel]
      refine one st (same_start (s12 _) (b := Rt 3 _ _) ?_ (by simp))
      simpa using emptied 3 (by simp) (true :: A) [] L J u
    | cons c q =>
      simp only [parse, round, roundDel]
      refine ⟨h.app false, le_rfl, by simp, ?_⟩
      refine one st (.trans (same_start (s12 _) (app_run false A true [] L J u c q h) (by simp)) ?_)
      simpa using sweep_end L J u _ (true :: A) (h.app false)
end M16x12Half
