import IntermediateMachine.M22x18.Ruler
import IntermediateMachine.M22x18.SetA
import Mathlib.Data.List.Lemmas
/-! ONE ROUND of the interpreter = `round` (semantics of the queue). -/
namespace M22x18
open D Relation

def dg (b : Bool) : Fin 18 := bif b then 2 else 1
def ra (b : Bool) : Fin 18 := bif b then 4 else 3
def enc : Cell → Fin 18
  | .bit false => 14
  | .bit true => 15
  | .tok => 16
  | .spec => 17
/-- to the right of the text: `J` leftover cells h, `u` deleted cells c, the queue -/
def tl (J u : ℕ) (q : List Cell) : List (Fin 18) := List.replicate J 12 ++ (List.replicate u 13 ++ q.map enc)

/-- legal form: the special token only in front; and the first cell to the right of the text is not a data cell -/
structure Ok (J u : ℕ) (q : List Cell) : Prop where
  sp : Cell.spec ∉ q.tail
  hd : J = 0 → u = 0 → ∃ c q', q = c :: q' ∧ (c = .tok ∨ c = .spec)
  s0 : ∀ q', q = Cell.spec :: q' → J = 0 ∧ u = 0

theorem fa_dg {P : Fin 18 → Prop} (h1 : P 1) (h2 : P 2) (w : List Bool) : ∀ s ∈ w.map dg, P s := by
  intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.1 hs; cases b <;> assumption
theorem fa_rep {P : Fin 18 → Prop} {a : Fin 18} (h : P a) (n : ℕ) : ∀ s ∈ List.replicate n a, P s := by
  intro s hs; rw [List.eq_of_mem_replicate hs]; exact h
theorem fa_enc {P : Fin 18 → Prop} (h1 : P 14) (h2 : P 15) (h3 : P 16) (q : List Cell) (hq : Cell.spec ∉ q) : ∀ s ∈ q.map enc, P s := by
  intro s hs; obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hs
  rcases c with (_ | _) | _ | _
  · exact h1
  · exact h2
  · exact h3
  · exact absurd hc hq
theorem fa_app {P : Fin 18 → Prop} {v w : List (Fin 18)} (h1 : ∀ s ∈ v, P s) (h2 : ∀ s ∈ w, P s) : ∀ s ∈ v ++ w, P s :=
  List.forall_mem_append.2 ⟨h1, h2⟩

/-- G comes back to the left to the last letter read -/
theorem retG (A : List Bool) (b : Bool) (v : List (Fin 18)) (hv : ∀ s ∈ v, idL 6 s) (L R) :
    Lt 6 (v ++ ((b :: A).map ra ++ L)) R ⟶* Rt 0 ((b :: A).map ra ++ L) (v.reverse ++ R) := by
  refine (iL 6 v hv _ _).trans ?_
  cases b <;> exact one rfl .refl

/-- the last cell is written, X turns back -/
theorem fin14 (L) : Rt 1 L [] ⟶* Lt 6 (14 :: L) [] := one rfl (one rfl .refl)
theorem fin15 (L) : Rt 4 L [] ⟶* Lt 6 (15 :: L) [] := one rfl (one rfl .refl)

theorem tl_snoc (J u q) (b : Bool) : tl J u q ++ [enc (.bit b)] = tl J u (q ++ [.bit b]) := by simp [tl]

/-- pending append (state C for 0, B for 1), remaining text `w`, any queue -/
theorem app_run (x : Bool) (A : List Bool) (b : Bool) (w : List Bool) (L) (J u : ℕ) (c : Cell) (q : List Cell) (hq : Cell.spec ∉ q) :
    Rt (bif x then 3 else 2) ((b :: A).map ra ++ L) (w.map dg ++ tl J u (c :: q)) ⟶*
      Rt 0 ((b :: A).map ra ++ L) (w.map dg ++ tl J u (if c.one then (c :: q) ++ [.bit x] else c :: q)) := by
  have e : w.map dg ++ tl J u (c :: q) = (w.map dg ++ (List.replicate J 12 ++ List.replicate u 13)) ++ (enc c :: q.map enc) := by
    simp [tl]
  have a1 : ∀ s ∈ w.map dg ++ (List.replicate J 12 ++ List.replicate u 13), idR (bif x then 3 else 2) s := by
    cases x <;> exact fa_app (fa_dg (by decide) (by decide) _) (fa_app (fa_rep (by decide) _) (fa_rep (by decide) _))
  have a2 : ∀ s ∈ w.map dg ++ (List.replicate J 12 ++ List.replicate u 13), idL 6 s :=
    fa_app (fa_dg (by decide) (by decide) _) (fa_app (fa_rep (by decide) _) (fa_rep (by decide) _))
  rw [e]
  refine (iR _ _ a1 _ _).trans ?_
  generalize hv : w.map dg ++ (List.replicate J 12 ++ List.replicate u 13) = v at *
  by_cases hc : c.one = true
  · -- append at the end
    have e2 : w.map dg ++ tl J u (if c.one then (c :: q) ++ [.bit x] else c :: q) = v ++ ((enc c :: q.map enc) ++ [enc (.bit x)]) := by
      rw [← hv]; simp [tl, hc]
    rw [e2]
    have a3 : ∀ s ∈ (enc c :: q.map enc), idL 6 s := by
      refine List.forall_mem_cons.2 ⟨by rcases c with (_ | _) | _ | _ <;> decide, fa_enc (by decide) (by decide) (by decide) _ hq⟩
    have key : Rt (bif x then 3 else 2) (v.reverse ++ ((b :: A).map ra ++ L)) (enc c :: q.map enc) ⟶*
        Lt 6 (enc (.bit x) :: ((enc c :: q.map enc).reverse ++ (v.reverse ++ ((b :: A).map ra ++ L)))) [] := by
      cases x with
      | false =>
        have a4 : ∀ s ∈ q.map enc, idR 1 s := fa_enc (by decide) (by decide) (by decide) _ hq
        refine one (b := Rt 1 (enc c :: (v.reverse ++ ((b :: A).map ra ++ L))) (q.map enc)) ?_ ?_
        · rcases c with (_ | _) | _ | _ <;> first | rfl | simp [Cell.one] at hc
        · have := iR 1 _ a4 (enc c :: (v.reverse ++ ((b :: A).map ra ++ L))) []
          rw [List.append_nil] at this
          refine this.trans ?_
          simpa [enc] using fin14 _
      | true =>
        have a4 : ∀ s ∈ q.map enc, idR 4 s := fa_enc (by decide) (by decide) (by decide) _ hq
        refine one (b := Rt 4 (enc c :: (v.reverse ++ ((b :: A).map ra ++ L))) (q.map enc)) ?_ ?_
        · rcases c with (_ | _) | _ | _ <;> first | rfl | simp [Cell.one] at hc
        · have := iR 4 _ a4 (enc c :: (v.reverse ++ ((b :: A).map ra ++ L))) []
          rw [List.append_nil] at this
          refine this.trans ?_
          simpa [enc] using fin15 _
    refine key.trans ?_
    have := retG A b (enc (.bit x) :: ((enc c :: q.map enc).reverse ++ v.reverse)) (List.forall_mem_cons.2 ⟨by cases x <;> decide,
      fa_app (fun s hs => a3 s (List.mem_reverse.1 hs)) (fun s hs => a2 s (List.mem_reverse.1 hs))⟩) L []
    simpa using this
  · -- front cell = data 0: nothing
    obtain rfl : c = .bit false := by rcases c with (_ | _) | _ | _ <;> simp_all [Cell.one]
    have e2 : w.map dg ++ tl J u (if (Cell.bit false).one then (Cell.bit false :: q) ++ [.bit x] else Cell.bit false :: q) = v ++ (14 :: q.map enc) := by
      rw [← hv]; simp [tl, Cell.one, enc]
    rw [e2]
    refine one (b := Lt 6 (v.reverse ++ ((b :: A).map ra ++ L)) (14 :: q.map enc)) (by cases x <;> rfl) ?_
    simpa using retG A b v.reverse (fun s hs => a2 s (List.mem_reverse.1 hs)) L (14 :: q.map enc)

/-- command on an empty queue: H comes back, the c become h, the text is restored -/
theorem vide (q : Fin 22) (hq : q = 2 ∨ q = 3 ∨ q = 7) (A w : List Bool) (L) (J u : ℕ) :
    Rt q (A.map ra ++ L) (w.map dg ++ tl J u []) ⟶* Lt 13 L ((A.reverse ++ w).map dg ++ List.replicate (J + u) 12) := by
  have a1 : ∀ s ∈ w.map dg ++ (List.replicate J 12 ++ List.replicate u 13), idR q s := by
    rcases hq with rfl | rfl | rfl <;> exact fa_app (fa_dg (by decide) (by decide) _) (fa_app (fa_rep (by decide) _) (fa_rep (by decide) _))
  have e : w.map dg ++ tl J u [] = (w.map dg ++ (List.replicate J 12 ++ List.replicate u 13)) ++ [] := by simp [tl]
  rw [e]
  refine (iR _ _ a1 _ _).trans ?_
  refine one (b := Lt 13 ((w.map dg ++ (List.replicate J 12 ++ List.replicate u 13)).reverse ++ (A.map ra ++ L)) []) (by rcases hq with rfl | rfl | rfl <;> rfl) ?_
  let f : Fin 18 → Fin 18 := fun s => if s = 13 then 12 else if s = 3 then 1 else if s = 4 then 2 else s
  have h : ∀ s ∈ (w.map dg ++ (List.replicate J 12 ++ List.replicate u 13)).reverse ++ A.map ra, M 13 s = some (f s, false, 13) ∧ f s ≠ 0 := by
    refine fa_app (fun s hs => ?_) ?_
    · exact fa_app (P := fun s => M 13 s = some (f s, false, 13) ∧ f s ≠ 0) (fa_dg (by decide) (by decide) _)
        (fa_app (fa_rep (by decide) _) (fa_rep (by decide) _)) s (List.mem_reverse.1 hs)
    · intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.1 hs; cases b <;> decide
  have := swL 13 f _ h L []
  rw [List.append_assoc] at this
  refine this.trans ?_
  have e1 : (w.map dg).map f = w.map dg := by rw [List.map_map]; congr 1; funext b; cases b <;> rfl
  have e2 : (A.map ra).map f = A.map dg := by rw [List.map_map]; congr 1; funext b; cases b <;> rfl
  have e3 : f 12 = 12 := rfl
  have e4 : f 13 = 12 := rfl
  simp only [List.map_append, List.map_reverse, List.reverse_append, List.reverse_reverse, List.map_replicate, e1, e2, e3, e4,
    List.append_nil, List.replicate_append_replicate, List.append_assoc]
  exact .refl

/-- Z comes back to the edge and restores the text -/
theorem retZ (A : List Bool) (v : List (Fin 18)) (hv : ∀ s ∈ v, idL 8 s) (L R) :
    Lt 8 (v ++ (A.map ra ++ L)) R ⟶* Lt 8 L (A.reverse.map dg ++ (v.reverse ++ R)) := by
  refine (iL 8 v hv _ _).trans ?_
  let f : Fin 18 → Fin 18 := fun s => if s = 3 then 1 else 2
  have h : ∀ s ∈ A.map ra, M 8 s = some (f s, false, 8) ∧ f s ≠ 0 := by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.1 hs; cases b <;> decide
  have := swL 8 f _ h L (v.reverse ++ R)
  have e2 : (A.map ra).map f = A.map dg := by rw [List.map_map]; congr 1; funext b; cases b <;> rfl
  rw [e2, ← List.map_reverse] at this
  exact this

theorem same_start {a b c : D} (h : dc a = dc b) (h' : b ⟶* c) (ne : b ≠ c) : a ⟶* c := by
  rcases ReflTransGen.cases_head h' with e | ⟨d, e, r⟩
  · exact absurd e ne
  · exact one (h.trans e) r

theorem tl_first {J u q} (h : Ok J u q) : ∃ s r, tl J u q = s :: r ∧ (s = 12 ∨ s = 13 ∨ s = 16 ∨ s = 17) := by
  cases J with
  | succ J => exact ⟨12, _, by simp only [tl, List.replicate_succ, List.cons_append]; rfl, by simp⟩
  | zero =>
    cases u with
    | succ u => exact ⟨13, _, by simp only [tl, List.replicate_succ, List.cons_append, List.replicate_zero, List.nil_append]; rfl, by simp⟩
    | zero =>
      obtain ⟨c, q', rfl, rfl | rfl⟩ := h.hd rfl rfl
      · exact ⟨16, _, rfl, by simp⟩
      · exact ⟨17, _, rfl, by simp⟩

theorem Ok.del {J u c q} (h : Ok J u (c :: q)) : Ok J (u + 1) q :=
  ⟨fun hm => h.sp (List.mem_of_mem_tail hm), fun _ h => by omega, fun q' e => absurd (by simp [e]) h.sp⟩
theorem Ok.app {J u c q} (h : Ok J u (c :: q)) (x : Bool) : Ok J u (if c.one then (c :: q) ++ [.bit x] else c :: q) := by
  split
  · refine ⟨by simpa using h.sp, fun h1 h2 => ?_, fun q' e => ?_⟩
    · obtain ⟨c', q', e, h'⟩ := h.hd h1 h2
      cases e; exact ⟨c, _, rfl, h'⟩
    · obtain rfl : c = .spec := by simpa using congrArg List.head? e
      exact h.s0 q rfl
  · exact h

theorem fin_tour (L) (J u : ℕ) (q) (A : List Bool) (h : Ok J u q) :
    Rt 0 (A.map ra ++ L) (tl J u q) ⟶* Lt 8 L (A.reverse.map dg ++ tl J u q) := by
  obtain ⟨s, r, e, hs⟩ := tl_first h
  rw [e]
  refine one (b := Lt 8 (A.map ra ++ L) (s :: r)) (by rcases hs with rfl | rfl | rfl | rfl <;> rfl) ?_
  exact retZ A [] (by simp) L (s :: r)

/-- the front of the queue is deleted: back to D in front of it -/
theorem del_run (A w : List Bool) (L) (J u : ℕ) (c : Cell) (q : List Cell) (q' : Fin 22) (hq : q' = bif c = Cell.tok then 8 else 6) :
    Rt 0 (A.map ra ++ L) ((false :: w).map dg ++ tl J u (c :: q)) ⟶*
      Lt q' ((w.map dg ++ (List.replicate J 12 ++ List.replicate u 13)).reverse ++ ((false :: A).map ra ++ L)) (13 :: q.map enc) := by
  have a1 : ∀ s ∈ w.map dg ++ (List.replicate J 12 ++ List.replicate u 13), idR 7 s :=
    fa_app (fa_dg (by decide) (by decide) _) (fa_app (fa_rep (by decide) _) (fa_rep (by decide) _))
  have e : w.map dg ++ tl J u (c :: q) = (w.map dg ++ (List.replicate J 12 ++ List.replicate u 13)) ++ (enc c :: q.map enc) := by
    simp [tl]
  refine one (b := Rt 7 ((false :: A).map ra ++ L) (w.map dg ++ tl J u (c :: q))) rfl ?_
  rw [e]
  refine (iR _ _ a1 _ _).trans (one ?_ .refl)
  subst hq
  rcases c with (_ | _) | _ | _ <;> rfl

theorem tl_del (J u : ℕ) (q : List Cell) (w : List Bool) :
    (w.map dg ++ (List.replicate J 12 ++ List.replicate u 13)) ++ (13 :: q.map enc) = w.map dg ++ tl J (u + 1) q := by
  simp [tl, List.replicate_succ']

/-- ONE ROUND. `A` = letters already read (last one first), `w` = remaining letters. -/
theorem tour (L) (J : ℕ) : ∀ (w A : List Bool) (q : List Cell) (u : ℕ), Ok J u q →
    match round (parse w) q u with
    | some (q', u') => Ok J u' q' ∧ u ≤ u' ∧ (Cmd.del ∈ parse w → u < u') ∧
        Rt 0 (A.map ra ++ L) (w.map dg ++ tl J u q) ⟶* Lt 8 L ((A.reverse ++ w).map dg ++ tl J u' q')
    | none => Rt 0 (A.map ra ++ L) (w.map dg ++ tl J u q) ⟶*
        Lt 13 L ((A.reverse ++ w).map dg ++ List.replicate (J + roundDel (parse w) q u) 12)
  | [], A, q, u, h => by
    simp only [parse, round]
    exact ⟨h, le_rfl, by simp, by simpa using fin_tour L J u q A h⟩
  | false :: w, A, [], u, h => by
    simp only [parse, round, roundDel]
    refine one (b := Rt 7 ((false :: A).map ra ++ L) (w.map dg ++ tl J u [])) rfl ?_
    simpa using vide 7 (by simp) (false :: A) w L J u
  | false :: w, A, c :: q, u, h => by
    have a2 : ∀ s ∈ (w.map dg ++ (List.replicate J 12 ++ List.replicate u 13)).reverse, idL 6 s ∧ idL 8 s := fun s hs =>
      fa_app (P := fun s => idL 6 s ∧ idL 8 s) (fa_dg (by decide) (by decide) _) (fa_app (fa_rep (by decide) _) (fa_rep (by decide) _)) s (List.mem_reverse.1 hs)
    by_cases hc : c = Cell.tok
    · subst hc
      simp only [parse, round, ite_true]
      refine ⟨h.del, by omega, fun _ => by omega, (del_run A w L J u _ q 8 rfl).trans ?_⟩
      have := retZ (false :: A) _ (fun s hs => (a2 s hs).2) L (13 :: q.map enc)
      rw [List.reverse_reverse, tl_del] at this
      simpa using this
    · have ih := tour L J w (false :: A) q (u + 1) h.del
      have pre : Rt 0 (A.map ra ++ L) ((false :: w).map dg ++ tl J u (c :: q)) ⟶* Rt 0 ((false :: A).map ra ++ L) (w.map dg ++ tl J (u + 1) q) := by
        refine (del_run A w L J u c q 6 (by simp [hc])).trans ?_
        have := retG A false _ (fun s hs => (a2 s hs).1) L (13 :: q.map enc)
        rwa [List.reverse_reverse, tl_del] at this
      simp only [parse, round, roundDel, ite_eq_right hc]
      revert ih
      cases round (parse w) q (u + 1) with
      | none => intro ih; simpa using pre.trans ih
      | some r => rintro ⟨h1, h2, _, h4⟩; exact ⟨h1, by omega, fun _ => by omega, by simpa using pre.trans h4⟩
  | true :: x :: w, A, [], u, h => by
    simp only [parse, round, roundDel]
    refine one (b := Rt 1 ((true :: A).map ra ++ L) ((x :: w).map dg ++ tl J u [])) rfl ?_
    refine one (b := Rt (bif x then 3 else 2) ((x :: true :: A).map ra ++ L) (w.map dg ++ tl J u [])) (by cases x <;> rfl) ?_
    simpa using vide (bif x then 3 else 2) (by cases x <;> simp) (x :: true :: A) w L J u
  | true :: x :: w, A, c :: q, u, h => by
    have ih := tour L J w (x :: true :: A) _ u (h.app x)
    have pre : Rt 0 (A.map ra ++ L) ((true :: x :: w).map dg ++ tl J u (c :: q)) ⟶*
        Rt 0 ((x :: true :: A).map ra ++ L) (w.map dg ++ tl J u (if c.one then (c :: q) ++ [.bit x] else c :: q)) := by
      refine one (b := Rt 1 ((true :: A).map ra ++ L) ((x :: w).map dg ++ tl J u (c :: q))) rfl ?_
      refine one (b := Rt (bif x then 3 else 2) ((x :: true :: A).map ra ++ L) (w.map dg ++ tl J u (c :: q))) (by cases x <;> rfl) ?_
      exact app_run x (true :: A) x w L J u c q h.sp
    simp only [parse, round, roundDel]
    revert ih
    cases round (parse w) (if c.one then (c :: q) ++ [.bit x] else c :: q) u with
    | none => intro ih; simpa using pre.trans ih
    | some r => rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, fun hm => h3 (by simpa using hm), by simpa using pre.trans h4⟩
  | [true], A, q, u, h => by
    have s12 : ∀ L', dc (Rt 1 L' (tl J u q)) = dc (Rt 2 L' (tl J u q)) := by
      intro L'
      obtain ⟨s, r, e, hs⟩ := tl_first h
      rw [e]; rcases hs with rfl | rfl | rfl | rfl <;> rfl
    have st : dc (Rt 0 (A.map ra ++ L) ([true].map dg ++ tl J u q)) = some (Rt 1 ((true :: A).map ra ++ L) (tl J u q)) := rfl
    cases q with
    | nil =>
      simp only [parse, round, roundDel]
      refine one st (same_start (s12 _) (b := Rt 2 _ _) ?_ (by simp))
      simpa using vide 2 (by simp) (true :: A) [] L J u
    | cons c q =>
      simp only [parse, round, roundDel]
      refine ⟨h.app false, le_rfl, by simp, ?_⟩
      refine one st (.trans (same_start (s12 _) (app_run false A true [] L J u c q h.sp) (by simp)) ?_)
      simpa using fin_tour L J u _ (true :: A) (h.app false)
end M22x18
