import IntermediateMachine.M22x18.SetA
import IntermediateMachine.M22x18.QueueLanguage
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic
/-! The queue language is primitive recursive (`haltsBy`, `text`), and the number `num` of a text. -/
namespace M22x18
namespace PB

def cellE : Cell ≃ Option (Option Bool) where
  toFun c := match c with
    | .bit b => some (some b)
    | .tok => some none
    | .spec => none
  invFun o := match o with
    | some (some b) => .bit b
    | some none => .tok
    | none => .spec
  left_inv := by intro c; cases c <;> rfl
  right_inv := by intro c; rcases c with _ | _ | b <;> rfl
def cmdE : Cmd ≃ Option Bool where
  toFun c := match c with
    | .del => none
    | .app x => some x
  invFun o := match o with
    | none => .del
    | some x => .app x
  left_inv := by intro c; cases c <;> rfl
  right_inv := by intro c; cases c <;> rfl
instance : Primcodable Cell := Primcodable.ofEquiv _ cellE
instance : Primcodable Cmd := Primcodable.ofEquiv _ cmdE
instance : Finite Cell := Finite.of_equiv _ cellE.symm
instance : Finite Cmd := Finite.of_equiv _ cmdE.symm

/-! ### parse -/
def pstep (s : Bool × List Cmd) (b : Bool) : Bool × List Cmd :=
  cond s.1 (false, s.2 ++ [Cmd.app b]) (cond b (true, s.2) (false, s.2 ++ [Cmd.del]))
def pfin (s : Bool × List Cmd) : List Cmd := cond s.1 (s.2 ++ [Cmd.app false]) s.2

theorem parse_fold : ∀ (w : List Bool) (acc : List Cmd), pfin (w.foldl pstep (false, acc)) = acc ++ parse w
  | [], acc => by simp [pfin, parse]
  | false :: w, acc => by
      have := parse_fold w (acc ++ [Cmd.del])
      simpa [pstep, parse] using this
  | [true], acc => by simp [pfin, pstep, parse]
  | true :: x :: w, acc => by
      have := parse_fold w (acc ++ [Cmd.app x])
      simpa [pstep, parse] using this

theorem pstep_prim : Primrec₂ pstep := by
  have s1 : Primrec fun p : (Bool × List Cmd) × Bool => p.1.1 := Primrec.fst.comp Primrec.fst
  have s2 : Primrec fun p : (Bool × List Cmd) × Bool => p.1.2 := Primrec.snd.comp Primrec.fst
  have b : Primrec fun p : (Bool × List Cmd) × Bool => p.2 := Primrec.snd
  exact Primrec.cond s1
    ((Primrec.const false).pair (Primrec.list_concat.comp s2 ((Primrec.dom_finite Cmd.app).comp b)))
    (Primrec.cond b ((Primrec.const true).pair s2)
      ((Primrec.const false).pair (Primrec.list_concat.comp s2 (Primrec.const Cmd.del))))

theorem parse_prim : Primrec parse := by
  have h1 : Primrec fun w : List Bool => w.foldl (fun s b => pstep s b) (false, ([] : List Cmd)) :=
    Primrec.list_foldl (h := fun _ p => pstep p.1 p.2) Primrec.id (Primrec.const _)
      (pstep_prim.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  have h2 : Primrec pfin :=
    Primrec.cond Primrec.fst (Primrec.list_concat.comp Primrec.snd (Primrec.const _)) Primrec.snd
  exact (h2.comp h1).of_eq fun w => by simpa using parse_fold w []

/-! ### round -/
def isDel : Cmd → Bool
  | .del => true
  | .app _ => false
def bitOf : Cmd → Cell
  | .del => Cell.tok
  | .app x => Cell.bit x

/-- state: (mode, queue, deletions); mode 0 = running, 1 = round ended on the token, 2 = halt -/
def rstep (s : ℕ × List Cell × ℕ) (c : Cmd) : ℕ × List Cell × ℕ :=
  if s.1 = 0 then
    (match s.2.1.head? with
     | none => (2, s.2.1, s.2.2)
     | some a => cond (isDel c) (cond (decide (a = Cell.tok)) 1 0, s.2.1.tail, s.2.2 + 1)
                 (0, cond a.one (s.2.1 ++ [bitOf c]) s.2.1, s.2.2))
  else s

theorem rstep_stop (cs : List Cmd) (s : ℕ × List Cell × ℕ) (h : s.1 ≠ 0) : cs.foldl rstep s = s := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.foldl_cons]; have : rstep s c = s := by simp [rstep, h]
                    rw [this, ih]

theorem round_fold : ∀ (cs : List Cmd) (q : List Cell) (u : ℕ),
    (round cs q u = if (cs.foldl rstep (0, q, u)).1 = 2 then none
      else some ((cs.foldl rstep (0, q, u)).2.1, (cs.foldl rstep (0, q, u)).2.2)) ∧
    roundDel cs q u = (cs.foldl rstep (0, q, u)).2.2 := by
  intro cs
  induction cs with
  | nil => intro q u; simp [round, roundDel]
  | cons c cs ih =>
    intro q u
    cases q with
    | nil =>
      have e : rstep (0, [], u) c = (2, [], u) := by simp [rstep]
      rw [List.foldl_cons, e, rstep_stop _ _ (by simp)]
      simp [round, roundDel]
    | cons a q =>
      cases c with
      | del =>
        by_cases ha : a = Cell.tok
        · have e : rstep (0, a :: q, u) Cmd.del = (1, q, u + 1) := by simp [rstep, isDel, ha]
          rw [List.foldl_cons, e, rstep_stop _ _ (by simp)]
          simp [round, roundDel, ha]
        · have e : rstep (0, a :: q, u) Cmd.del = (0, q, u + 1) := by simp [rstep, isDel, ha]
          rw [List.foldl_cons, e]
          simpa [round, roundDel, ha] using ih q (u + 1)
      | app x =>
        have e : rstep (0, a :: q, u) (Cmd.app x)
            = (0, if a.one then (a :: q) ++ [Cell.bit x] else a :: q, u) := by
          cases h : a.one <;> simp [rstep, isDel, bitOf, h]
        rw [List.foldl_cons, e]
        simpa [round, roundDel] using ih (if a.one then (a :: q) ++ [Cell.bit x] else a :: q) u

theorem rstep_prim : Primrec₂ rstep := by
  have m : Primrec fun p : (ℕ × List Cell × ℕ) × Cmd => p.1.1 := Primrec.fst.comp Primrec.fst
  have q : Primrec fun p : (ℕ × List Cell × ℕ) × Cmd => p.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have u : Primrec fun p : (ℕ × List Cell × ℕ) × Cmd => p.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have c : Primrec fun p : (ℕ × List Cell × ℕ) × Cmd => p.2 := Primrec.snd
  have g : Primrec₂ fun (p : (ℕ × List Cell × ℕ) × Cmd) (a : Cell) =>
      cond (isDel p.2) ((cond (decide (a = Cell.tok)) 1 0 : ℕ), p.1.2.1.tail, p.1.2.2 + 1)
        ((0 : ℕ), cond a.one (p.1.2.1 ++ [bitOf p.2]) p.1.2.1, p.1.2.2) := by
    have q' := q.comp (Primrec.fst (α := (ℕ × List Cell × ℕ) × Cmd) (β := Cell))
    have u' := u.comp (Primrec.fst (α := (ℕ × List Cell × ℕ) × Cmd) (β := Cell))
    have c' := c.comp (Primrec.fst (α := (ℕ × List Cell × ℕ) × Cmd) (β := Cell))
    have a : Primrec fun z : ((ℕ × List Cell × ℕ) × Cmd) × Cell => z.2 := Primrec.snd
    exact Primrec.cond ((Primrec.dom_finite isDel).comp c')
      ((Primrec.cond ((Primrec.dom_finite fun a : Cell => decide (a = Cell.tok)).comp a)
        (Primrec.const 1) (Primrec.const 0)).pair ((Primrec.list_tail.comp q').pair (Primrec.succ.comp u')))
      ((Primrec.const 0).pair ((Primrec.cond ((Primrec.dom_finite Cell.one).comp a)
        (Primrec.list_concat.comp q' ((Primrec.dom_finite bitOf).comp c')) q').pair u'))
  have h := Primrec.ite (Primrec.eq.comp m (Primrec.const 0))
    (Primrec.option_casesOn (Primrec.list_head?.comp q)
      ((Primrec.const (2 : ℕ)).pair (q.pair u)) g) Primrec.fst
  refine h.of_eq fun p => ?_
  unfold rstep
  cases p.1.2.1.head? <;> rfl

theorem fold_prim : Primrec fun a : List Cmd × List Cell × ℕ => a.1.foldl rstep (0, a.2.1, a.2.2) :=
  Primrec.list_foldl (h := fun _ p => rstep p.1 p.2) Primrec.fst ((Primrec.const 0).pair Primrec.snd)
    (rstep_prim.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

theorem round_prim : Primrec fun a : List Cmd × List Cell × ℕ => round a.1 a.2.1 a.2.2 := by
  have h := Primrec.ite (Primrec.eq.comp (Primrec.fst.comp fold_prim) (Primrec.const 2))
    (Primrec.const (none : Option (List Cell × ℕ)))
    (Primrec.option_some.comp ((Primrec.fst.comp (Primrec.snd.comp fold_prim)).pair
      (Primrec.snd.comp (Primrec.snd.comp fold_prim))))
  exact h.of_eq fun a => ((round_fold a.1 a.2.1 a.2.2).1).symm

theorem roundDel_prim : Primrec fun a : List Cmd × List Cell × ℕ => roundDel a.1 a.2.1 a.2.2 :=
  (Primrec.snd.comp (Primrec.snd.comp fold_prim)).of_eq fun a => ((round_fold a.1 a.2.1 a.2.2).2).symm

/-! ### runGo -/
abbrev GS := Option (ℕ × ℕ) × List Cell × ℕ × ℕ
def gstep (cs : List Cmd) (s : GS) : GS :=
  match s.1 with
  | some _ => s
  | none =>
    match round cs s.2.1 s.2.2.1 with
    | none => (some (s.2.2.2 + 1, roundDel cs s.2.1 s.2.2.1), s.2)
    | some r => (none, r.1, r.2, s.2.2.2 + 1)

theorem gstep_stop (cs : List Cmd) (s : GS) (h : s.1.isSome) (n : ℕ) : (gstep cs)^[n] s = s := by
  apply Function.iterate_fixed
  obtain ⟨r, q⟩ := s
  cases r with
  | none => simp at h
  | some r => rfl

theorem runGo_iter (cs : List Cmd) : ∀ (fuel : ℕ) (q : List Cell) (u T : ℕ),
    runGo cs q u T fuel = ((gstep cs)^[fuel] (none, q, u, T)).1 := by
  intro fuel
  induction fuel with
  | zero => intro q u T; simp
  | succ fuel ih =>
    intro q u T
    rw [Function.iterate_succ_apply]
    cases hr : round cs q u with
    | none =>
      have e : gstep cs (none, q, u, T) = (some (T + 1, roundDel cs q u), q, u, T) := by
        simp [gstep, hr]
      rw [e, gstep_stop _ _ (by simp), runGo_of_round_none hr]
    | some p =>
      obtain ⟨q', u'⟩ := p
      have e : gstep cs (none, q, u, T) = (none, q', u', T + 1) := by simp [gstep, hr]
      rw [e, runGo_of_round_some hr, ih]

theorem gstep_prim : Primrec₂ gstep := by
  have cs : Primrec fun p : List Cmd × GS => p.1 := Primrec.fst
  have q : Primrec fun p : List Cmd × GS => p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have u : Primrec fun p : List Cmd × GS => p.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have T : Primrec fun p : List Cmd × GS => p.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have arg : Primrec fun p : List Cmd × GS => (p.1, p.2.2.1, p.2.2.2.1) := cs.pair (q.pair u)
  have T1 : Primrec fun p : List Cmd × GS => p.2.2.2.2 + 1 := Primrec.succ.comp T
  have inner : Primrec fun p : List Cmd × GS =>
      (Option.casesOn (round p.1 p.2.2.1 p.2.2.2.1)
        (some (p.2.2.2.2 + 1, roundDel p.1 p.2.2.1 p.2.2.2.1), p.2.2)
        (fun r => (none, r.1, r.2, p.2.2.2.2 + 1)) : GS) :=
    Primrec.option_casesOn (round_prim.comp arg)
      ((Primrec.option_some.comp (T1.pair (roundDel_prim.comp arg))).pair (Primrec.snd.comp Primrec.snd))
      ((Primrec.const none).pair ((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.snd.comp Primrec.snd).pair (T1.comp Primrec.fst))))
  have h : Primrec fun p : List Cmd × GS => (Option.casesOn p.2.1
      (Option.casesOn (round p.1 p.2.2.1 p.2.2.2.1)
        (some (p.2.2.2.2 + 1, roundDel p.1 p.2.2.1 p.2.2.2.1), p.2.2)
        (fun r => (none, r.1, r.2, p.2.2.2.2 + 1))) (fun _ => p.2) : GS) :=
    Primrec.option_casesOn (Primrec.fst.comp Primrec.snd) inner (Primrec.snd.comp Primrec.fst)
  refine h.of_eq fun p => ?_
  obtain ⟨cs, r, q, u, T⟩ := p
  cases r with
  | some r => rfl
  | none =>
    show _ = gstep cs (none, q, u, T)
    unfold gstep
    cases round cs q u <;> rfl

theorem haltsBy_prim : Primrec fun a : List Bool × List Cell × ℕ => haltsBy a.1 a.2.1 a.2.2 := by
  have h : Primrec fun a : List Bool × List Cell × ℕ =>
      (fun s => gstep (parse a.1) s)^[a.2.2] ((none, a.2.1, 0, 0) : GS) :=
    Primrec.nat_iterate (Primrec.snd.comp Primrec.snd)
      ((Primrec.const none).pair ((Primrec.fst.comp Primrec.snd).pair (Primrec.const (0, 0))))
      (gstep_prim.comp (parse_prim.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
  exact (Primrec.fst.comp h).of_eq fun a => (runGo_iter (parse a.1) a.2.2 a.2.1 0 0).symm

/-! ### text and num -/
theorem text_zero : text 0 = [] := by simp [text]
theorem text_one : text 1 = [true] := by simp [text]
theorem text_pos {x : ℕ} (hx : 0 < x) : text x = text (x / 2) ++ [x % 2 == 1] := by
  unfold text
  rw [Nat.digits_def' (by omega) hx]
  simp

def tstep (s : ℕ × List Bool) : ℕ × List Bool := if s.1 = 0 then s else (s.1 / 2, (s.1 % 2 == 1) :: s.2)

theorem text_iter : ∀ (fuel x : ℕ) (acc : List Bool), x ≤ fuel → (tstep^[fuel] (x, acc)).2 = text x ++ acc := by
  intro fuel
  induction fuel with
  | zero => intro x acc h; obtain rfl : x = 0 := by omega
            simp [text_zero]
  | succ fuel ih =>
    intro x acc h
    rw [Function.iterate_succ_apply]
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · have e : tstep (0, acc) = (0, acc) := by simp [tstep]
      rw [e, ih 0 acc (by omega)]
    · have e : tstep (x, acc) = (x / 2, (x % 2 == 1) :: acc) := by simp [tstep, hx.ne']
      rw [e, ih _ _ (by omega), text_pos hx]; simp

theorem text_prim : Primrec text := by
  have st : Primrec tstep :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) Primrec.id
      ((Primrec.nat_div.comp Primrec.fst (Primrec.const 2)).pair (Primrec.list_cons.comp
        (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)) (Primrec.const 1)) Primrec.snd))
  have h : Primrec fun x : ℕ => (fun s => tstep s)^[x] (x, ([] : List Bool)) :=
    Primrec.nat_iterate Primrec.id (Primrec.id.pair (Primrec.const [])) (st.comp Primrec.snd)
  exact (Primrec.snd.comp h).of_eq fun x => by simpa using text_iter x x [] le_rfl

/-- the number of the text `w` -/
def num (w : List Bool) : ℕ := w.foldl (fun a b => 2 * a + cond b 1 0) 0

theorem num_fold : ∀ (w : List Bool) (a : ℕ), 1 ≤ a →
    text (w.foldl (fun a b => 2 * a + cond b 1 0) a) = text a ++ w ∧
    a * 2 ^ w.length ≤ w.foldl (fun a b => 2 * a + cond b 1 0) a ∧
    w.foldl (fun a b => 2 * a + cond b 1 0) a < (a + 1) * 2 ^ w.length := by
  intro w
  induction w with
  | nil => intro a _; simp
  | cons b w ih =>
    intro a ha
    obtain ⟨h1, h2, h3⟩ := ih (2 * a + cond b 1 0) (by omega)
    rw [List.foldl_cons, List.length_cons, pow_succ']
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, text_pos (by omega)]
      cases b <;> simp <;> congr 2 <;> omega
    · refine le_trans ?_ h2
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    · refine lt_of_lt_of_le h3 ?_
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by cases b <;> simp <;> omega)

theorem num_spec {w : List Bool} (h : w.head? = some true) :
    text (num w) = w ∧ 2 ^ (w.length - 1) ≤ num w ∧ num w < 2 ^ w.length := by
  cases w with
  | nil => simp at h
  | cons b w =>
    obtain rfl : b = true := by simpa using h
    obtain ⟨h1, h2, h3⟩ := num_fold w 1 le_rfl
    have e : num (true :: w) = w.foldl (fun a b => 2 * a + cond b 1 0) 1 := by simp [num]
    rw [e, h1, text_one]
    refine ⟨rfl, by simpa using h2, ?_⟩
    rw [List.length_cons, pow_succ]; omega

theorem num_prim : Primrec num :=
  Primrec.list_foldl (h := fun _ p => 2 * p.1 + cond p.2 1 0) Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
      (Primrec.cond (Primrec.snd.comp Primrec.snd) (Primrec.const 1) (Primrec.const 0)))

theorem replicate_prim (c : Cell) : Primrec fun m : ℕ => List.replicate m c :=
  (Primrec.list_map Primrec.list_range (Primrec.const c).to₂).of_eq fun m => by simp

theorem xRun_prim : Primrec fun p : ℕ × ℕ => xRun p.1 p.2 :=
  haltsBy_prim.comp ((text_prim.comp Primrec.fst).pair ((Primrec.const [Cell.tok]).pair Primrec.snd))

theorem finalRun_prim : Primrec fun p : ℕ × ℕ × ℕ => finalRun p.1 p.2.1 p.2.2 :=
  haltsBy_prim.comp ((text_prim.comp Primrec.fst).pair ((Primrec.list_cons.comp (Primrec.const Cell.spec)
    ((replicate_prim Cell.tok).comp (Primrec.fst.comp Primrec.snd))).pair (Primrec.snd.comp Primrec.snd)))

end PB
end M22x18
