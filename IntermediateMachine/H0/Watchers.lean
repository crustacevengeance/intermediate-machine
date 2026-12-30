import IntermediateMachine.H0.Programs
import IntermediateMachine.H0.Degree
/-! The watchers of Omega: a number `4^l + i` is written `(1 d d)^l 0`, so it costs `3 l + 1` bits. -/
namespace H0
open StateTransition Relation

/-- State of the loop, with the number `z` read so far. -/
def WLoop (C : Tm) (z : ℕ) (s : State) : Prop := ∃ r x n, s = (wA C, [r, x, n]) ∧ T0 r .R ∧ T0 x (wA C) ∧ RepN z n

theorem w_start (C : Tm) : ∃ s, RT (wU C, [.R]) 2 s ∧ WLoop C 1 s := by
  refine ⟨(wA C, [?r, ?x, ?n]), ?e, ?r, ?x, ?n, rfl, ?a, ?b, ?c⟩
  case e => unfold wU; tk; exact .refl _
  case a => exact .rfl
  case b => intro s; tk; exact .refl _
  case c => exact repN_succ (N := .K) (fun s => by skh) repN_zero

theorem RepN.of_state {n N F A} (h : ∀ s, Rn (N, s) (F, A :: s)) (hF : RepN n (F ⬝ A)) : RepN n N := by
  cases n with
  | zero =>
    intro a b s
    refine (h _).trans ?_
    rcases (hF a b s).cases_head with e | ⟨c, e, k⟩
    · cases e
    · cases e; exact k
  | succ n =>
    intro a b s
    obtain ⟨B, k, p, hp, rfl⟩ := hF a b s
    refine .trans (h _) ⟨_, ?_, p, hp, rfl⟩
    rcases k.cases_head with e | ⟨c, e, k⟩
    · have := congrArg (fun x : State => x.2.length) e; simp at this
    · cases e; exact k

/-- end of a round -/
macro "wq" hx:ident hr:ident hd:ident : tactic => `(tactic| (
  refine ⟨(wA _, [?r2, ?x2, ?n2]), ?e2, ?r2, ?x2, ?n2, rfl, ?a2, ?b2, ?c2⟩
  case e2 => simp only [cond]; tk; refine ($hx _).zero ?_; exact .refl _
  case a2 => intro s; tk; exact $hr s
  case b2 => intro s; tk; exact $hx s
  case c2 => refine $hd _ _ fun s => ?_; skh; exact r_refl))

/-- One round of the loop: the flag, then two bits. -/
theorem w_round {C z s} (h : WLoop C z s) : ∃ D P, RT s 12 (.R, [D, P]) ∧
    (∃ L, RepL [z] L ∧ RT (D, []) 1 (C, [.K ⬝ .K, L])) ∧
    ∃ P0 P1, RT (P, []) 10 (.R, [P0, P1]) ∧ ∀ b1 : Bool, ∃ Q0 Q1, RT (cond b1 P1 P0, []) 10 (.R, [Q0, Q1]) ∧
      ∀ b2 : Bool, ∃ s', RT (cond b2 Q1 Q0, []) 8 s' ∧ WLoop C (4 * z + 2 * b1.toNat + b2.toNat) s' := by
  obtain ⟨r, x, n, rfl, hr, hx, hn⟩ := h
  refine ⟨?D, ?P, ?a, ⟨?L, ?b, ?c⟩, ?P0, ?P1, ?d, fun b1 => ?f⟩
  case a => unfold wA wG; tk; refine (hr _).zero ?_; exact .refl _
  case c => tk; exact .refl _
  case b =>
    refine repL_cons (N := ?N1) (V := ?V1) ?e1 ?f1 ?g1
    case e1 => intro s; skh
    · exact hn.le fun s => by skh
    · exact repL_nil.le fun s => by skh
  case d => tk; refine (hr _).zero ?_; exact .refl _
  have hd : ∀ (b1 b2 : Bool) {N}, (∀ s, Rn (N, s) (dg b2, dg b1 ⬝ n :: s)) → RepN (4 * z + 2 * b1.toNat + b2.toNat) N := by
    intro b1 b2 N h
    have := rep_dg b2 (rep_dg b1 hn)
    rw [show 2 * (2 * z + b1.toNat) + b2.toNat = 4 * z + 2 * b1.toNat + b2.toNat by ring] at this
    refine RepN.of_state h this
  cases b1
  · refine ⟨?Q0, ?Q1, ?g, fun b2 => ?i⟩
    case g => simp only [cond]; tk; refine (hr _).zero ?_; exact .refl _
    case i => cases b2 <;> wq hx hr hd
  · refine ⟨?Q2, ?Q3, ?g2, fun b2 => ?i2⟩
    case g2 => simp only [cond]; tk; refine (hr _).zero ?_; exact .refl _
    case i2 => cases b2 <;> wq hx hr hd

/-! ### The words -/
def zs (n : ℕ) : List Bool := List.replicate n false
/-- One digit in base 4, with the bits eaten by the computation. -/
def rnd (d : ℕ) : List Bool :=
  true :: (zs 10 ++ (decide (d / 2 % 2 = 1) :: (zs 10 ++ (decide (d % 2 = 1) :: (zs 8 ++ zs 12)))))
def digs (l i : ℕ) : List Bool := (List.range l).flatMap fun k => rnd (i / 4 ^ (l - 1 - k) % 4)
/-- The word of the watcher `i` at level `l`, for the machine code `C`. -/
def wcode (C : Tm) (l i : ℕ) : List Bool := text (wU C) ++ (zs 2 ++ (zs 12 ++ (digs l i ++ [false])))

theorem digs_succ (l i) : digs (l + 1) i = digs l (i / 4) ++ rnd (i % 4) := by
  unfold digs
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
  congr 1
  · refine List.flatMap_congr fun k hk => ?_
    have := List.mem_range.1 hk
    rw [Nat.div_div_eq_div_mul, ← pow_succ', show l + 1 - 1 - k = l - 1 - k + 1 by omega]
  · simp

/-- The loop waits for a flag. -/
def WF (C : Tm) (z : ℕ) (st : State) : Prop := ∃ s, WLoop C z s ∧ RT s 12 st ∧
  ∃ D P, st = (.R, [D, P]) ∧ (∃ L, RepL [z] L ∧ RT (D, []) 1 (C, [.K ⬝ .K, L])) ∧
    ∃ P0 P1, RT (P, []) 10 (.R, [P0, P1]) ∧ ∀ b1 : Bool, ∃ Q0 Q1, RT (cond b1 P1 P0, []) 10 (.R, [Q0, Q1]) ∧
      ∀ b2 : Bool, ∃ s', RT (cond b2 Q1 Q0, []) 8 s' ∧ WLoop C (4 * z + 2 * b1.toNat + b2.toNat) s'
theorem wf_of_loop {C z s} (h : WLoop C z s) : ∃ st, RT s 12 st ∧ WF C z st := by
  obtain ⟨D, P, h1, h2, h3⟩ := w_round h
  exact ⟨_, h1, s, h, h1, D, P, rfl, h2, h3⟩

/-- `s` goes to `s'` while it eats the word `u`, and reads `r` of its bits. -/
def Goes (s : State) (u : List Bool) (r : ℕ) (s' : State) : Prop :=
  (∀ w q, Path s' w q → Path s (u ++ w) (r + q)) ∧ (∀ w, Halts s (u ++ w) → Halts s' w)
theorem Goes.trans {a b c u v p q} (h : Goes a u p b) (h' : Goes b v q c) : Goes a (u ++ v) (p + q) c :=
  ⟨fun w r hw => by rw [List.append_assoc, Nat.add_assoc]; exact h.1 _ _ (h'.1 _ _ hw),
   fun w hw => h'.2 _ (h.2 _ (by rwa [List.append_assoc] at hw))⟩
theorem RT.goes {s k s'} (h : RT s k s') : Goes s (zs k) 0 s' :=
  ⟨fun w q hw => by rw [Nat.zero_add]; exact h.path hw _ (by simp [zs]), fun w hw => (h.halts_append (by simp [zs])).1 hw⟩
theorem goes_read (x y p) (b : Bool) : Goes (.R, x :: y :: p) [b] 1 (cond b y x, p) := by
  have e : cond b (y, p) (x, p) = (cond b y x, p) := by cases b <;> rfl
  refine ⟨fun w q hw => ?_, fun w hw => ?_⟩
  · rw [Nat.add_comm]; exact .read (s0 := (x, p)) (s1 := (y, p)) rfl (by rwa [e])
  · obtain ⟨_, _, h1, h2⟩ := (halts_read (s0 := (x, p)) (s1 := (y, p)) rfl).1 hw
    cases h1; rwa [e] at h2

theorem wf_round {C z st} (h : WF C z st) {d : ℕ} (hd : d < 4) : ∃ st', WF C (4 * z + d) st' ∧ Goes st (rnd d) 3 st' := by
  obtain ⟨_, _, _, D, P, rfl, _, P0, P1, h1, h2⟩ := h
  obtain ⟨Q0, Q1, h3, h4⟩ := h2 (decide (d / 2 % 2 = 1))
  obtain ⟨s', h5, h6⟩ := h4 (decide (d % 2 = 1))
  obtain ⟨st', h7, h8⟩ := wf_of_loop h6
  refine ⟨st', ?_, ?_⟩
  · have : 4 * z + 2 * (decide (d / 2 % 2 = 1)).toNat + (decide (d % 2 = 1)).toNat = 4 * z + d := by
      interval_cases d <;> simp
    rwa [this] at h8
  · exact (goes_read D P [] true).trans (h1.goes.trans ((goes_read P0 P1 [] _).trans (h3.goes.trans
      ((goes_read Q0 Q1 [] _).trans (h5.goes.trans h7.goes)))))
theorem wf_digs {C st} (h : WF C 1 st) : ∀ l i, i < 4 ^ l → ∃ st', WF C (4 ^ l + i) st' ∧ Goes st (digs l i) (3 * l) st' := by
  intro l
  induction l with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by simpa using hi
    exact ⟨st, h, fun w q hw => by simpa [digs] using hw, fun w hw => by simpa [digs] using hw⟩
  | succ l ih =>
    intro i hi
    rw [pow_succ] at hi
    obtain ⟨s1, h1, h2⟩ := ih (i / 4) (by omega)
    obtain ⟨s2, h3, h4⟩ := wf_round h1 (Nat.mod_lt i (show 0 < 4 by norm_num))
    refine ⟨s2, ?_, ?_⟩
    · rwa [show 4 * (4 ^ l + i / 4) + i % 4 = 4 ^ (l + 1) + i by rw [pow_succ]; omega] at h3
    · rw [digs_succ]; exact h2.trans h4

open Turing.ToPartrec in
theorem wcode_run (c : Code) {l i : ℕ} (hi : i < 4 ^ l) : ∃ L, RepL [4 ^ l + i] L ∧
    ∃ u, wcode (cmp c) l i = text (wU (cmp c)) ++ u ∧ u ≠ [] ∧ Goes (wU (cmp c), [.R]) (u ++ [false]) (3 * l + 1) (cmp c, [.K ⬝ .K, L]) := by
  obtain ⟨s, h1, h2⟩ := w_start (cmp c)
  obtain ⟨st, h3, h4⟩ := wf_of_loop h2
  obtain ⟨st', h5, h6⟩ := wf_digs h4 l i hi
  obtain ⟨_, _, _, D, P, rfl, ⟨L, h7, h8⟩, _⟩ := h5
  refine ⟨L, h7, _, rfl, by simp [zs], ?_⟩
  have := h1.goes.trans (h3.goes.trans (h6.trans ((goes_read D P [] false).trans h8.goes)))
  simpa [zs, List.append_assoc, Nat.add_comm] using this

theorem noR_cmp (c : Turing.ToPartrec.Code) : NoR (cmp c) := by
  induction c <;> simp_all [cmp, cZ, cS, cT, cC, cP, cA, cF, TH, SC, CN, I, NoR]
theorem noR_wU {C} (h : NoR C) : NoR (wU C) := by simp [wU, wA, wG, Do, Du, DL, SC, CN, I, NoR, h]

/-- every c.e. predicate is the domain of a code on the list `[z]` -/
theorem code_re1 {W : ℕ → Prop} (hW : REPred W) : ∃ c : Turing.ToPartrec.Code, ∀ z, (c.eval [z]).Dom ↔ W z := by
  have h : Partrec fun z : ℕ => (Part.assert (W z) fun _ => Part.some ()).map fun _ => 0 :=
    Partrec.map hW (Computable.const 0).to₂
  obtain ⟨c, hc⟩ := Turing.ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 h)
  refine ⟨c, fun z => ?_⟩
  have := hc ⟨[z], rfl⟩
  simp only at this
  rw [this]
  simp [List.Vector.head, Part.assert]

theorem zs_add (a b) : zs (a + b) = zs a ++ zs b := List.replicate_add ..
theorem pad_app (u : List Bool) (k t : ℕ) (h : u.length + k ≤ t) : ∃ v, pad u t = (u ++ zs k) ++ v := by
  refine ⟨((zs (t - k)).take (t - u.length - k)), ?_⟩
  unfold pad
  rw [show List.replicate t false = zs k ++ zs (t - k) by rw [← zs_add]; unfold zs; congr 1; omega, ← List.append_assoc,
    List.take_append, List.take_of_length_le (by simp [zs]; exact h)]
  congr 2; simp [zs]; omega
theorem pad_take (u : List Bool) (k t : ℕ) (h : t ≤ u.length + k) : pad u t = (u ++ zs k).take t := by
  unfold pad
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_take]
  split
  · rename_i hj
    by_cases hu : j < u.length
    · rw [List.getElem?_append_left hu, List.getElem?_append_left hu]
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      unfold zs
      rw [List.getElem?_replicate, List.getElem?_replicate, ite_eq_left (by omega), ite_eq_left (by omega)]
  · rfl

theorem rnd_prim : Primrec rnd := by
  have b : ∀ {f : ℕ → ℕ}, Primrec f → Primrec fun d => decide (f d % 2 = 1) := fun hf =>
    (Primrec.eq.comp (Primrec.nat_mod.comp hf (Primrec.const 2)) (Primrec.const 1)).decide
  have a : ∀ {f : ℕ → List Bool} (u : List Bool), Primrec f → Primrec fun d => u ++ f d := fun u hf =>
    Primrec.list_append.comp (Primrec.const u) hf
  exact Primrec.list_cons.comp (Primrec.const true) (a _ (Primrec.list_cons.comp
    (b (Primrec.nat_div.comp Primrec.id (Primrec.const 2))) (a _ (Primrec.list_cons.comp (b Primrec.id) (Primrec.const _)))))
theorem digs_prim : Primrec₂ digs := by
  have l : Primrec fun p : (ℕ × ℕ) × ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
  have i : Primrec fun p : (ℕ × ℕ) × ℕ => p.1.2 := Primrec.snd.comp Primrec.fst
  have h : Primrec fun p : (ℕ × ℕ) × ℕ => p.1.2 / 4 ^ (p.1.1 - 1 - p.2) % 4 :=
    Primrec.nat_mod.comp (Primrec.nat_div.comp i ((PoC.prim_pow 4).comp (Primrec.nat_sub.comp
      (Primrec.nat_sub.comp l (Primrec.const 1)) Primrec.snd))) (Primrec.const 4)
  have h2 : Primrec₂ fun (p : ℕ × ℕ) (k : ℕ) => rnd (p.2 / 4 ^ (p.1 - 1 - k) % 4) := rnd_prim.comp h
  exact Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst) h2

/-- The watchers exist. -/
theorem watch_exists : ∃ code c, Watch code c := by
  obtain ⟨e, he⟩ := PoC.watcher
  have hR : REPred fun z : ℕ => ∃ t, PoC.halts e z t :=
    PoC.re_exists (P := fun (z : ℕ) t => PoC.halts e z t)
      (PoC.halts_prim.comp (((Primrec.const e).pair Primrec.fst).pair Primrec.snd))
  obtain ⟨c, hc⟩ := code_re1 hR
  set U := wU (cmp c) with hU
  have nr : NoR U := noR_wU (noR_cmp c)
  -- a watcher that must stop has a finite path
  have good : ∀ l i, i < 4 ^ l → i ≤ PoC.om l → ∃ u k, wcode (cmp c) l i = text U ++ u ∧ u ≠ [] ∧
      Path (U, [.R]) (u ++ zs k) (3 * l + 1) := by
    intro l i hi ho
    obtain ⟨L, h1, u, h2, h3, h4⟩ := wcode_run c hi
    have hd : (c.eval [4 ^ l + i]).Dom := (hc _).2 ((he l i hi).2 ho)
    obtain ⟨k, hk⟩ := rt_of_reaches (cmp_final c h1 hd)
    refine ⟨u, 1 + k, h2, h3, ?_⟩
    have := h4.1 _ _ (hk.path (.stop rfl) (zs k) (by simp [zs]))
    rw [List.append_nil, Nat.add_zero, List.append_assoc] at this
    rwa [zs_add]
  have bad : ∀ l i t, i < 4 ^ l → E (pad (wcode (cmp c) l i) t) → i ≤ PoC.om l := by
    intro l i t hi hE
    obtain ⟨L, h1, u, h2, h3, h4⟩ := wcode_run c hi
    refine (he l i hi).1 ((hc _).1 ?_)
    rw [← cmp_dom c h1]
    have h5 := E.of_take t hE
    rw [h2, List.append_assoc, E_text U nr] at h5
    have h6 := (h5.append [false])
    rw [List.append_assoc, show List.replicate t false ++ [false] = [false] ++ List.replicate t false by
      rw [← List.replicate_succ', List.replicate_succ]; rfl, ← List.append_assoc] at h6
    exact dom_of_halts (h4.2 _ h6)
  refine ⟨wcode (cmp c), (text U).length + 1, ?_, fun l i hi => ⟨fun ⟨t, ht⟩ => bad l i t hi ht, fun ho => ?_⟩, ?_⟩
  · have a : ∀ {f : ℕ × ℕ → List Bool} (u : List Bool), Primrec f → Primrec fun d => u ++ f d := fun u hf =>
      Primrec.list_append.comp (Primrec.const u) hf
    exact a _ (a _ (a _ (Primrec.list_append.comp (digs_prim.comp Primrec.fst Primrec.snd) (Primrec.const _))))
  · obtain ⟨u, k, h1, h2, h3⟩ := good l i hi ho
    obtain ⟨v, hv⟩ := pad_app (wcode (cmp c) l i) k _ le_rfl
    refine ⟨(wcode (cmp c) l i).length + k, ?_⟩
    rw [hv, h1]
    refine E.append ?_ v
    rw [List.append_assoc, E_text U nr]; exact h3.halts
  · intro l i m t hi h1 h2
    obtain ⟨u, k, e1, h3, h4⟩ := good l i hi (bad l i t hi h1)
    have full : ∀ t, (text U).length + (u ++ zs k).length ≤ t → E (pad (wcode (cmp c) l i) t) := by
      intro t ht
      obtain ⟨v, hv⟩ := pad_app (wcode (cmp c) l i) k t (by rw [e1]; simp [zs] at ht ⊢; omega)
      rw [hv, e1]; refine E.append ?_ v
      rw [List.append_assoc, E_text U nr]; exact h4.halts
    have part : ∀ j < (u ++ zs k).length, ¬ E (pad (wcode (cmp c) l i) ((text U).length + j)) := by
      intro j hj hE
      rw [pad_take _ k _ (by rw [e1]; simp [zs] at hj ⊢; omega), e1, List.append_assoc, List.take_length_add_append,
        E_text U nr] at hE
      exact h4.exact j hj hE
    have hu : 0 < (u ++ zs k).length := by
      rw [List.length_append]; have := List.length_pos_iff.2 h3; omega
    have ht : (text U).length + (u ++ zs k).length ≤ t := by
      by_contra hc
      rcases Nat.lt_or_ge t (text U).length with g | g
      · exact part 0 hu (pad_mono (by omega) h1)
      · exact part (t - (text U).length) (by omega) (by rwa [Nat.add_sub_cancel' g])
    have hm : m < (text U).length + (u ++ zs k).length := by
      by_contra hc
      exact h2 (full m (by omega))
    have h5 := h4.cnt_late (max m (text U).length - (text U).length) (t - (text U).length) (by omega) (by omega)
    have h6 := cnt_prefix (text U) (t - (text U).length) (fun v => E v ∧ ¬ E (v.take (max m (text U).length)))
    rw [Nat.add_sub_cancel' (by omega)] at h6
    have h7 : cnt (t - (text U).length) (fun v => Halts (U, [.R]) v ∧
        ¬ Halts (U, [.R]) (v.take (max m (text U).length - (text U).length))) ≤ late m t := by
      refine le_trans (le_of_eq (cnt_congr fun v _ => ?_)) (h6.trans (late_anti (le_max_left _ _)))
      rw [E_text U nr, show max m (text U).length = (text U).length + (max m (text U).length - (text U).length) by omega,
        List.take_length_add_append, E_text U nr, Nat.add_sub_cancel_left]
    calc 2 ^ t = 2 ^ (text U).length * 2 ^ (t - (text U).length) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (text U).length * (2 ^ (3 * l + 1) * late m t) :=
        Nat.mul_le_mul_left _ (h5.trans (Nat.mul_le_mul_left _ h7))
      _ = 2 ^ (3 * l + ((text U).length + 1)) * late m t := by rw [← mul_assoc, ← pow_add]; congr 2; omega
end H0
