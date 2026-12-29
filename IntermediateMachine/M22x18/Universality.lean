import IntermediateMachine.M22x18.Numbering
import IntermediateMachine.M22x18.Texts
/-! PART C: `Univ`. Assembly + primitive recursive texts. -/
namespace M22x18.Cop
open Mach Relation Function

/-! ### primitive recursive tools -/
section prim
variable {α σ : Type} [Primcodable α] [Primcodable σ]
theorem p_repl {f : α → ℕ} {g : α → σ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => List.replicate (f a) (g a) :=
  (Primrec.list_map (Primrec.list_range.comp hf) (hg.comp Primrec.fst).to₂).of_eq fun a => by simp [List.map_const']
/-- a function of two numbers, on a finite rectangle -/
theorem fin2 (f : ℕ → ℕ → σ) (d : σ) (A B : ℕ) : ∃ g : ℕ → ℕ → σ, Primrec₂ g ∧ ∀ h < A, ∀ a < B, g h a = f h a := by
  refine ⟨fun h a => (((List.range A).map fun h => (List.range B).map (f h)).getD h []).getD a d, ?_, fun h hh a ha => ?_⟩
  · exact (Primrec.list_getD d).comp ((Primrec.list_getD []).comp (Primrec.const _) Primrec.fst) Primrec.snd
  · simp [List.getD, hh, ha]

/-- the text is primitive recursive as soon as the data are -/
theorem txt_prim (P : α → PS) (M : ℕ) (hM : ∀ y, (P y).M = M) (hr : Primrec fun y => (P y).r) (hw : Primrec₂ fun y a => (P y).wt a)
    (W' : α → ℕ × ℕ → List ℕ) (hW : Primrec₂ W') (e : ∀ y, ∀ h < M, ∀ a, W' y (h, a) = (P y).W h a) : Primrec fun y => (P y).txt := by
  have om : Primrec₂ fun y a => (P y).om a := by
    have m : Primrec fun z : α × ℕ => (P z.1).wt z.2 % M := Primrec.nat_mod.comp hw (Primrec.const M)
    refine (Primrec.ite (Primrec.eq.comp m (Primrec.const 0)) (Primrec.const M) m).of_eq fun z => ?_
    simp only [PS.om, hM]
  have r2 : Primrec fun y => (P y).r + 2 := Primrec.nat_add.comp hr (Primrec.const 2)
  have code : Primrec₂ fun y a => (P y).code a := by
    refine Primrec.list_append.comp (p_repl (Primrec.nat_add.comp Primrec.snd (Primrec.const 2)) (Primrec.const false))
      (Primrec.list_cons.comp (Primrec.const true) (p_repl (Primrec.nat_sub.comp (Primrec.nat_mul.comp (r2.comp Primrec.fst) om)
        (Primrec.nat_add.comp Primrec.snd (Primrec.const 3))) (Primrec.const false)))
  let app' : α → ℕ → List Bool := fun y p => if p = 0 then (P y).code 0 else if p = 1 then (P y).code 1 else
    if p % ((P y).r + 2) < 2 then [] else (W' y (p / ((P y).r + 2), p % ((P y).r + 2) - 2)).flatMap (P y).code
  have hq : Primrec fun z : α × ℕ => z.2 % ((P z.1).r + 2) := Primrec.nat_mod.comp Primrec.snd (r2.comp Primrec.fst)
  have hd : Primrec fun z : α × ℕ => z.2 / ((P z.1).r + 2) := Primrec.nat_div.comp Primrec.snd (r2.comp Primrec.fst)
  have app : Primrec₂ app' := by
    refine Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (code.comp Primrec.fst (Primrec.const 0))
      (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 1)) (code.comp Primrec.fst (Primrec.const 1))
      (Primrec.ite (Primrec.nat_lt.comp hq (Primrec.const 2)) (Primrec.const []) ?_))
    exact Primrec.list_flatMap (hW.comp Primrec.fst (hd.pair (Primrec.nat_sub.comp hq (Primrec.const 2))))
      (code.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  have bl : Primrec bloc := by
    refine Primrec.list_flatMap Primrec.id (Primrec.list_append.comp (Primrec.list_flatMap Primrec.snd
      (Primrec.list_cons.comp (Primrec.const true) (Primrec.list_cons.comp Primrec.snd (Primrec.const []))).to₂) (Primrec.const [false])).to₂
  refine (bl.comp (Primrec.list_map (Primrec.list_range.comp (Primrec.nat_mul.comp (Primrec.const M) r2)) app)).of_eq fun y => ?_
  rw [PS.txt, hM]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  have hp' : p / ((P y).r + 2) < M := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact List.mem_range.1 hp)
  simp only [app', PS.app, e y _ hp']
end prim

/-! ### the initial data -/
section donnees
variable {n k : ℕ} (m : Fin k) (y : Fin n → Fin k)
abbrev q0 : ℕ := mk 1 1 0
theorem q0_pos : 1 ≤ q0 := by
  have := Nat.left_le_pair 1 (Nat.pair 1 0); exact this
def dl (Y : List.Vector ℕ n) : List (Fin (k + 1)) :=
  List.replicate q0 m.succ ++ (List.finRange n).flatMap fun i => List.replicate (Y.get i) (y i).succ
theorem dl_prim : Primrec (dl m y) := by
  refine Primrec.list_append.comp (Primrec.const _) (Primrec.list_flatMap (Primrec.const _) ?_)
  exact p_repl (Primrec.vector_get.comp Primrec.fst Primrec.snd) ((Primrec.dom_finite fun i => (y i).succ).comp Primrec.snd)
theorem sum_get (Y : List.Vector ℕ n) : ((List.finRange n).map Y.get).sum = Y.toList.sum := by
  have h : Y.toList = List.ofFn Y.get := by rw [← List.Vector.toList_ofFn, List.Vector.ofFn_get]
  rw [h, List.ofFn_eq_map]
theorem dl_len (Y : List.Vector ℕ n) : (dl m y Y).length = q0 + Y.toList.sum := by
  rw [← sum_get]; simp [dl, List.length_flatMap]
theorem dl_ne (Y : List.Vector ℕ n) : ∀ d ∈ dl m y Y, d ≠ 0 := by
  intro d hd
  simp only [dl, List.mem_append, List.mem_replicate, List.mem_flatMap] at hd
  rcases hd with ⟨_, rfl⟩ | ⟨i, _, _, rfl⟩ <;> exact Fin.succ_ne_zero _
theorem count_m (hy : ∀ i, y i ≠ m) (Y : List.Vector ℕ n) : (dl m y Y).count m.succ = q0 := by
  rw [dl, List.count_append, List.count_replicate_self, List.count_eq_zero.2, Nat.add_zero]
  simp only [List.mem_flatMap, List.mem_replicate, not_exists, not_and]
  intro i _ _ h; exact hy i (Fin.succ_injective _ h).symm
theorem count_y (hy : ∀ i, y i ≠ m) (inj : Injective y) (Y : List.Vector ℕ n) (i : Fin n) : (dl m y Y).count (y i).succ = Y.get i := by
  have a : (List.replicate q0 m.succ).count (y i).succ = 0 := by
    rw [List.count_eq_zero, List.mem_replicate]; rintro ⟨_, h⟩; exact hy i (Fin.succ_injective _ h)
  have b : ∀ l : List (Fin n), l.Nodup → (l.flatMap fun j => List.replicate (Y.get j) (y j).succ).count (y i).succ = if i ∈ l then Y.get i else 0 := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
      intro h
      rw [List.nodup_cons] at h
      rw [List.flatMap_cons, List.count_append, ih h.2, List.count_replicate]
      by_cases e : j = i
      · subst e; simp [h.1]
      · have e1 : ¬ (y j).succ = (y i).succ := fun h => e (inj (Fin.succ_injective _ h))
        have e2 : ¬ i = j := fun h => e h.symm
        simp [e1, e2]
  rw [dl, List.count_append, a, b _ (List.nodup_finRange n)]; simp
end donnees

theorem univ' (hA : PartieA) : Univ := by
  intro n R hR
  -- the machine
  obtain ⟨k, S, _, δ, s0, m, y, hy, inj, hm⟩ := machine (fun Y c t => ∃ t' < t, R (Y, c, t')) (by
      have h : PrimrecRel fun (t' : ℕ) (z : List.Vector ℕ n × ℕ) => R (z.1, z.2, t') :=
        hR.comp ((Primrec.fst.comp Primrec.snd).pair ((Primrec.snd.comp Primrec.snd).pair Primrec.fst))
      have h2 := h.exists_mem_list
      have h3 : Primrec fun z : List.Vector ℕ n × ℕ × ℕ => (z.1, z.2.1) := Primrec.fst.pair (Primrec.fst.comp Primrec.snd)
      exact (h2.comp (Primrec.list_range.comp (Primrec.snd.comp Primrec.snd)) h3).of_eq fun z => by simp)
    (fun Y c t ⟨t', a, b⟩ => ⟨t', by omega, b⟩)
  obtain ⟨L, c1, c2, hL, cod, hc, h0⟩ := exists_cod S k
  obtain ⟨F, np, hF⟩ := exists_num S k
  have : NeZero L := ⟨by omega⟩
  let φ : G (bt k) L ≃+ ZMod (2 * (bt k * L)) :=
    (((ZMod.chineseRemainder c1).trans (RingEquiv.prodCongr (RingEquiv.refl _) (ZMod.chineseRemainder c2))).symm).toAddEquiv
  let σ : Bool → List.Vector ℕ n → Sys S k (bt k) L := fun b Y =>
    ⟨δ, cod, fun j => (dl m y Y).getD j m.succ, (dl m y Y).length - 1, s0, b⟩
  let P : Bool → List.Vector ℕ n → PS := fun b Y => psy np φ (σ b Y) F
  have wf : ∀ b Y, (P b Y).WF := fun b Y => psy_WF φ (σ b Y) hF
  have hβ : k < bt k := by simp only [bt]; omega
  have q0p := q0_pos
  have hr : ∀ b Y, (P b Y).r = 2 + 2 * (F + (q0 + Y.toList.sum)) := fun b Y => by
    simp only [P, psy, σ, dl_len]; omega
  -- loading
  have hlen : ∀ b Y, (σ b Y).m + 1 = (dl m y Y).length := fun b Y => by simp only [σ, dl_len]; omega
  have hmap : ∀ b Y, (List.range ((σ b Y).m + 1)).map (σ b Y).D = dl m y Y := by
    intro b Y
    rw [hlen]
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [σ, List.getD, h2]
  have hD : ∀ b Y i, i ≤ (σ b Y).m → (σ b Y).D i ≠ 0 := by
    intro b Y i hi
    refine dl_ne m y Y _ ?_
    rw [← hmap b Y]
    exact List.mem_map_of_mem (List.mem_range.2 (by omega))
  have hcount : ∀ b Y (i : Fin k), ((List.range ((σ b Y).m + 1)).map (σ b Y).D).count i.succ = (fun i : Fin k => (dl m y Y).count i.succ) i :=
    fun b Y i => by rw [hmap]
  have mach : ∀ Y s, 1 ≤ s → (Hal (kst δ) (s0, (fun i : Fin k => (dl m y Y).count i.succ), s) ↔ ∃ t, R (Y, s, t)) := by
    intro Y s hs
    rw [hm _ (count_m m y hy Y) s hs]
    have : (List.Vector.ofFn fun i => (dl m y Y).count (y i).succ) = Y := by
      rw [show (fun i => (dl m y Y).count (y i).succ) = Y.get from funext fun i => count_y m y hy inj Y i, List.Vector.ofFn_get]
    simp only [this]
    exact ⟨fun ⟨_, t, _, h⟩ => ⟨t, h⟩, fun ⟨t, h⟩ => ⟨t + 1, t, by omega, h⟩⟩
  have phi0 : (φ 0).val = 0 := by rw [map_zero, ZMod.val_zero]
  have hX : ∀ Y, (P true Y).Halts [0] 0 ↔ ∃ t, R (Y, 1, t) := by
    intro Y
    rw [← mach Y 1 le_rfl, ← depart_X (σ true Y) hc h0 hβ rfl _ (hD true Y) (hcount true Y), ← halts_im np φ (σ true Y) (F := F), phi0]
    rfl
  have hE : ∀ Y s, 1 ≤ s → ((P false Y).Halts (0 :: 1 :: List.replicate (s - 1) 0) 0 ↔ ∃ t, R (Y, s, t)) := by
    intro Y s hs
    rw [← mach Y s hs, ← depart_fin (σ false Y) hc h0 hβ rfl _ (hD false Y) (hcount false Y) hs, ← halts_im np φ (σ false Y) (F := F), phi0]
    simp only [List.map_cons, List.map_replicate]
    rfl
  -- primitive recursiveness
  have hdl := dl_prim m y
  have npI : ∀ q, ¬ q < F → np.symm q = .I (q - F) := fun q h => by rw [Equiv.symm_apply_eq, hF]; omega
  have npN : ∀ q, q < F → ∀ j, np.symm q ≠ .I j := fun q h => not_I hF (by rwa [np.apply_symm_apply])
  have prim : ∀ b, Primrec fun Y => (P b Y).txt := by
    intro b
    let Y0 : List.Vector ℕ n := List.Vector.replicate n 0
    have hlenP : Primrec fun Y => (dl m y Y).length := Primrec.list_length.comp hdl
    have hq : Primrec fun a : ℕ => (a - 2) / 2 := Primrec.nat_div.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 2)) (Primrec.const 2)
    have hpar : PrimrecPred fun a : ℕ => (a - 2) % 2 = 0 :=
      Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 2)) (Primrec.const 2)) (Primrec.const 0)
    have hj : Primrec fun a : ℕ => (a - 2) / 2 - F := Primrec.nat_sub.comp hq (Primrec.const F)
    have hDP : Primrec₂ fun (Y : List.Vector ℕ n) (a : ℕ) => (dl m y Y).getD ((a - 2) / 2 - F) m.succ :=
      (Primrec.list_getD m.succ).comp (hdl.comp Primrec.fst) (hj.comp Primrec.snd)
    have hbig : PrimrecPred fun a : ℕ => a < 2 + 2 * F := Primrec.nat_lt.comp Primrec.id (Primrec.const _)
    -- weights
    obtain ⟨gw, gw1, gw2⟩ := fin2 (fun _ a => (P b Y0).wt a) 0 1 (2 + 2 * F)
    let u : Fin (k + 1) → ℕ := fun d => (φ (0, 0, cod (.push d))).val
    let u' : Fin (k + 1) → ℕ := fun d => (φ (-(0, 0, cod (.push d)))).val
    have hw : Primrec₂ fun Y a => (P b Y).wt a := by
      refine (Primrec.ite (hbig.comp Primrec.snd) (gw1.comp (Primrec.const 0) Primrec.snd) (Primrec.ite (hpar.comp Primrec.snd)
        ((Primrec.dom_finite u).comp hDP) ((Primrec.dom_finite u').comp hDP))).of_eq ?_
      rintro ⟨Y, a⟩
      dsimp only
      split
      · next h =>
        rw [gw2 0 (by omega) a h]
        match a, h with
        | 0, _ => rfl
        | 1, _ => rfl
        | a + 2, h =>
          have h' := npN (a / 2) (by omega)
          simp only [P, psy, dec']
          split <;> (cases e : np.symm (a / 2) <;> first | rfl | exact absurd e (h' _))
      · next h =>
        obtain ⟨a, rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
        have h' := npI (a / 2) (by omega)
        simp only [P, psy, dec', Nat.add_sub_cancel]
        split
        · rw [h']; rfl
        · rw [h']; simp only [Sys.l, Sys.lp, eps, add_zero]; rfl
    -- emitted letters
    let C : List.Vector ℕ n → List ℕ := fun Y => (C0 (σ b Y)).map (enc np)
    have hC : Primrec C := by
      have a : Primrec fun Y => (dl m y Y).length - 1 := Primrec.nat_sub.comp hlenP (Primrec.const 1)
      have i1 : Primrec fun Y => 2 + 2 * (F + ((dl m y Y).length - 1)) :=
        Primrec.nat_add.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp (Primrec.const F) a))
      have i2 : Primrec fun Y => 3 + 2 * (F + ((dl m y Y).length - 1)) :=
        Primrec.nat_add.comp (Primrec.const 3) (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp (Primrec.const F) a))
      refine (Primrec.list_cons.comp i1 (Primrec.list_cons.comp (Primrec.const (enc np (.pl .Z))) (Primrec.list_cons.comp (Primrec.const (enc np (.ht .Z)))
        (Primrec.list_cons.comp i2 (Primrec.const []))))).of_eq fun Y => ?_
      simp [C, C0, dbl, mir, enc, hF, σ]
    obtain ⟨gW, gW1, gW2⟩ := fin2 (fun h a => if a = 0 then (if b = true ∨ (φ.symm (h : ZMod (2 * (bt k * L)))).1 = 1 then [0] else []) else (P b Y0).W h a)
      [] (2 * (bt k * L)) (2 + 2 * F)
    let hd : ℕ → ℕ := fun a => if (a - 2) / 2 - F = 0 then np (.F s0) else F + ((a - 2) / 2 - F - 1)
    have hhd : Primrec hd := Primrec.ite (Primrec.eq.comp hj (Primrec.const 0)) (Primrec.const _)
      (Primrec.nat_add.comp (Primrec.const F) (Primrec.nat_sub.comp hj (Primrec.const 1)))
    let W' : List.Vector ℕ n → ℕ × ℕ → List ℕ := fun Y z =>
      if z.2 = 0 then (gW z.1 0).flatMap fun _ => C Y else if z.2 = 1 then C Y else
      if z.2 < 2 + 2 * F then gW z.1 z.2 else if (z.2 - 2) % 2 = 0 then
        (2 + 2 * hd z.2) :: List.replicate ((dl m y Y).getD ((z.2 - 2) / 2 - F) m.succ).val (enc np (.pl .y))
      else List.replicate ((dl m y Y).getD ((z.2 - 2) / 2 - F) m.succ).val (enc np (.ht .y)) ++ [3 + 2 * hd z.2]
    have hW : Primrec₂ W' := by
      have z1 : Primrec fun w : List.Vector ℕ n × ℕ × ℕ => w.2.1 := Primrec.fst.comp Primrec.snd
      have z2 : Primrec fun w : List.Vector ℕ n × ℕ × ℕ => w.2.2 := Primrec.snd.comp Primrec.snd
      have dv : Primrec fun w : List.Vector ℕ n × ℕ × ℕ => ((dl m y w.1).getD ((w.2.2 - 2) / 2 - F) m.succ).val :=
        (Primrec.dom_finite (fun d : Fin (k + 1) => d.val)).comp (hDP.comp Primrec.fst z2)
      have hd2 : Primrec fun w : List.Vector ℕ n × ℕ × ℕ => 2 * hd w.2.2 := Primrec.nat_mul.comp (Primrec.const 2) (hhd.comp z2)
      refine Primrec.ite (Primrec.eq.comp z2 (Primrec.const 0)) (Primrec.list_flatMap (gW1.comp z1 (Primrec.const 0)) (hC.comp (Primrec.fst.comp Primrec.fst)).to₂)
        (Primrec.ite (Primrec.eq.comp z2 (Primrec.const 1)) (hC.comp Primrec.fst)
        (Primrec.ite (hbig.comp z2) (gW1.comp z1 z2) (Primrec.ite (hpar.comp z2) ?_ ?_)))
      · exact Primrec.list_cons.comp (Primrec.nat_add.comp (Primrec.const 2) hd2) (p_repl dv (Primrec.const _))
      · exact Primrec.list_append.comp (p_repl dv (Primrec.const _)) (Primrec.list_cons.comp (Primrec.nat_add.comp (Primrec.const 3) hd2) (Primrec.const []))
    refine txt_prim (P b) (2 * (bt k * L)) (fun _ => rfl) ?_ hw W' hW ?_
    · refine (Primrec.nat_add.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp (Primrec.const F) hlenP))).of_eq fun Y => ?_
      rw [hr, dl_len]
    · intro Y h hh a
      match a with
      | 0 =>
        simp only [W', gW2 h hh 0 (by omega), ite_true, P, psy, dec', Sys.W, C]
        by_cases e : b = true ∨ (φ.symm (h : ZMod (2 * (bt k * L)))).1 = 1
        · have e' : (σ b Y).X = true ∨ (φ.symm (h : ZMod (2 * (bt k * L)))).1 = 1 := e
          rw [ite_eq_left e, ite_eq_left e']; simp
        · have e' : ¬ ((σ b Y).X = true ∨ (φ.symm (h : ZMod (2 * (bt k * L)))).1 = 1) := e
          rw [ite_eq_right e, ite_eq_right e']; simp
      | 1 => rfl
      | a + 2 =>
        simp only [W', Nat.add_sub_cancel]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        by_cases ha : a + 2 < 2 + 2 * F
        · rw [ite_eq_left ha, gW2 h hh _ ha, ite_eq_right (by omega)]
          have h' := npN (a / 2) (by omega)
          simp only [P, psy, dec']
          split <;> (cases e : np.symm (a / 2) <;> first | rfl | exact absurd e (h' _))
        · rw [ite_eq_right ha]
          have h' := npI (a / 2) (by omega)
          have key : np (if a / 2 - F = 0 then .F s0 else .I (a / 2 - F - 1)) = hd (a + 2) := by
            simp only [hd, Nat.add_sub_cancel]; split
            · rfl
            · rw [hF]
          simp only [P, psy, dec', h']
          split
          · simp only [Sys.W, Sys.wp, List.map_cons, List.map_replicate, enc, σ, key]
          · simp only [Sys.W, Sys.wp, mir, List.reverse_cons, List.reverse_replicate, List.map_append, List.map_cons, List.map_nil, List.map_replicate, enc, σ, key]
  -- length
  let A := 2 * F + 2 * q0 + 4
  let M := 2 * (bt k * L)
  refine ⟨fun b Y => (P b Y).txt, M * A * (1 + 2 * (bt k + 4 + 1) * (A * M)), prim, fun b Y => (hA _ (wf b Y)).head, fun b Y => ⟨?_, ?_⟩,
    fun Y => (hA _ (wf true Y)).x.trans (hX Y), fun Y s hs => ((hA _ (wf false Y)).fin s hs).trans (hE Y s hs)⟩
  · have := (hA _ (wf b Y)).ge; rw [hr] at this; show _ ≤ (P b Y).txt.length; omega
  · have h1 := (hA _ (wf b Y)).le (bt k + 4) fun h _ a _ => psy_len φ (σ b Y) h a
    refine h1.trans ?_
    set s := Y.toList.sum
    have h2 : (P b Y).r + 2 ≤ A * (s + 1) := by
      rw [hr]
      have : A * (s + 1) = 2 * F * s + 2 * q0 * s + 4 * s + A := by simp only [A]; ring
      have := Nat.zero_le (2 * F * s); have := Nat.zero_le (2 * q0 * s)
      simp only [A] at *; omega
    calc M * ((P b Y).r + 2) * (1 + 2 * (bt k + 4 + 1) * (((P b Y).r + 2) * M))
        ≤ M * (A * (s + 1)) * (1 * (s + 1) + 2 * (bt k + 4 + 1) * ((A * (s + 1)) * M)) := by gcongr; omega
      _ = M * A * (1 + 2 * (bt k + 4 + 1) * (A * M)) * (s + 1) ^ 2 := by ring
end M22x18.Cop
theorem M22x18.univ : M22x18.Univ := M22x18.Cop.univ' M22x18.partieA
