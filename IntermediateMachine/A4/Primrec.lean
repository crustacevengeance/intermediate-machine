import IntermediateMachine.A4.Machine
/-! `Mach.OK` for the tree machine: halting within `t` ticks is primitive recursive. Configurations are coded by numbers. -/
namespace A4
open Rows PoC

def Tm.enc : Tm → ℕ
  | .X => 0
  | .S => 1
  | .K => 2
  | .K1 a => 8 * a.enc + 3
  | .S1 a => 8 * a.enc + 4
  | .S2 a b => 8 * Nat.pair a.enc b.enc + 5
  | .app a b => 8 * Nat.pair a.enc b.enc + 6
  | .num a => 8 * a.enc + 7
def encS : List Fr → ℕ
  | [] => 0
  | .arg a :: s => 3 * Nat.pair a.enc (encS s) + 1
  | .s1 y z :: s => 3 * Nat.pair (Nat.pair y.enc z.enc) (encS s) + 2
  | .s2 v :: s => 3 * Nat.pair v.enc (encS s) + 3
/-- codes of `ap f x s` and `rt v s` -/
def cA (f x s : ℕ) : ℕ := 2 * Nat.pair (Nat.pair f x) s
def cR (v s : ℕ) : ℕ := 2 * Nat.pair v s + 1
def Cfg.enc : Cfg → ℕ
  | .ap f x s => cA f.enc x.enc (encS s)
  | .rt v s => cR v.enc (encS s)

/-- the micro-step on codes; the first component is the number of ticks, or 2 if the run has halted -/
def mdA (f x s : ℕ) : ℕ × ℕ :=
  if f = 0 then (0, cA x 2 (3 * Nat.pair 1 s + 1)) else
  if f = 1 then (0, cR (8 * x + 4) s) else
  if f = 2 then (0, cR (8 * x + 3) s) else
  if f % 8 = 3 then (0, cR (f / 8) s) else
  if f % 8 = 4 then (0, cR (8 * Nat.pair (f / 8) x + 5) s) else
  if f % 8 = 5 then (0, cA (f / 8).unpair.1 x (3 * Nat.pair (Nat.pair (f / 8).unpair.2 x) s + 2)) else
  if f % 8 = 6 then (0, cA (f / 8).unpair.1 (f / 8).unpair.2 (3 * Nat.pair x s + 1)) else
  (0, cA x (f / 8) s)
def mdR (n v s : ℕ) : ℕ × ℕ :=
  if s = 0 then (2, n) else
  if (s - 1) % 3 = 0 then (0, cA v ((s - 1) / 3).unpair.1 ((s - 1) / 3).unpair.2) else
  if (s - 1) % 3 = 1 then (0, cA ((s - 1) / 3).unpair.1.unpair.1 ((s - 1) / 3).unpair.1.unpair.2
    (3 * Nat.pair v ((s - 1) / 3).unpair.2 + 3)) else
  (1, cA ((s - 1) / 3).unpair.1 v ((s - 1) / 3).unpair.2)
def md (n : ℕ) : ℕ × ℕ :=
  if n % 2 = 0 then mdA (n / 2).unpair.1.unpair.1 (n / 2).unpair.1.unpair.2 (n / 2).unpair.2
  else mdR n (n / 2).unpair.1 (n / 2).unpair.2

theorem cA_div (f x s) : cA f x s % 2 = 0 ∧ cA f x s / 2 = Nat.pair (Nat.pair f x) s := by unfold cA; omega
theorem cR_div (v s) : cR v s % 2 = 1 ∧ cR v s / 2 = Nat.pair v s := by unfold cR; omega
theorem md_A (f x s) : md (cA f x s) = mdA f x s := by simp [md, cA_div]
theorem md_R (v s) : md (cR v s) = mdR (cR v s) v s := by simp [md, cR_div]

/-- the code of the result -/
def out (c : Cfg) : ℕ × ℕ := match micro c with
  | none => (2, c.enc)
  | some (d, c') => (d, c'.enc)
theorem md_enc (c : Cfg) : md c.enc = out c := by
  rcases c with ⟨f, x, s⟩ | ⟨v, s⟩
  · rw [Cfg.enc, md_A]
    cases f <;> simp [mdA, out, micro, Tm.enc, Cfg.enc, encS, Nat.mul_add_div]
  · rw [Cfg.enc, md_R]
    rcases s with _ | ⟨_ | _ | _, s⟩ <;>
      simp [mdR, out, micro, Cfg.enc, encS, Nat.mul_add_div]

/-- `free` and `next` on codes -/
def fc (n : ℕ) : ℕ := if (md n).1 = 0 then (md n).2 else n
def B (n : ℕ) : ℕ := 3 ^ (3 * n + 9)
def nc (n : ℕ) : ℕ := (md (fc^[B n] n)).2

theorem fc_enc (c : Cfg) : fc c.enc = (free c).enc := by
  unfold fc; rw [md_enc]
  rcases free_cases c with ⟨c', h, e⟩ | ⟨h | ⟨c', h⟩, e⟩ <;> simp [out, h, e]
theorem fc_iter (F : ℕ) : ∀ c : Cfg, fc^[F] c.enc = (free^[F] c).enc := by
  induction F with
  | zero => intro c; rfl
  | succ F ih => intro c; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, fc_enc, ih]
theorem nc_enc (c : Cfg) : nc c.enc = (next (fun c => B c.enc) c).enc := by
  unfold nc; rw [fc_iter, md_enc]
  unfold out next
  rcases h : micro (free^[B c.enc] c) with _ | ⟨d, c'⟩ <;> simp
theorem nc_iter (t : ℕ) : ∀ c : Cfg, nc^[t] c.enc = ((next fun c => B c.enc)^[t] c).enc := by
  induction t with
  | zero => intro c; rfl
  | succ t ih => intro c; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, nc_enc, ih]

/-! ### The bound -/
theorem size_enc (t : Tm) : t.size ≤ 4 * t.enc + 4 := by
  induction t with
  | X | S | K => simp [Tm.size, Tm.enc]
  | K1 a h | S1 a h | num a h => simp only [Tm.size, Tm.enc]; omega
  | S2 a b h1 h2 | app a b h1 h2 => have := Nat.add_le_pair a.enc b.enc; simp only [Tm.size, Tm.enc]; omega
theorem pk_enc : ∀ (s : List Fr) (n : ℕ), pk n s ≤ 3 ^ (n + 6 * encS s)
  | [], n => Nat.zero_le _
  | .arg a :: s, n => by
    have h1 := size_enc a
    have h2 := Nat.add_le_pair a.enc (encS s)
    have h3 := pk_enc s (n + a.size)
    have h4 : 3 ^ (n + a.size) ≤ 3 ^ (n + a.size + 6 * encS s) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5 := pow_step (show n + a.size + 6 * encS s + 1 ≤ n + 6 * encS (.arg a :: s) by simp only [encS]; omega)
    have := pow_pos3 (n + a.size + 6 * encS s)
    simp only [pk]; omega
  | .s1 y z :: s, n => by
    have h1 := size_enc y
    have h2 := size_enc z
    have h3 := Nat.add_le_pair y.enc z.enc
    have h4 := Nat.add_le_pair (Nat.pair y.enc z.enc) (encS s)
    have h5 := pow_step (show y.size + z.size + 1 ≤ n + 6 * encS (.s1 y z :: s) by simp only [encS]; omega)
    have := pow_pos3 (y.size + z.size)
    simp only [pk]; omega
  | .s2 _ :: _, _ => Nat.zero_le _
theorem pot_enc (c : Cfg) : pot c ≤ B c.enc := by
  rcases c with ⟨f, x, s⟩ | ⟨v, s⟩
  · have h1 := size_enc f
    have h2 := size_enc x
    have h3 := Nat.add_le_pair f.enc x.enc
    have h4 := Nat.add_le_pair (Nat.pair f.enc x.enc) (encS s)
    have h5 := pk_enc s (f.size + x.size)
    have h6 : 3 ^ (f.size + x.size) ≤ 3 ^ (f.size + x.size + 6 * encS s) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h7 := pow_step (show f.size + x.size + 6 * encS s + 1 ≤ 3 * (Cfg.ap f x s).enc + 9 by
      simp only [Cfg.enc, cA]; omega)
    have := pow_pos3 (f.size + x.size + 6 * encS s)
    unfold B; simp only [pot]; omega
  · have h1 := size_enc v
    have h4 := Nat.add_le_pair v.enc (encS s)
    refine (pk_enc s v.size).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    simp only [Cfg.enc, cR]; omega

theorem hw_code (c : Cfg) (t : ℕ) : HaltsWithin c t ↔ (md (fc^[B (nc^[t] c.enc)] (nc^[t] c.enc))).1 = 2 := by
  rw [hw_iff (F := fun c => B c.enc) pot_enc, nc_iter, fc_iter, md_enc]
  unfold out
  rcases h : micro _ with _ | ⟨d, c'⟩
  · simp
  · have := micro_tick h
    simp only [reduceCtorEq, false_iff]; omega

/-! ### Primitive recursiveness -/
section prim
variable {α : Type*} [Primcodable α] {a b c d : α → ℕ}
theorem p_ma (k r : ℕ) (h : Primrec a) : Primrec fun x => k * a x + r :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const k) h) (Primrec.const r)
theorem p_pair (h : Primrec a) (h' : Primrec b) : Primrec fun x => Nat.pair (a x) (b x) := Primrec₂.natPair.comp h h'
theorem p_cA (h1 : Primrec a) (h2 : Primrec b) (h3 : Primrec c) : Primrec fun x => cA (a x) (b x) (c x) :=
  Primrec.nat_mul.comp (Primrec.const 2) (p_pair (p_pair h1 h2) h3)
theorem p_cR (h1 : Primrec a) (h2 : Primrec b) : Primrec fun x => cR (a x) (b x) := p_ma 2 1 (p_pair h1 h2)
theorem p_u1 (h : Primrec a) : Primrec fun x => (a x).unpair.1 := Primrec.fst.comp (Primrec.unpair.comp h)
theorem p_u2 (h : Primrec a) : Primrec fun x => (a x).unpair.2 := Primrec.snd.comp (Primrec.unpair.comp h)
theorem p_div (k : ℕ) (h : Primrec a) : Primrec fun x => a x / k := Primrec.nat_div.comp h (Primrec.const k)
theorem p_eq (k : ℕ) (h : Primrec a) : PrimrecPred fun x => a x = k := Primrec.eq.comp h (Primrec.const k)
theorem p_mod (k r : ℕ) (h : Primrec a) : PrimrecPred fun x => a x % k = r :=
  Primrec.eq.comp (Primrec.nat_mod.comp h (Primrec.const k)) (Primrec.const r)
theorem p_d (k : ℕ) (h : Primrec a) : Primrec fun x => (k, a x) := (Primrec.const k).pair h

theorem mdA_prim (f : Primrec a) (x : Primrec b) (s : Primrec c) : Primrec fun q => mdA (a q) (b q) (c q) := by
  have g := p_div 8 f
  unfold mdA
  refine Primrec.ite (p_eq 0 f) (p_d 0 (p_cA x (Primrec.const 2) (p_ma 3 1 (p_pair (Primrec.const 1) s)))) ?_
  refine Primrec.ite (p_eq 1 f) (p_d 0 (p_cR (p_ma 8 4 x) s)) ?_
  refine Primrec.ite (p_eq 2 f) (p_d 0 (p_cR (p_ma 8 3 x) s)) ?_
  refine Primrec.ite (p_mod 8 3 f) (p_d 0 (p_cR g s)) ?_
  refine Primrec.ite (p_mod 8 4 f) (p_d 0 (p_cR (p_ma 8 5 (p_pair g x)) s)) ?_
  refine Primrec.ite (p_mod 8 5 f) (p_d 0 (p_cA (p_u1 g) x (p_ma 3 2 (p_pair (p_pair (p_u2 g) x) s)))) ?_
  exact Primrec.ite (p_mod 8 6 f) (p_d 0 (p_cA (p_u1 g) (p_u2 g) (p_ma 3 1 (p_pair x s)))) (p_d 0 (p_cA x g s))
theorem mdR_prim (n : Primrec d) (v : Primrec a) (s : Primrec b) : Primrec fun q => mdR (d q) (a q) (b q) := by
  have s1 : Primrec fun q => b q - 1 := Primrec.nat_sub.comp s (Primrec.const 1)
  have u := p_div 3 s1
  unfold mdR
  refine Primrec.ite (p_eq 0 s) (p_d 2 n) ?_
  refine Primrec.ite (p_mod 3 0 s1) (p_d 0 (p_cA v (p_u1 u) (p_u2 u))) ?_
  exact Primrec.ite (p_mod 3 1 s1) (p_d 0 (p_cA (p_u1 (p_u1 u)) (p_u2 (p_u1 u)) (p_ma 3 3 (p_pair v (p_u2 u)))))
    (p_d 1 (p_cA (p_u1 u) v (p_u2 u)))
theorem md_prim : Primrec md := by
  have h := p_div 2 (Primrec.id (α := ℕ))
  exact Primrec.ite (p_mod 2 0 Primrec.id) (mdA_prim (p_u1 (p_u1 h)) (p_u2 (p_u1 h)) (p_u2 h))
    (mdR_prim Primrec.id (p_u1 h) (p_u2 h))
theorem fc_prim : Primrec fc := Primrec.ite (p_eq 0 (Primrec.fst.comp md_prim)) (Primrec.snd.comp md_prim) Primrec.id
theorem B_prim : Primrec B := (prim_pow 3).comp (p_ma 3 9 Primrec.id)
theorem fi_prim : Primrec fun n => fc^[B n] n := Primrec.nat_iterate B_prim Primrec.id (fc_prim.comp Primrec.snd).to₂
theorem nc_prim : Primrec nc := Primrec.snd.comp (md_prim.comp fi_prim)

theorem haltsWithin_prim {e : α → Cfg} {T : α → ℕ} (he : Primrec fun a => (e a).enc) (hT : Primrec T) :
    PrimrecPred fun a => HaltsWithin (e a) (T a) := by
  have h1 : Primrec fun a => nc^[T a] (e a).enc := Primrec.nat_iterate hT he (nc_prim.comp Primrec.snd).to₂
  exact (p_eq 2 (Primrec.fst.comp (md_prim.comp (fi_prim.comp h1)))).of_eq fun a => (hw_code _ _).symm
end prim

theorem N_prim : Primrec fun j => (N j).enc := by
  refine (Primrec.nat_rec' (f := fun j : ℕ => j) (g := fun _ => 0) (h := fun _ p => 8 * p.2 + 7) Primrec.id (Primrec.const 0)
    (p_ma 8 7 (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun j => ?_
  induction j with
  | zero => rfl
  | succ j ih => simp only [N, Tm.enc] at *; rw [← ih]

/-! ### Reading -/
theorem readF_le (x : ℕ) : ∀ f n, (readF x f n).2 ≤ n := by
  intro f
  induction f with
  | zero => intro n; simp [readF]
  | succ f ih =>
    intro n
    cases n with
    | zero => simp [readF]
    | succ n =>
      have h1 := ih n
      have h2 := ih ((readF x f n).2 - 1)
      simp only [readF]; split <;> simp only <;> omega
theorem readF_fuel (x : ℕ) : ∀ f n, n ≤ f → readF x f n = readF x n n := by
  intro f
  induction f using Nat.strong_induction_on with
  | _ f ih =>
    intro n h
    cases n with
    | zero => cases f <;> rfl
    | succ n =>
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      have e1 := ih f (by omega) n (by omega)
      have l := readF_le x n n
      have e2 := ih f (by omega) ((readF x n n).2 - 1) (by omega)
      have e3 : readF x n ((readF x n n).2 - 1) = readF x ((readF x n n).2 - 1) ((readF x n n).2 - 1) :=
        ih n (by omega) _ (by omega)
      simp only [readF, e1, e2, e3]
theorem readF_succ (x n : ℕ) : readF x (n + 1) (n + 1) = if x.testBit n then
      (.app (readF x n n).1 (readF x ((readF x n n).2 - 1) ((readF x n n).2 - 1)).1,
        (readF x ((readF x n n).2 - 1) ((readF x n n).2 - 1)).2)
    else (.X, n + 1) := by
  have l := readF_le x n n
  have e := readF_fuel x n ((readF x n n).2 - 1) (by omega)
  simp only [readF, e]

/-- (code, depth, digits left) -/
def ptab (x n : ℕ) : ℕ × ℕ × ℕ := ((readF x n n).1.tm.enc, (readF x n n).1.depth, (readF x n n).2)
def pg (x : ℕ) (l : List (ℕ × ℕ × ℕ)) : ℕ × ℕ × ℕ :=
  if l.length = 0 then (0, 1, 0) else
  if x / 2 ^ (l.length - 1) % 2 = 1 then
    (8 * Nat.pair (l.getD (l.length - 1) (0, 0, 0)).1 (l.getD ((l.getD (l.length - 1) (0, 0, 0)).2.2 - 1) (0, 0, 0)).1 + 6,
      max (l.getD (l.length - 1) (0, 0, 0)).2.1 (l.getD ((l.getD (l.length - 1) (0, 0, 0)).2.2 - 1) (0, 0, 0)).2.1 + 1,
      (l.getD ((l.getD (l.length - 1) (0, 0, 0)).2.2 - 1) (0, 0, 0)).2.2)
  else (0, 1, l.length)
theorem pg_ptab (x n : ℕ) : pg x ((List.range n).map (ptab x)) = ptab x n := by
  have g : ∀ i, i < n → ((List.range n).map (ptab x)).getD i (0, 0, 0) = ptab x i := by
    intro i hi; simp [List.getD, hi]
  have tb : ∀ i, x.testBit i = true ↔ x / 2 ^ i % 2 = 1 := by
    intro i; rw [Nat.testBit_eq_decide_div_mod_eq]; simp
  cases n with
  | zero => rfl
  | succ n =>
    have l := readF_le x n n
    have g1 := g n (by omega)
    have g2 := g ((ptab x n).2.2 - 1) (by simp only [ptab]; omega)
    unfold pg
    rw [List.length_map, List.length_range, Nat.add_sub_cancel, g1, g2]
    rw [ptab.eq_1 x (n + 1), readF_succ]
    simp only [← tb, Nat.succ_ne_zero, ite_false, ptab]
    split <;> rfl
theorem pg_prim : Primrec₂ pg := by
  have x : Primrec fun p : ℕ × List (ℕ × ℕ × ℕ) => p.1 := Primrec.fst
  have l : Primrec fun p : ℕ × List (ℕ × ℕ × ℕ) => p.2 := Primrec.snd
  have len := Primrec.list_length.comp l
  have n := Primrec.nat_sub.comp len (Primrec.const 1)
  have gd : ∀ {i : ℕ × List (ℕ × ℕ × ℕ) → ℕ}, Primrec i →
      Primrec fun p : ℕ × List (ℕ × ℕ × ℕ) => p.2.getD (i p) (0, 0, 0) := fun hi =>
    (Primrec.list_getD (0, 0, 0)).comp l hi
  have a := gd n
  have b := gd (Primrec.nat_sub.comp (Primrec.snd.comp (Primrec.snd.comp a)) (Primrec.const 1))
  refine Primrec.ite (p_eq 0 len) (Primrec.const _) (Primrec.ite ?_ ?_ ((Primrec.const 0).pair ((Primrec.const 1).pair len)))
  · exact p_mod 2 1 (Primrec.nat_div.comp x ((prim_pow 2).comp n))
  · exact (p_ma 8 6 (p_pair (Primrec.fst.comp a) (Primrec.fst.comp b))).pair
      ((Primrec.succ.comp (Primrec.nat_max.comp (Primrec.fst.comp (Primrec.snd.comp a))
        (Primrec.fst.comp (Primrec.snd.comp b)))).pair (Primrec.snd.comp (Primrec.snd.comp b)))
theorem ptab_prim : Primrec₂ ptab :=
  Primrec.nat_strong_rec ptab (g := fun x l => some (pg x l)) (Primrec.option_some.comp pg_prim).to₂
    fun x n => congrArg some (pg_ptab x n)

/-- the tree read, if the text is correct -/
def tree (x : ℕ) : Tree := (readF x (lg x) (lg x)).1
def Ok (x : ℕ) : Prop := (readF x (lg x) (lg x)).2 = 1
theorem read_iff (x τ) : read x = some τ ↔ Ok x ∧ tree x = τ := by
  unfold read Ok tree; split <;> simp_all
theorem tab_prim : Primrec fun x => ptab x (lg x) := ptab_prim.comp Primrec.id lg_prim
theorem ok_prim : PrimrecPred Ok :=
  p_eq (a := fun x => (ptab x (lg x)).2.2) 1 (Primrec.snd.comp (Primrec.snd.comp tab_prim))
theorem tree_prim : Primrec fun x => (tree x).tm.enc := Primrec.fst.comp tab_prim
theorem depth_prim : Primrec fun x => (tree x).depth := Primrec.fst.comp (Primrec.snd.comp tab_prim)

theorem mach_h (x j t) : mach.h x j t = true ↔ Ok x ∧ HaltsWithin (.ap (tree x).tm (N j) []) t := by
  simp only [mach, decide_eq_true_eq, read_iff]
  exact ⟨fun ⟨τ, ⟨h1, h2⟩, h⟩ => ⟨h1, h2 ▸ h⟩, fun ⟨h1, h⟩ => ⟨_, ⟨h1, rfl⟩, h⟩⟩
theorem mach_w (n x) : mach.w n x = true ↔ Ok x ∧ (tree x).depth ≤ lg n := by
  simp only [mach, decide_eq_true_eq, read_iff]
  exact ⟨fun ⟨τ, ⟨h1, h2⟩, h⟩ => ⟨h1, h2 ▸ h⟩, fun ⟨h1, h⟩ => ⟨_, ⟨h1, rfl⟩, h⟩⟩

theorem prim_of_iff {α : Type*} [Primcodable α] {f : α → Bool} {P : α → Prop} (h : PrimrecPred P) (e : ∀ a, f a = true ↔ P a) :
    Primrec f := by
  obtain ⟨_, h⟩ := h
  refine h.of_eq fun a => ?_
  rw [Bool.eq_iff_iff, e]; simp

/-- `X` on `X` halts without a tick. -/
theorem X_halts : HaltsWithin (.ap .X (N 0) []) 0 := by
  unfold N
  iterate 7 refine (hw_free rfl 0).2 ?_
  exact .halt rfl

theorem ok : mach.OK where
  mono n j t t' h := by simp only [mach_h]; exact fun a => ⟨a.1, a.2.mono h⟩
  primh := by
    refine prim_of_iff ?_ (fun p : ℕ × ℕ × ℕ => mach_h p.1 p.2.1 p.2.2)
    refine (ok_prim.comp Primrec.fst).and (haltsWithin_prim ?_ (Primrec.snd.comp Primrec.snd))
    exact p_cA (tree_prim.comp Primrec.fst) (N_prim.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const _)
  primw := prim_of_iff ((ok_prim.comp Primrec.snd).and (Primrec.nat_le.comp (depth_prim.comp Primrec.snd) (lg_prim.comp Primrec.fst)))
    (fun p : ℕ × ℕ => mach_w p.1 p.2)
  primb := (prim_pow 2).comp ((prim_pow 2).comp lg_prim)
  zero n j t h := by
    have h1 := ((mach_h _ _ _).1 h).1
    have h2 : 1 ≤ lg n := by have := readF_le n (lg n) (lg n); unfold Ok at h1; omega
    have e : lg 2 = 1 := by decide
    have o : Ok 2 := by unfold Ok; rw [e]; decide
    have T : tree 2 = .X := by unfold tree; rw [e]; decide
    refine ⟨2, ?_, (mach_w _ _).2 ⟨o, ?_⟩, (mach_h _ _ _).2 ⟨o, ?_⟩, fun t' h => absurd h (Nat.not_lt_zero _)⟩
    · show 2 < 2 ^ 2 ^ lg n
      have : 2 ^ 1 ≤ 2 ^ lg n := Nat.pow_le_pow_right (by norm_num) h2
      have : 2 ^ (2 ^ 1) ≤ 2 ^ 2 ^ lg n := Nat.pow_le_pow_right (by norm_num) this
      omega
    · rw [T]; exact h2
    · rw [T]; exact X_halts
end A4
