import IntermediateMachine.H0.Basic
import IntermediateMachine.H0.Split
import IntermediateMachine.A3.Term.Halting
import Mathlib.Data.Set.Finite.List
/-! The set `D` can be computed from the large part of Omega, if the machine stops on enough "watchers" of Omega.
This replaces the theorem "K-trivial sets are incomplete" by a direct argument. -/
namespace H0
open PoC (lg lg_spec lg_prim om om_lt count_exists_le geo' om_random re_exists prim_pow prim_exists_lt prim_forall_lt
  chi ch rcomp rcompt rpair rprim)
open A3.Term (rowNumber bitsOf rowNumber_prim bitsOf_prim rowNumber_bitsOf rowNumber_bounds lg_rowNumber)

/-- `u`, followed by zeros, cut at length `t`. -/
def pad (u : List Bool) (t : ℕ) : List Bool := (u ++ List.replicate t false).take t

/-- The watchers: `code l i` makes the machine stop iff `i ≤ Omega|l`, and it costs at most `3 l + c` bits: when it stops
between the stages `m` and `t`, the measure of the words that stop between `m` and `t` is at least `2^-(3l+c)`. -/
structure Watch (code : ℕ → ℕ → List Bool) (c : ℕ) : Prop where
  prim : Primrec₂ code
  halt : ∀ l i, i < 4 ^ l → ((∃ t, E (pad (code l i) t)) ↔ i ≤ om l)
  late : ∀ l i m t, i < 4 ^ l → E (pad (code l i) t) → ¬ E (pad (code l i) m) → 2 ^ t ≤ 2 ^ (3 * l + c) * late m t

theorem pad_mono {u t t'} (h : t ≤ t') (k : E (pad u t)) : E (pad u t') := by
  refine E.of_take t ?_
  have : (pad u t').take t = pad u t := by
    unfold pad
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [List.take_take, Nat.min_eq_left h, List.replicate_add, ← List.append_assoc, List.take_append_of_le_length (by simp)]
  rwa [this]

variable {code : ℕ → ℕ → List Bool} {c : ℕ}

/-- The block of a row, and the number of digits of Omega seen by a row. -/
def blk (p : List Bool) : ℕ := p.length / 9
def lev (c : ℕ) (p : List Bool) : ℕ := 6 * (blk p - c)

open Classical in
/-- The value of Omega seen at stage `t`. -/
noncomputable def top (code : ℕ → ℕ → List Bool) (l t : ℕ) : ℕ :=
  Nat.findGreatest (fun i => E (pad (code l i) t)) (4 ^ l - 1)

theorem top_limit (W : Watch code c) (l : ℕ) : ∃ T, ∀ t ≥ T, top code l t = om l := by
  classical
  have h0 := om_lt l
  obtain ⟨T, hT⟩ := (W.halt l (om l) h0).2 le_rfl
  refine ⟨T, fun t ht => le_antisymm ?_ ?_⟩
  · by_cases hz : top code l t = 0
    · omega
    · have h1 : top code l t ≤ 4 ^ l - 1 := Nat.findGreatest_le _
      have h2 := Nat.findGreatest_of_ne_zero (P := fun i => E (pad (code l i) t)) rfl hz
      exact (W.halt l _ (by omega)).1 ⟨t, h2⟩
  · exact Nat.le_findGreatest (P := fun i => E (pad (code l i) t)) (by omega) (pad_mono ht hT)

/-- THE PRICE ARGUMENT. If the row chooses at stage `t` a number `m ≤ t₀ ≤ t`, no watcher has stopped between `t₀` and
`t`: the value seen is the same. -/
theorem top_eq (W : Watch code c) {p t₀ t} (hp : c ≤ blk p) (hC : Chooses p t) (hm : tried p t ≤ t₀) (ht : t₀ ≤ t) :
    top code (lev c p) t = top code (lev c p) t₀ := by
  classical
  have hpos : 0 < 4 ^ lev c p := by positivity
  refine le_antisymm ?_ ?_
  · by_cases hz : top code (lev c p) t = 0
    · omega
    · have h1 : top code (lev c p) t ≤ 4 ^ lev c p - 1 := Nat.findGreatest_le _
      have h2 := Nat.findGreatest_of_ne_zero (P := fun i => E (pad (code (lev c p) i) t)) rfl hz
      refine Nat.le_findGreatest h1 ?_
      by_contra h3
      have h4 := W.late _ _ (tried p t) t (show top code (lev c p) t < _ by omega) h2 fun k => h3 (pad_mono hm k)
      have h5 : late (tried p t) t * 4 ^ p.length < 2 ^ t := hC.2
      have h6 : (2 : ℕ) ^ (3 * lev c p + c) ≤ 4 ^ p.length := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        refine Nat.pow_le_pow_right (by norm_num) ?_
        unfold lev blk at *; omega
      have := Nat.mul_le_mul_right (late (tried p t) t) h6
      rw [mul_comm (late _ _)] at h5
      omega
  · by_cases hz : top code (lev c p) t₀ = 0
    · omega
    · have h1 : top code (lev c p) t₀ ≤ 4 ^ lev c p - 1 := Nat.findGreatest_le _
      exact Nat.le_findGreatest h1 (pad_mono ht
        (Nat.findGreatest_of_ne_zero (P := fun i => E (pad (code (lev c p) i) t₀)) rfl hz))

/-- `t` is the first stage at which the row `p` chooses. -/
def First (p : List Bool) (t : ℕ) : Prop := Chooses p t ∧ ∀ t' < t, ¬ Chooses p t'
theorem first_unique {p t t'} (h : First p t) (h' : First p t') : t = t' := by
  rcases lt_trichotomy t t' with g | g | g
  · exact absurd h.1 (h'.2 t g)
  · exact g
  · exact absurd h'.1 (h.2 t' g)
theorem mem_iff (p : List Bool) (n : ℕ) : (p, n) ∈ D ↔ ∃ t, First p t ∧ tried p t < n := by
  classical
  constructor
  · rintro ⟨t, h, hn⟩
    have hex : ∃ t, Chooses p t := ⟨t, h⟩
    exact ⟨Nat.find hex, ⟨Nat.find_spec hex, fun t' h' => Nat.find_min hex h'⟩,
      (tried_mono p (Nat.find_min' hex h)).trans_lt hn⟩
  · rintro ⟨t, h, hn⟩; exact ⟨t, h.1, hn⟩

/-! ### Everything is primitive recursive, if the machine is -/
section prim
variable (hE : PrimrecPred E)
include hE

/-- The list of all words of length `n`. -/
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (words n).map (List.cons false) ++ (words n).map (List.cons true)
omit hE in
theorem words_prim : Primrec words := by
  refine (Primrec.nat_rec₁ [[]] (f := fun _ (L : List (List Bool)) => L.map (List.cons false) ++ L.map (List.cons true)) ?_).of_eq
    fun n => ?_
  · have m : ∀ b : Bool, Primrec fun p : ℕ × List (List Bool) => p.2.map (List.cons b) := fun b =>
      Primrec.list_map Primrec.snd (Primrec.list_cons.comp (Primrec.const b) Primrec.snd).to₂
    exact Primrec.list_append.comp (m false) (m true)
  · induction n with
    | zero => rfl
    | succ n ih => simp only [words] at *; rw [← ih]
omit hE in
theorem cnt_eq (n) (P : List Bool → Prop) [DecidablePred P] : cnt n P = (words n).foldl (fun a v => if P v then a + 1 else a) 0 := by
  have key : ∀ (L : List (List Bool)) (P : List Bool → Prop) [DecidablePred P] (a : ℕ),
      L.foldl (fun a v => if P v then a + 1 else a) a = a + L.countP (fun v => decide (P v)) := by
    intro L P _
    induction L with
    | nil => intro a; simp
    | cons v L ih => intro a; rw [List.foldl_cons, ih, List.countP_cons]; by_cases P v <;> simp [*]; omega
  have main : ∀ (P : List Bool → Prop) [DecidablePred P], cnt n P = (words n).countP (fun v => decide (P v)) := by
    induction n with
    | zero => intro P _; by_cases h : P [] <;> simp [cnt, words, h]
    | succ n ih => intro P _; simp only [cnt, words, List.countP_append, List.countP_map, ih]; rfl
  rw [key, Nat.zero_add, main]

theorem late_prim : Primrec₂ late := by
  classical
  have h : PrimrecPred fun q : (ℕ × ℕ) × (ℕ × List Bool) => E q.2.2 ∧ ¬ E (q.2.2.take q.1.1) :=
    (hE.comp (Primrec.snd.comp Primrec.snd)).and
      (hE.comp (Primrec.list_take.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).not
  have st : Primrec₂ fun (q : ℕ × ℕ) (r : ℕ × List Bool) => if E r.2 ∧ ¬ E (r.2.take q.1) then r.1 + 1 else r.1 :=
    Primrec.ite h (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)) (Primrec.fst.comp Primrec.snd)
  refine (Primrec.list_foldl (words_prim.comp Primrec.snd) (Primrec.const 0) st).of_eq fun q => ?_
  classical exact (cnt_eq q.2 (fun v => E v ∧ ¬ E (v.take q.1))).symm

omit hE in
theorem rep_prim (b : Bool) : Primrec fun m => List.replicate m b :=
  (Primrec.list_map Primrec.list_range (Primrec.const b).to₂).of_eq fun m => by simp [List.map_const']
omit hE in
theorem tape_prim {α : Type*} [Primcodable α] {p : α → List Bool} {m s : α → ℕ} (hp : Primrec p) (hm : Primrec m)
    (hs : Primrec s) : Primrec fun a => tape (p a) (m a) (s a) :=
  Primrec.list_append.comp hp (Primrec.list_append.comp ((rep_prim false).comp hm) ((rep_prim true).comp hs))

theorem cheap_prim {α : Type*} [Primcodable α] {p : α → List Bool} {m s : α → ℕ} (hp : Primrec p) (hm : Primrec m)
    (hs : Primrec s) : PrimrecPred fun a => Cheap (p a) (m a) (s a) :=
  Primrec.nat_lt.comp (Primrec.nat_mul.comp ((late_prim hE).comp hm hs) ((prim_pow 4).comp (Primrec.list_length.comp hp)))
    ((prim_pow 2).comp hs)

theorem tried_prim : Primrec₂ tried := by
  classical
  have p : Primrec fun q : List Bool × (ℕ × ℕ) => q.1 := Primrec.fst
  have t : Primrec fun q : List Bool × (ℕ × ℕ) => q.2.1 := Primrec.fst.comp Primrec.snd
  have m : Primrec fun q : List Bool × (ℕ × ℕ) => q.2.2 := Primrec.snd.comp Primrec.snd
  have step : Primrec₂ fun (p : List Bool) (q : ℕ × ℕ) =>
      if E (tape p q.2 (q.1 - q.2)) ∧ ¬ Cheap p q.2 q.1 then q.2 + 1 else q.2 :=
    Primrec.ite ((hE.comp (tape_prim p m (Primrec.nat_sub.comp t m))).and (cheap_prim hE p m t).not)
      (Primrec.succ.comp m) m
  refine (Primrec.nat_rec (f := fun _ : List Bool => 0) (Primrec.const 0) step).of_eq fun p t => ?_
  induction t with
  | zero => rfl
  | succ t ih => simp only at ih; simp only [tried, ih]

theorem chooses_prim : PrimrecPred fun q : List Bool × ℕ => Chooses q.1 q.2 := by
  have m : Primrec fun q : List Bool × ℕ => tried q.1 q.2 := (tried_prim hE).comp Primrec.fst Primrec.snd
  exact (hE.comp (tape_prim Primrec.fst m (Primrec.nat_sub.comp Primrec.snd m))).and
    (cheap_prim hE Primrec.fst m Primrec.snd)
theorem first_prim : PrimrecPred fun q : List Bool × ℕ => First q.1 q.2 :=
  (chooses_prim hE).and (prim_forall_lt (P := fun (q : List Bool × ℕ) t => ¬ Chooses q.1 t) (f := fun q => q.2)
    ((chooses_prim hE).comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).not Primrec.snd)

omit hE in
theorem lev_prim (c) : Primrec (lev c) :=
  Primrec.nat_mul.comp (Primrec.const 6) (Primrec.nat_sub.comp
    (Primrec.nat_div.comp Primrec.list_length (Primrec.const 9)) (Primrec.const c))
theorem top_prim (hc : Primrec₂ code) : Primrec₂ (top code) := by
  classical
  have p := (prim_pow 4).comp (Primrec.fst (α := ℕ) (β := ℕ))
  refine Primrec.nat_findGreatest (f := fun q : ℕ × ℕ => 4 ^ q.1 - 1)
    (p := fun q i => E (pad (code q.1 i) q.2)) (Primrec.nat_sub.comp p (Primrec.const 1)) ?_
  have t : Primrec fun z : (ℕ × ℕ) × ℕ => z.1.2 := Primrec.snd.comp Primrec.fst
  exact hE.comp (Primrec.list_take.comp t (Primrec.list_append.comp
    (hc.comp (Primrec.fst.comp Primrec.fst) Primrec.snd) ((rep_prim false).comp t)))
end prim

/-! ### There are finitely many exceptional rows -/
/-- Row `p` announces the word `ev l i`. -/
def Says (code : ℕ → ℕ → List Bool) (c : ℕ) (p : List Bool) (t l i : ℕ) : Prop :=
  l = lev c p ∧ First p t ∧ ev l i = ev l (top code l t)
/-- The test: some row of block `≥ m + 10 c + 11` announces `i`. -/
def Exc (code : ℕ → ℕ → List Bool) (c : ℕ) (q : ℕ × ℕ × ℕ) : Prop :=
  ∃ z : ℕ, q.1 + (10 * c + 11) ≤ blk (bitsOf z.unpair.1) ∧ Says code c (bitsOf z.unpair.1) z.unpair.2 q.2.1 q.2.2

theorem exc_re (hE : PrimrecPred E) (hc : Primrec₂ code) (c : ℕ) : REPred (Exc code c) := by
  refine re_exists (P := fun (q : ℕ × ℕ × ℕ) z =>
    q.1 + (10 * c + 11) ≤ blk (bitsOf z.unpair.1) ∧ Says code c (bitsOf z.unpair.1) z.unpair.2 q.2.1 q.2.2) ?_
  have n : Primrec fun p : (ℕ × ℕ × ℕ) × ℕ => bitsOf p.2.unpair.1 :=
    bitsOf_prim.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
  have t : Primrec fun p : (ℕ × ℕ × ℕ) × ℕ => p.2.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have l : Primrec fun p : (ℕ × ℕ × ℕ) × ℕ => p.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have i : Primrec fun p : (ℕ × ℕ × ℕ) × ℕ => p.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  exact (Primrec.nat_le.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst)
    (Primrec.const _)) (Primrec.nat_div.comp (Primrec.list_length.comp n) (Primrec.const 9))).and
    ((Primrec.eq.comp l ((lev_prim c).comp n)).and
    (((first_prim hE).comp (n.pair t)).and (Primrec.eq.comp (ev_prim.comp l i)
      (ev_prim.comp l ((top_prim hE hc).comp l t)))))

open Classical in
/-- One row covers only a fraction `2^-(fe l)` of the words. -/
theorem row_count (p : List Bool) (l s : ℕ) (hl : l ≤ s) :
    Nat.count (fun i => ∃ t, Says code c p t l (i / 4 ^ (s - l))) (4 ^ s) ≤ 2 ^ (fe s - fe l) * 2 ^ fo s := by
  rw [Nat.count_eq_card_filter_range]
  have : ((Finset.range (4 ^ s)).filter fun i => ∃ t, Says code c p t l (i / 4 ^ (s - l))).card
      ≤ (Finset.range (2 ^ (fe s - fe l)) ×ˢ Finset.range (2 ^ fo s)).card := by
    refine Finset.card_le_card_of_injOn (fun i => (ev s i % 2 ^ (fe s - fe l), od s i)) ?_ ?_
    · intro i _
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      exact ⟨Nat.mod_lt _ (by positivity), od_lt s i⟩
    · intro i hi j hj hij
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
      simp only [Prod.mk.injEq] at hij
      obtain ⟨hi, t, _, hf, h⟩ := hi
      obtain ⟨hj, t', _, hf', h'⟩ := hj
      rw [← first_unique hf hf', ← h, ev_prefix hl, ev_prefix hl] at h'
      refine ev_od_inj s hi hj ?_ hij.2
      rw [← Nat.div_add_mod (ev s i) (2 ^ (fe s - fe l)), hij.1, ← h', Nat.div_add_mod]
  simpa using this

open Classical in
theorem block_bound (code : ℕ → ℕ → List Bool) (c m s e j : ℕ) (hj : j = m + e + (10 * c + 11)) :
    Nat.count (fun i => ∃ u < 2 ^ (9 * j + 9), 6 * (j - c) ≤ s ∧
      ∃ t, Says code c (bitsOf u) t (6 * (j - c)) (i / 4 ^ (s - 6 * (j - c)))) (4 ^ s) * 2 ^ m * 2 ^ (e + 2) ≤ 4 ^ s := by
  by_cases hs : 6 * (j - c) ≤ s
  · have f1 := fe_mono hs
    have f2 : fe (6 * (j - c)) = 10 * (j - c) := by unfold fe; omega
    have f3 := fe_add_fo s
    have rc := fun u => row_count (code := code) (c := c) (bitsOf u) _ s hs
    generalize hl : 6 * (j - c) = l at *
    generalize hw : 9 * j + 9 = w at *
    have h1 : Nat.count (fun i => ∃ u < 2 ^ w, l ≤ s ∧ ∃ t, Says code c (bitsOf u) t l (i / 4 ^ (s - l))) (4 ^ s)
        ≤ 2 ^ w * (2 ^ (fe s - fe l) * 2 ^ fo s) := by
      refine le_trans (Nat.count_mono_left (q := fun i => ∃ u < 2 ^ w,
        ∃ t, Says code c (bitsOf u) t l (i / 4 ^ (s - l))) fun i _ ⟨u, hu, _, h⟩ => ⟨u, hu, h⟩) ?_
      refine le_trans (count_exists_le (fun u i => ∃ t, Says code c (bitsOf u) t l (i / 4 ^ (s - l))) _ _) ?_
      refine le_trans (Finset.sum_le_sum fun u _ => rc u) ?_
      simp
    calc _ ≤ 2 ^ w * (2 ^ (fe s - fe l) * 2 ^ fo s) * 2 ^ m * 2 ^ (e + 2) := by gcongr
      _ = 2 ^ (w + (fe s - fe l) + fo s + m + (e + 2)) := by simp only [pow_add]; ring
      _ ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 4 ^ s := by rw [pow_mul]; norm_num
  · rw [Nat.count_of_forall_not fun i _ ⟨_, _, h, _⟩ => hs h]; simp

open Classical in
theorem exc_bound (code : ℕ → ℕ → List Bool) (c m s : ℕ) :
    Nat.count (fun i => ∃ r ≤ s, Exc code c (m, r, i / 4 ^ (s - r))) (4 ^ s) * 2 ^ m ≤ 4 ^ s := by
  set K := 10 * c + 11 with hK
  let Q : ℕ → ℕ → Prop := fun e i => ∃ u < 2 ^ (9 * (m + e + K) + 9), 6 * (m + e + K - c) ≤ s ∧
    ∃ t, Says code c (bitsOf u) t (6 * (m + e + K - c)) (i / 4 ^ (s - 6 * (m + e + K - c)))
  have hsub : ∀ i < 4 ^ s, (∃ r ≤ s, Exc code c (m, r, i / 4 ^ (s - r))) → ∃ e < s, Q e i := by
    rintro i _ ⟨r, hr, z, hz, h⟩
    simp only at hz h
    set u := z.unpair.1
    have hrl : r = 6 * (blk (bitsOf u) - c) := h.1
    have hu : u < 2 ^ ((bitsOf u).length + 1) := by
      rcases Nat.eq_zero_or_pos u with h0 | h0
      · rw [h0]; positivity
      · have := (rowNumber_bounds (bitsOf u)).2; rwa [rowNumber_bitsOf h0] at this
    set b := blk (bitsOf u) with hb
    have e1 : m + (b - (m + K)) + K = b := by omega
    refine ⟨b - (m + K), by omega, u, ?_, ?_, z.unpair.2, ?_⟩
    · rw [e1]
      refine hu.trans_le (Nat.pow_le_pow_right (by norm_num) ?_)
      unfold blk at hb; omega
    · rw [e1]; omega
    · rw [e1, ← hrl]; exact h
  have hQ : ∀ e, Nat.count (Q e) (4 ^ s) * 2 ^ m * 2 ^ (e + 2) ≤ 4 ^ s := fun e => block_bound code c m s e _ rfl
  have h1 := le_trans (Nat.count_mono_left hsub) (count_exists_le Q s (4 ^ s))
  have h2 := geo' (c := fun e => Nat.count (Q e) (4 ^ s) * 2 ^ m) hQ s
  rw [← Finset.sum_mul] at h2
  have := Nat.mul_le_mul_right (2 ^ m) h1
  omega

theorem rowNumber_inj : ∀ {p q : List Bool}, rowNumber p = rowNumber q → p = q := by
  intro p
  induction p using List.reverseRecOn with
  | nil =>
    intro q h
    have h1 := lg_rowNumber []; rw [h, lg_rowNumber] at h1
    exact (List.length_eq_zero_iff.1 h1).symm
  | append_singleton p b ih =>
    intro q h
    rcases List.eq_nil_or_concat q with rfl | ⟨q, a, rfl⟩
    · have h1 := lg_rowNumber []; rw [← h, lg_rowNumber] at h1; simp at h1
    · unfold rowNumber at h ih
      simp only [List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
      have h2 : a.toNat = b.toNat := by cases a <;> cases b <;> simp at h ⊢ <;> omega
      rw [ih (q := q) (by omega)]
      cases a <;> cases b <;> simp at h2 ⊢
theorem bitsOf_rowNumber (p : List Bool) : bitsOf (rowNumber p) = p :=
  rowNumber_inj (rowNumber_bitsOf ((Nat.one_le_two_pow).trans (rowNumber_bounds p).1))

/-- The first choice of a long row never sees the true value. -/
theorem not_exceptional (hE : PrimrecPred E) (hc : Primrec₂ code) (c) : ∃ N, ∀ p : List Bool, N ≤ blk p → ∀ t, First p t →
    ev (lev c p) (top code (lev c p) t) ≠ ev (lev c p) (om (lev c p)) := by
  obtain ⟨m, hm⟩ := om_random (exc_re hE hc c) (exc_bound code c)
  refine ⟨m + (10 * c + 11), fun p hp t ht he => hm (lev c p) ⟨Nat.pair (rowNumber p) t, ?_, ?_⟩⟩
  · simpa only [Nat.unpair_pair, bitsOf_rowNumber] using hp
  · simp only [Nat.unpair_pair, bitsOf_rowNumber]
    exact ⟨rfl, ht, he.symm⟩

/-! ### The set, on numbers -/
/-- `D` as a set of numbers: the row is given by its number (`1` followed by its bits), the pair by `Nat.pair`. -/
def Dnum : Set ℕ := {x | (bitsOf x.unpair.1, x.unpair.2) ∈ D}

theorem D_le_Y0 (hE : PrimrecPred E) (W : Watch code c) : Nat.RecursiveIn {chi Y0} (chi Dnum) := by
  classical
  obtain ⟨N₀, hN₀⟩ := not_exceptional hE W.prim c
  set N := N₀ + c with hN
  -- the short rows: a finite table, summed up by one number `T`
  have hT : ∃ T, ∀ p : List Bool, blk p < N → ∀ t, First p t → t ≤ T := by
    have : ∀ p, ∃ T, ∀ t, First p t → t ≤ T := fun p => by
      by_cases h : ∃ t, First p t
      · obtain ⟨t, ht⟩ := h
        exact ⟨t, fun t' h' => (first_unique h' ht).le⟩
      · exact ⟨0, fun t ht => absurd ⟨t, ht⟩ h⟩
    choose T hT using this
    have fin : {p : List Bool | p.length < 9 * N}.Finite := List.finite_length_lt Bool (9 * N)
    refine ⟨fin.toFinset.sup T, fun p hp t ht => (hT p t ht).trans (Finset.le_sup (f := T) ?_)⟩
    rw [Set.Finite.mem_toFinset]
    show p.length < _
    unfold blk at hp; omega
  obtain ⟨T, hT⟩ := hT
  let Stop : ℕ × ℕ → ℕ → Prop := fun q t => q.1.unpair.2 ≤ t ∧
    ((blk (bitsOf q.1.unpair.1) < N ∧ T ≤ t) ∨
      (N ≤ blk (bitsOf q.1.unpair.1) ∧
        ev (lev c (bitsOf q.1.unpair.1)) (top code (lev c (bitsOf q.1.unpair.1)) t) = q.2))
  let Ans : ℕ × ℕ → ℕ → Prop := fun q t =>
    ∃ t' < t + 1, First (bitsOf q.1.unpair.1) t' ∧ tried (bitsOf q.1.unpair.1) t' < q.1.unpair.2
  have n : Primrec fun q : ℕ × ℕ => bitsOf q.1.unpair.1 :=
    bitsOf_prim.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
  have m : Primrec fun q : ℕ × ℕ => q.1.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
  have pStop : PrimrecPred fun p : (ℕ × ℕ) × ℕ => Stop p.1 p.2 := by
    have n' := n.comp (Primrec.fst (α := ℕ × ℕ) (β := ℕ))
    have m' := m.comp (Primrec.fst (α := ℕ × ℕ) (β := ℕ))
    have b := Primrec.nat_div.comp (Primrec.list_length.comp n') (Primrec.const 9)
    have l := (lev_prim c).comp n'
    exact (Primrec.nat_le.comp m' Primrec.snd).and
      (((Primrec.nat_lt.comp b (Primrec.const N)).and
        (Primrec.nat_le.comp (Primrec.const T) Primrec.snd)).or
      ((Primrec.nat_le.comp (Primrec.const N) b).and
        (Primrec.eq.comp (ev_prim.comp l ((top_prim hE W.prim).comp l Primrec.snd)) (Primrec.snd.comp Primrec.fst))))
  have pAns : PrimrecPred fun p : (ℕ × ℕ) × ℕ => Ans p.1 p.2 := by
    have n' := n.comp (Primrec.fst.comp (Primrec.fst (α := (ℕ × ℕ) × ℕ) (β := ℕ)))
    have m' := m.comp (Primrec.fst.comp (Primrec.fst (α := (ℕ × ℕ) × ℕ) (β := ℕ)))
    exact prim_exists_lt (P := fun (p : (ℕ × ℕ) × ℕ) t' =>
        First (bitsOf p.1.1.unpair.1) t' ∧ tried (bitsOf p.1.1.unpair.1) t' < p.1.1.unpair.2)
      (f := fun p => p.2 + 1) (((first_prim hE).comp (n'.pair Primrec.snd)).and
        (Primrec.nat_lt.comp ((tried_prim hE).comp n' Primrec.snd) m')) (Primrec.succ.comp Primrec.snd)
  let f : ℕ × ℕ →. ℕ := fun q =>
    (Nat.rfind fun t => Part.some (decide (Stop q t))).map fun t => if Ans q t then 1 else 0
  have hf : Partrec f := by
    have hd : Computable₂ fun (q : ℕ × ℕ) (t : ℕ) => decide (Stop q t) := pStop.decide.to_comp
    exact (Partrec.rfind hd.partrec₂).map
      (Primrec.ite pAns (Primrec.const 1) (Primrec.const 0)).to_comp.to₂
  have hf' : Nat.RecursiveIn {chi Y0} fun x : ℕ => f x.unpair :=
    (Partrec.nat_iff.1 (hf.comp Computable.unpair)).recursiveIn
  have hv : Nat.RecursiveIn {chi Y0} fun x : ℕ =>
      Part.some (ev (lev c (bitsOf x.unpair.1)) (om (lev c (bitsOf x.unpair.1)))) :=
    rcompt (fun l => ev l (om l)) prefix_Y0
      (rprim ((lev_prim c).comp (bitsOf_prim.comp (Primrec.fst.comp Primrec.unpair))))
  refine (rcomp hf' (rpair (rprim Primrec.id) hv)).of_eq fun x => ?_
  simp only [Nat.unpair_pair, id]
  set p := bitsOf x.unpair.1 with hp
  set q : ℕ × ℕ := (x, ev (lev c p) (om (lev c p))) with hq
  -- the search succeeds
  have hex : ∃ t, Stop q t := by
    by_cases h : blk p < N
    · exact ⟨max x.unpair.2 T, le_max_left _ _, Or.inl ⟨h, le_max_right _ _⟩⟩
    · obtain ⟨T', hT'⟩ := top_limit W (lev c p)
      refine ⟨max x.unpair.2 T', le_max_left _ _, Or.inr ⟨not_lt.1 h, ?_⟩⟩
      show ev _ (top code (lev c p) _) = ev _ _
      rw [hT' _ (le_max_right _ _)]
  -- the answer is right
  have hans : ∀ t, Stop q t → (Ans q t ↔ x ∈ Dnum) := by
    rintro t ⟨hmt, hs⟩
    show (∃ t' < t + 1, First p t' ∧ tried p t' < x.unpair.2) ↔ (p, x.unpair.2) ∈ D
    rw [mem_iff]
    constructor
    · rintro ⟨t', _, h⟩; exact ⟨t', h⟩
    · rintro ⟨t', h1, h2⟩
      refine ⟨t', ?_, h1, h2⟩
      by_contra hlt
      rcases hs with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · have := hT _ h3 t' h1; omega
      · have h3' : N ≤ blk p := h3
        have hmt' : x.unpair.2 ≤ t := hmt
        refine hN₀ p (by omega) t' h1 ?_
        rw [top_eq W (t₀ := t) (by omega) h1.1 (by omega) (by omega)]
        exact h4
  have hmem : Nat.find hex ∈ Nat.rfind fun t => Part.some (decide (Stop q t)) := by
    refine Nat.mem_rfind.2 ⟨?_, fun {k} hk => ?_⟩
    · exact Part.mem_some_iff.2 (decide_eq_true (Nat.find_spec hex)).symm
    · exact Part.mem_some_iff.2 (decide_eq_false (Nat.find_min hex hk)).symm
  show Part.map _ _ = Part.some (ch Dnum x)
  rw [Part.eq_some_iff.2 hmem, Part.map_some]
  congr 1
  unfold ch
  simp only [hans _ (Nat.find_spec hex)]

theorem Dnum_re (hE : PrimrecPred E) : REPred (· ∈ Dnum) := by
  have n : Primrec fun p : ℕ × ℕ => bitsOf p.1.unpair.1 :=
    bitsOf_prim.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
  have m : Primrec fun p : ℕ × ℕ => p.1.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
  exact re_exists (P := fun (x : ℕ) t => Chooses (bitsOf x.unpair.1) t ∧ tried (bitsOf x.unpair.1) t < x.unpair.2)
    (((chooses_prim hE).comp (n.pair Primrec.snd)).and
      (Primrec.nat_lt.comp ((tried_prim hE).comp n Primrec.snd) m))

theorem degree (hE : PrimrecPred E) (W : Watch code c) (nc : ¬ ComputablePred (· ∈ Dnum)) :
    IntermediateMachine.Intermediate Dnum :=
  ⟨Dnum_re hE, nc, RecursiveIn.iff_nat.2 (PoC.re_le_K (Dnum_re hE)), incomplete_of_le_Y0 (D_le_Y0 hE W)⟩
end H0
