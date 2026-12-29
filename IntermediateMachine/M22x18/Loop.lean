import IntermediateMachine.M22x18.Instructions
import IntermediateMachine.Machine.Assembly
/-! THE LOOP. Registers: y (data), m (= candidate c, step v, stage t), o (test). One round: test the candidate;
verified -> halve K rounding down (dies iff K = 1), otherwise rounding up; the parity corrects c. Invariant s = c + v (K - 1). -/
namespace M22x18.Cop
open Mach Relation Function

section relie
variable {S : Type} {k : ℕ}
def conv : Instr (Fin k) S → KI S k
  | .halt => .idle
  | .inc i s => .inc i s
  | .dec i a b => .dec i a b
theorem rs_kst {δI : S → Instr (Fin k) S} {δ : S → KI S k} (h : ∀ s, δI s ≠ .halt → δ s = conv (δI s)) (K : ℕ) {s : S} {r : Fin k → ℕ} {c}
    (hr : RS δI (s, tot r) c) : ∃ r', c.2 = tot r' ∧ kst δ (s, r, K) = some (c.1, r', K) := by
  cases hr with
  | @inc _ _ i s' v e e2 =>
    have e3 : r i = v := Option.some.inj e2
    refine ⟨update r i (v + 1), tot_update _ _ _, ?_⟩
    simp only [kst, h s (by rw [e]; simp), e, conv, e3]
  | @decS _ _ i a b v e e2 =>
    have e3 : r i = v + 1 := Option.some.inj e2
    refine ⟨update r i v, tot_update _ _ _, ?_⟩
    simp only [kst, h s (by rw [e]; simp), e, conv, e3]; simp
  | @decZ _ _ i a b e e2 =>
    have e3 : r i = 0 := Option.some.inj e2
    refine ⟨r, rfl, ?_⟩
    simp only [kst, h s (by rw [e]; simp), e, conv, e3]; simp
abbrev Tk (δ : S → KI S k) (a b : KC S k) := TransGen (fun a b => kst δ a = some b) a b
theorem tot_inj {r r' : Fin k → ℕ} (h : tot r = tot r') : r = r' := by funext i; exact Option.some.inj (congrFun h i)
theorem run_kst {δI : S → Instr (Fin k) S} {δ : S → KI S k} (h : ∀ s, δI s ≠ .halt → δ s = conv (δI s)) (K : ℕ) {s s' : S} {r r' : Fin k → ℕ}
    (hr : TransGen (RS δI) (s, tot r) (s', tot r')) : Tk δ (s, r, K) (s', r', K) := by
  have : ∀ c, TransGen (RS δI) (s, tot r) c → ∃ r', c.2 = tot r' ∧ Tk δ (s, r, K) (c.1, r', K) := by
    intro c hc
    induction hc with
    | single h1 => obtain ⟨r', e1, e2⟩ := rs_kst h K h1; exact ⟨r', e1, .single e2⟩
    | @tail b c _ h1 ih =>
      obtain ⟨r1, e1, e2⟩ := ih
      obtain ⟨b1, b2⟩ := b
      simp only at e1; subst e1
      obtain ⟨r', e3, e4⟩ := rs_kst h K h1
      exact ⟨r', e3, e2.tail e4⟩
  obtain ⟨r1, e1, e2⟩ := this _ hr
  rw [tot_inj e1]; exact e2
end relie

section prog
variable {k : ℕ} (o : Fin k) (p : Prog (Fin k)) (q : Bool × Bool → Prog (Fin k))
abbrev BS := Pos p ⊕ (Fin 3 ⊕ (Σ b, Pos (q b)))
def dI : BS p q → Instr (Fin k) (BS p q)
  | .inl a => code p .inl (.inr (.inl 0)) a
  | .inr (.inl _) => .halt
  | .inr (.inr ⟨b, a⟩) => code (q b) (fun a => .inr (.inr ⟨b, a⟩)) (.inl (entry p)) a
def dK : BS p q → KI (BS p q) k
  | .inr (.inl 0) => .dec o (.inr (.inl 2)) (.inr (.inl 1))
  | .inr (.inl 1) => .hlv true (.inr (.inr ⟨(true, false), entry _⟩)) (.inr (.inr ⟨(true, true), entry _⟩))
  | .inr (.inl 2) => .hlv false (.inr (.inr ⟨(false, false), entry _⟩)) (.inr (.inr ⟨(false, true), entry _⟩))
  | s => conv (dI p q s)
theorem dK_eq (s) (h : dI p q s ≠ .halt) : dK o p q s = conv (dI p q s) := by
  rcases s with a | a | ⟨b, a⟩
  · rfl
  · exact absurd rfl h
  · rfl
def pr (K : ℕ) : Bool := decide (K % 2 = 1)
theorem cast_two (K : ℕ) : ((K : ZMod 2) = 0) ↔ K % 2 = 0 := by
  rw [ZMod.natCast_eq_zero_iff]; omega

/-- one round; `c` = "not verified yet" -/
theorem tour (hp : p.WF) (hq : ∀ b, (q b).WF) (r : Fin k → ℕ) (K : ℕ) :
    let r1 := p.eval r
    let c := decide (r1 o = 0)
    (hal c K = 0 → Hal (kst (dK o p q)) (.inl (entry p), r, K)) ∧
    (hal c K ≠ 0 → Tk (dK o p q) (.inl (entry p), r, K) (.inl (entry p), (q (c, pr K)).eval (update r1 o (r1 o - 1)), hal c K)) := by
  intro r1 c
  have a1 := run_kst (dK_eq o p q) K (run_ok (δ := dI p q) p hp .inl (.inr (.inl 0)) (fun _ => rfl) r)
  have a2 : kst (dK o p q) (.inr (.inl 0), r1, K) = some (.inr (.inl (if c then 1 else 2)), update r1 o (r1 o - 1), K) := by
    simp only [kst, dK, c]
    by_cases h : r1 o = 0
    · have : update r1 o 0 = r1 := by rw [← h, update_eq_self]
      simp [h, this]
    · simp [h]
  have a3 : kst (dK o p q) (.inr (.inl (if c then 1 else 2)), update r1 o (r1 o - 1), K) =
      if hal c K = 0 then none else some (.inr (.inr ⟨(c, pr K), entry _⟩), update r1 o (r1 o - 1), hal c K) := by
    rcases Nat.mod_two_eq_zero_or_one K with h | h
    · have e : pr K = false := by simp [pr, h]
      rw [e]
      cases c <;> simp [kst, dK, cast_two, h]
    · have e : pr K = true := by simp [pr, h]
      rw [e]
      cases c <;> simp [kst, dK, cast_two, h]
  have a12 := a1.tail a2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [ite_eq_left h] at a3
    exact (Hal.iff_red a12.to_reflTransGen).2 ⟨0, .stop a3⟩
  · rw [ite_eq_right h] at a3
    exact (a12.tail a3).trans (run_kst (dK_eq o p q) _ (run_ok (δ := dI p q) (q (c, pr K)) (hq _) (fun a => .inr (.inr ⟨(c, pr K), a⟩))
      (.inl (entry p)) (fun _ => rfl) _))
end prog

/-! ### arithmetic invariant -/
abbrev mk (c v t : ℕ) : ℕ := Nat.pair c (Nat.pair v t)
def suc (b : Bool × Bool) (m : ℕ) : ℕ :=
  mk (m.unpair.1 + m.unpair.2.unpair.1 * (if b.1 then (if b.2 then 0 else 1) else (if b.2 then 2 else 1)))
    (2 * m.unpair.2.unpair.1) (m.unpair.2.unpair.2 + 1)
theorem suc_prim (b) : Primrec (suc b) := by
  have c : Primrec fun m : ℕ => m.unpair.1 := Primrec.fst.comp Primrec.unpair
  have u : Primrec fun m : ℕ => m.unpair.2.unpair := Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
  exact Primrec₂.natPair.comp (Primrec.nat_add.comp c (Primrec.nat_mul.comp (Primrec.fst.comp u) (Primrec.const _)))
    (Primrec₂.natPair.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp u)) (Primrec.succ.comp (Primrec.snd.comp u)))

/-- the invariant is kept by a halving -/
theorem inv_step {c v K : ℕ} (hK : 1 ≤ K) (h : Bool) (hz : hal h K ≠ 0) :
    c + v * (if h then (if pr K then 0 else 1) else (if pr K then 2 else 1)) + 2 * v * (hal h K - 1) = c + v * (K - 1) := by
  have key : ∀ a b : ℕ, a + 2 * b = K - 1 → c + v * a + 2 * v * b = c + v * (K - 1) := by
    intro a b e; rw [← e]; ring
  apply key
  unfold hal pr at *
  rcases Nat.mod_two_eq_zero_or_one K with e | e <;> cases h <;> simp [e] at hz ⊢ <;> omega

theorem boucle_iff {k n : ℕ} (o m : Fin k) (y : Fin n → Fin k) (p : Prog (Fin k)) (q : Bool × Bool → Prog (Fin k)) (hp : p.WF) (hq : ∀ b, (q b).WF)
    (T : (Fin n → ℕ) → ℕ → ℕ → Prop) (mono : ∀ Y c t, T Y c t → T Y c (t + 1))
    (p1 : ∀ r, p.eval r o ≠ 0 ↔ T (fun i => r (y i)) (r m).unpair.1 (r m).unpair.2.unpair.2)
    (p2 : ∀ r, p.eval r m = r m ∧ ∀ i, p.eval r (y i) = r (y i)) (om : m ≠ o) (oy : ∀ i, y i ≠ o)
    (q1 : ∀ b r, (q b).eval r m = suc b (r m) ∧ ∀ i, (q b).eval r (y i) = r (y i))
    (r : Fin k → ℕ) (hr : r m = mk 1 1 0) {s : ℕ} (hs : 1 ≤ s) :
    Hal (kst (dK o p q)) (.inl (entry p), r, s) ↔ ∃ t, T (fun i => r (y i)) s t := by
  set Y := fun i => r (y i) with hY
  -- one round, seen from outside
  have one : ∀ (r : Fin k → ℕ) (c v t K : ℕ), 1 ≤ K → r m = mk c v t → (fun i => r (y i)) = Y → s = c + v * (K - 1) →
      ((T Y c t ∧ K = 1) → Hal (kst (dK o p q)) (.inl (entry p), r, K)) ∧
      (¬ (T Y c t ∧ K = 1) → ∃ r' c' v' K', 1 ≤ K' ∧ (K' < K ∨ K' = 1 ∧ K = 1) ∧ r' m = mk c' v' (t + 1) ∧ (fun i => r' (y i)) = Y ∧ s = c' + v' * (K' - 1) ∧
        Tk (dK o p q) (.inl (entry p), r, K) (.inl (entry p), r', K')) := by
    intro r c v t K hK hm hy hsK
    obtain ⟨t1, t2⟩ := tour o p q hp hq r K
    have hT : p.eval r o ≠ 0 ↔ T Y c t := by rw [p1, hy, hm]; simp
    set h := decide (p.eval r o = 0) with hh
    have hT' : h = false ↔ T Y c t := by rw [← hT, hh]; simp
    refine ⟨fun ⟨a, b⟩ => t1 (by rw [hT'.2 a, b]; rfl), fun hn => ?_⟩
    have hz : hal h K ≠ 0 := by
      intro hz
      cases e : h with
      | true => rw [e] at hz; unfold hal at hz; simp only [ite_true] at hz; omega
      | false => rw [e] at hz; unfold hal at hz; simp only [Bool.false_eq_true, ite_false] at hz; exact hn ⟨hT'.1 e, by omega⟩
    refine ⟨_, c + v * (if h then (if pr K then 0 else 1) else (if pr K then 2 else 1)), 2 * v, hal h K, by omega, ?_, ?_, ?_, ?_, t2 hz⟩
    · unfold hal; split <;> omega
    · rw [(q1 _ _).1, update_of_ne om, (p2 r).1, hm]
      simp only [suc, mk, Nat.unpair_pair]

    · funext i; rw [(q1 _ _).2, update_of_ne (oy i), (p2 r).2]; exact congrFun hy i
    · rw [hsK]; exact (inv_step hK h hz).symm
  constructor
  · intro H
    by_contra hn
    push Not at hn
    refine not_hal (P := fun X => ∃ r c v t K, 1 ≤ K ∧ r m = mk c v t ∧ (fun i => r (y i)) = Y ∧ s = c + v * (K - 1) ∧ X = (.inl (entry p), r, K))
      ?_ ⟨r, 1, 1, 0, s, hs, hr, rfl, by omega, rfl⟩ H
    rintro X ⟨r, c, v, t, K, hK, hm, hy, hsK, rfl⟩
    obtain ⟨r', c', v', K', a1, _, a3, a4, a5, a6⟩ := (one r c v t K hK hm hy hsK).2 (by
      rintro ⟨a, rfl⟩
      have : s = c := by simpa using hsK
      exact hn t (this ▸ a))
    exact ⟨_, a6, r', c', v', t + 1, K', a1, a3, a4, a5, rfl⟩
  · rintro ⟨t0, ht0⟩
    have late : ∀ d, T Y s (t0 + d) := by
      intro d; induction d with
      | zero => exact ht0
      | succ d ih => exact mono _ _ _ ih
    have key : ∀ N (r : Fin k → ℕ) (c v t K : ℕ), 1 ≤ K → r m = mk c v t → (fun i => r (y i)) = Y → s = c + v * (K - 1) →
        (K - 1) + (t0 - t) ≤ N → Hal (kst (dK o p q)) (.inl (entry p), r, K) := by
      intro N
      induction N with
      | zero =>
        intro r c v t K hK hm hy hsK hN
        obtain rfl : K = 1 := by omega
        obtain rfl : s = c := by simpa using hsK
        exact (one r s v t 1 hK hm hy hsK).1 ⟨by have := late (t - t0); rwa [show t0 + (t - t0) = t by omega] at this, rfl⟩
      | succ N ih =>
        intro r c v t K hK hm hy hsK hN
        by_cases h : T Y c t ∧ K = 1
        · exact (one r c v t K hK hm hy hsK).1 h
        · obtain ⟨r', c', v', K', a1, a2, a3, a4, a5, a6⟩ := (one r c v t K hK hm hy hsK).2 h
          refine (Hal.iff_red a6.to_reflTransGen).2 (ih r' c' v' (t + 1) K' a1 a3 a4 a5 ?_)
          rcases a2 with a2 | ⟨a2, a2'⟩
          · omega
          · have : t < t0 := by
              by_contra hh
              refine h ⟨?_, a2'⟩
              have e : s = c := by rw [a2'] at hsK; simpa using hsK
              have := late (t - t0)
              rwa [show t0 + (t - t0) = t by omega, e] at this
            omega
    exact key _ r 1 1 0 s hs hr rfl (by omega) le_rfl

/-! ### existence of the program -/
/-- every monotone primitive recursive predicate is searched by a register machine with copies -/
theorem machine {n : ℕ} (T : List.Vector ℕ n → ℕ → ℕ → Prop) (hT : PrimrecPred fun z : List.Vector ℕ n × ℕ × ℕ => T z.1 z.2.1 z.2.2)
    (mono : ∀ Y c t, T Y c t → T Y c (t + 1)) :
    ∃ (k : ℕ) (S : Type) (_ : Finite S) (δ : S → KI S k) (s0 : S) (m : Fin k) (y : Fin n → Fin k), (∀ i, y i ≠ m) ∧ Injective y ∧
      ∀ r : Fin k → ℕ, r m = mk 1 1 0 → ∀ s, 1 ≤ s →
        (Hal (kst δ) (s0, r, s) ↔ ∃ t, T (List.Vector.ofFn fun i => r (y i)) s t) := by
  classical
  -- the test
  let f : List.Vector ℕ (n + 1) → ℕ := fun w => if T w.tail w.head.unpair.1 w.head.unpair.2.unpair.2 then 1 else 0
  have hf : Primrec f := by
    have hh : Primrec fun w : List.Vector ℕ (n + 1) => w.head := Primrec.vector_head
    have u := Primrec.unpair.comp hh
    exact Primrec.ite (hT.comp (Primrec.vector_tail.pair ((Primrec.fst.comp u).pair (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp u))))))
      (Primrec.const 1) (Primrec.const 0)
  -- registers: 0 = m, 1..n = y, n+1 = o
  obtain ⟨P, hP⟩ := compile (Nat.Primrec'.of_prim hf) (fun i => i.1) (n + 1) (n + 2) (fun i => by omega) (by omega) (fun i => by omega)
  have hQ := fun b => compile (Nat.Primrec'.of_prim ((suc_prim b).comp (Primrec.vector_head (n := 0)))) (fun _ => 0) (n + 1) (n + 2)
    (fun i => by omega) (by omega) (fun i => by omega)
  choose Q0 hQ0 using hQ
  let Q : Bool × Bool → Prog ℕ := fun b => .seq (Q0 b) (copy (n + 1) 0 (n + 2))
  have Qwf : ∀ b, (Q b).WF := fun b => ⟨(hQ0 b).wf, copy_WF (by omega) (by omega) (by omega)⟩
  have Qm : ∀ b r, (Q b).eval r 0 = suc b (r 0) := by
    intro b r
    simp only [Q, Prog.eval]
    rw [copy_eval (by omega) (by omega) (by omega), update_of_ne (by omega), update_self, (hQ0 b).out]
    simp
  have Qy : ∀ b r j, 0 < j → j < n + 1 → (Q b).eval r j = r j := by
    intro b r j h1 h2
    simp only [Q, Prog.eval]
    rw [copy_eval (by omega) (by omega) (by omega), update_of_ne (by omega), update_of_ne (by omega), (hQ0 b).keep _ _ (by omega) (by omega)]
  obtain ⟨k0, hk0⟩ := P.bounded
  have hb := fun b => (Q b).bounded
  choose kb hkb using hb
  let k := k0 + (kb (true, true) + kb (true, false) + kb (false, true) + kb (false, false)) + n + 2
  have bP : ∀ j, P.W j → j < k := fun j h => by have := hk0 j h; omega
  have bQ : ∀ b j, (Q b).W j → j < k := fun b j h => by
    have := hkb b j h
    rcases b with ⟨_ | _, _ | _⟩ <;> omega
  let φ : ℕ → Fin k := fun j => if h : j < k then ⟨j, h⟩ else ⟨0, by omega⟩
  have hφ : ∀ j < k, (φ j).1 = j := fun j h => by simp only [φ]; rw [dite_eq_left h]
  have ev : ∀ (p : Prog ℕ), (∀ j, p.W j → j < k) → ∀ (r : Fin k → ℕ), ∀ j < k, (p.map φ).eval r (φ j) = p.eval (fun j => r (φ j)) j :=
    fun p hb r j hj => (Prog.map_eval hφ p hb _ r (fun _ _ => rfl) j hj).symm
  have ne : ∀ i j, i < k → j < k → i ≠ j → φ i ≠ φ j := fun i j hi hj h => phi_ne hφ hi hj h
  have := finPos (P.map φ)
  have := fun b => finPos ((Q b).map φ)
  refine ⟨k, BS (P.map φ) (fun b => (Q b).map φ), inferInstance, dK (φ (n + 1)) _ _, .inl (entry _), φ 0, fun i => φ (i.1 + 1),
    fun i => ne _ _ (by omega) (by omega) (by omega), fun i j h => ?_, fun r hr s hs => ?_⟩
  · by_contra hij
    exact ne _ _ (by omega) (by omega) (fun e => hij (Fin.ext (by omega))) h
  refine boucle_iff (φ (n + 1)) (φ 0) (fun i : Fin n => φ (i.1 + 1)) _ _ (Prog.map_WF hφ _ bP hP.wf) (fun b => Prog.map_WF hφ _ (bQ b) (Qwf b))
    (fun Y c t => T (List.Vector.ofFn Y) c t) (fun Y c t h => mono _ _ _ h) (fun r => ?_) (fun r => ⟨?_, fun i => ?_⟩)
    (ne _ _ (by omega) (by omega) (by omega)) (fun i => ne _ _ (by omega) (by omega) (by omega)) (fun b r => ⟨?_, fun i => ?_⟩) r hr hs
  · rw [ev P bP r _ (by omega), hP.out]
    simp only [f, List.Vector.ofFn, List.Vector.head_cons, List.Vector.tail_cons]
    by_cases h : T (List.Vector.ofFn fun i : Fin n => r (φ (i.1 + 1))) (r (φ 0)).unpair.1 (r (φ 0)).unpair.2.unpair.2
    · simp [h]
    · simp [h]
  · rw [ev P bP r _ (by omega), hP.keep _ _ (by omega) (by omega)]
  · rw [ev P bP r _ (by omega), hP.keep _ _ (by omega) (by omega)]
  · rw [ev _ (bQ b) r _ (by omega), Qm]
  · rw [ev _ (bQ b) r _ (by omega), Qy _ _ _ (by omega) (by omega)]
end M22x18.Cop
