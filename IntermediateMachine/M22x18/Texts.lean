import IntermediateMachine.M22x18.PhaseSystem
import IntermediateMachine.M22x18.QueueLanguage
import IntermediateMachine.M22x18.CyclicTag
/-! PART A: the text `P.txt` simulates the phase system `P`. -/
namespace M22x18
namespace PS
variable (P : PS)

def K : ℕ := P.M * (P.r + 2)
def f (p : ℕ) : List Bool := P.app (p % P.K)

theorem f_per (p : ℕ) : P.f (p + P.K) = P.f p := by simp [f]

theorem om_pos (hM : 0 < P.M) (a : ℕ) : 0 < P.om a := by
  unfold om; split
  · exact hM
  · omega

theorem om_le (hM : 0 < P.M) (a : ℕ) : P.om a ≤ P.M := by
  unfold om; split
  · exact le_refl _
  · exact (Nat.mod_lt _ hM).le

theorem om_mod (a : ℕ) : P.om a % P.M = P.wt a % P.M := by
  unfold om; split
  · rename_i h; rw [h]; simp
  · simp

theorem code_length (hM : 0 < P.M) (a : ℕ) (ha : a < P.r) :
    (P.code a).length = (P.r + 2) * P.om a := by
  have h1 : P.r + 2 ≤ (P.r + 2) * P.om a := Nat.le_mul_of_pos_right _ (P.om_pos hM a)
  simp only [code, List.length_append, List.length_replicate, List.length_cons]
  generalize (P.r + 2) * P.om a = L at *
  omega

theorem code_length_le (hM : 0 < P.M) (a : ℕ) (ha : a < P.r) :
    (P.code a).length ≤ (P.r + 2) * P.M := by
  rw [P.code_length hM a ha]; exact Nat.mul_le_mul_left _ (P.om_le hM a)

theorem ct_false (g : ℕ → List Bool) : ∀ (n : ℕ) (q : List Bool) (p : ℕ),
    (ct g)^[n] (List.replicate n false ++ q, p) = (q, p + n) := by
  intro n
  induction n with
  | zero => intro q p; rfl
  | succ n ih =>
    intro q p
    rw [Function.iterate_succ_apply, List.replicate_succ, List.cons_append]
    show (ct g)^[n] (List.replicate n false ++ q ++ [], p + 1) = _
    rw [List.append_nil, ih]
    have e : p + 1 + n = p + (n + 1) := by omega
    rw [e]

theorem ct_length (g : ℕ → List Bool) : ∀ (n : ℕ) (x : List Bool × ℕ),
    x.1.length ≤ ((ct g)^[n] x).1.length + n := by
  intro n
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply]
    have h1 := ih (ct g x)
    have h2 : x.1.length ≤ (ct g x).1.length + 1 := by
      obtain ⟨q, p⟩ := x
      cases q with
      | nil => simp [ct]
      | cons c q => simp [ct]
    omega

theorem app_slot (x a : ℕ) (ha : a < P.r) :
    P.app ((x * (P.r + 2) + (a + 2)) % (P.M * (P.r + 2))) = (P.W (x % P.M) a).flatMap P.code := by
  have h1 : (x * (P.r + 2) + (a + 2)) % (P.M * (P.r + 2)) % (P.r + 2) = a + 2 := by
    rw [Nat.mod_mul_left_mod, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have h2 : (x * (P.r + 2) + (a + 2)) % (P.M * (P.r + 2)) / (P.r + 2) = x % P.M := by
    rw [Nat.mod_mul_left_div_self, Nat.mul_comm x, Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt (by omega), Nat.add_zero]
  generalize (x * (P.r + 2) + (a + 2)) % (P.M * (P.r + 2)) = s at h1 h2
  have h0 : s ≠ 0 := by rintro rfl; simp at h1
  have h01 : s ≠ 1 := by
    rintro rfl
    rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
  unfold app
  rw [if_neg h0, if_neg h01, h1, h2, if_neg (by omega : ¬ a + 2 < 2)]
  simp

/-- one letter = `(r+2) * om a` steps of the cyclic system -/
theorem ct_letter (hM : 0 < P.M) (x a : ℕ) (ha : a < P.r) (q : List Bool) :
    (ct P.f)^[(P.r + 2) * P.om a] (P.code a ++ q, x * (P.r + 2))
      = (q ++ (P.W (x % P.M) a).flatMap P.code, (x + P.om a) * (P.r + 2)) := by
  have h1 : P.r + 2 ≤ (P.r + 2) * P.om a := Nat.le_mul_of_pos_right _ (P.om_pos hM a)
  have e : (x + P.om a) * (P.r + 2) = x * (P.r + 2) + (P.r + 2) * P.om a := by ring
  rw [e]
  have hc : P.code a = List.replicate (a + 2) false
      ++ true :: List.replicate ((P.r + 2) * P.om a - (a + 3)) false := rfl
  have e2 : P.f (x * (P.r + 2) + (a + 2)) = (P.W (x % P.M) a).flatMap P.code := P.app_slot x a ha
  generalize (P.r + 2) * P.om a = L at *
  obtain ⟨m, rfl⟩ : ∃ m, L = m + (1 + (a + 2)) := ⟨L - (a + 3), by omega⟩
  have e4 : m + (1 + (a + 2)) - (a + 3) = m := by omega
  rw [e4] at hc
  rw [hc, Function.iterate_add_apply, Function.iterate_add_apply, List.append_assoc, ct_false,
    Function.iterate_one]
  show (ct P.f)^[m] (List.replicate m false ++ q
      ++ P.f (x * (P.r + 2) + (a + 2)), x * (P.r + 2) + (a + 2) + 1) = _
  rw [List.append_assoc, ct_false, e2]
  have e3 : x * (P.r + 2) + (a + 2) + 1 + m = x * (P.r + 2) + (m + (1 + (a + 2))) := by omega
  rw [e3]

theorem step_phase (x a : ℕ) : (x % P.M + P.wt a) % P.M = (x + P.om a) % P.M := by
  rw [Nat.add_mod x, P.om_mod, Nat.add_mod (x % P.M), Nat.mod_mod]

theorem PH_to_CH (hP : P.WF) : ∀ (n : ℕ) (v : List ℕ) (x : ℕ), (∀ a ∈ v, a < P.r) →
    (P.step^[n] (v, x % P.M)).1 = [] → CH P.f (v.flatMap P.code) (x * (P.r + 2)) := by
  intro n
  induction n with
  | zero => intro v x _ h; simp at h; subst h; exact ⟨0, rfl⟩
  | succ n ih =>
    intro v x hv h
    cases v with
    | nil => exact ⟨0, rfl⟩
    | cons a v =>
      rw [Function.iterate_succ_apply] at h
      have ha : a < P.r := hv a (by simp)
      have h' : (P.step^[n] (v ++ P.W (x % P.M) a, (x + P.om a) % P.M)).1 = [] := by
        rw [← P.step_phase]; exact h
      have hv' : ∀ b ∈ v ++ P.W (x % P.M) a, b < P.r := by
        intro b hb
        rcases List.mem_append.1 hb with hb | hb
        · exact hv b (List.mem_cons_of_mem _ hb)
        · exact hP.W _ (Nat.mod_lt _ hP.M) a ha b hb
      obtain ⟨m, hm⟩ := ih _ _ hv' h'
      refine ⟨m + (P.r + 2) * P.om a, ?_⟩
      rw [Function.iterate_add_apply, List.flatMap_cons, P.ct_letter hP.M x a ha]
      rw [List.flatMap_append] at hm
      exact hm

theorem CH_to_PH (hP : P.WF) : ∀ (n : ℕ) (v : List ℕ) (x : ℕ), (∀ a ∈ v, a < P.r) →
    ((ct P.f)^[n] (v.flatMap P.code, x * (P.r + 2))).1 = [] → P.Halts v (x % P.M) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v x hv h
    cases v with
    | nil => exact ⟨0, rfl⟩
    | cons a v =>
      have ha : a < P.r := hv a (by simp)
      have hv' : ∀ b ∈ v ++ P.W (x % P.M) a, b < P.r := by
        intro b hb
        rcases List.mem_append.1 hb with hb | hb
        · exact hv b (List.mem_cons_of_mem _ hb)
        · exact hP.W _ (Nat.mod_lt _ hP.M) a ha b hb
      have hL : 0 < (P.r + 2) * P.om a := Nat.mul_pos (by omega) (P.om_pos hP.M a)
      have hn : (P.r + 2) * P.om a ≤ n := by
        have h1 := ct_length P.f n ((a :: v).flatMap P.code, x * (P.r + 2))
        rw [h] at h1
        simp only [List.flatMap_cons, List.length_append, List.length_nil, Nat.zero_add] at h1
        rw [P.code_length hP.M a ha] at h1
        omega
      have e : n = (n - (P.r + 2) * P.om a) + (P.r + 2) * P.om a := by omega
      rw [e, Function.iterate_add_apply, List.flatMap_cons, P.ct_letter hP.M x a ha,
        ← List.flatMap_append] at h
      obtain ⟨m, hm⟩ := ih _ (by omega) _ _ hv' h
      refine ⟨m + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      show (P.step^[m] (v ++ P.W (x % P.M) a, (x % P.M + P.wt a) % P.M)).1 = []
      rw [P.step_phase]; exact hm

theorem CH_iff_PH (hP : P.WF) (v : List ℕ) (hv : ∀ a ∈ v, a < P.r) :
    CH P.f (v.flatMap P.code) 0 ↔ P.Halts v 0 := by
  have e1 : (0 : ℕ) = 0 * (P.r + 2) := by simp
  have e2 : (0 : ℕ) = 0 % P.M := by simp
  constructor
  · rintro ⟨n, hn⟩
    rw [e2]
    exact P.CH_to_PH hP n v 0 hv (by rw [← e1]; exact hn)
  · rintro ⟨n, hn⟩
    rw [e1]
    exact P.PH_to_CH hP n v 0 hv (by rw [← e2]; exact hn)

/-! ### the text -/
def cs : List Cmd := ((List.range' 0 P.K).map P.f).flatMap blk

theorem parse_txt : parse P.txt = P.cs := by
  unfold txt cs
  rw [parse_bloc, List.range_eq_range']
  congr 1
  apply List.map_congr_left
  intro p hp
  have : p < P.M * (P.r + 2) := by simpa using hp
  simp [f, K, Nat.mod_eq_of_lt this]

theorem cs_eq (hP : P.WF) : ∃ rest, P.cs = blk (P.code 0) ++ (blk (P.code 1) ++ rest) := by
  have hK : 2 ≤ P.K := by
    have := Nat.mul_le_mul hP.M (show 2 ≤ P.r + 2 by omega)
    unfold K; omega
  obtain ⟨k, hk⟩ : ∃ k, P.K = k + 2 := ⟨P.K - 2, by omega⟩
  refine ⟨((List.range' 2 k).map P.f).flatMap blk, ?_⟩
  have f0 : P.f 0 = P.code 0 := by simp [f, app]
  have f1 : P.f 1 = P.code 1 := by
    have : 1 % P.K = 1 := Nat.mod_eq_of_lt (by omega)
    simp [f, app, this]
  unfold cs
  rw [hk, List.range'_succ, List.range'_succ, List.map_cons, List.map_cons, List.flatMap_cons,
    List.flatMap_cons, f0, f1]

theorem RH_bits (hP : P.WF) (v : List ℕ) (hv : ∀ a ∈ v, a < P.r) (u T : ℕ) :
    RH P.cs ((v.flatMap P.code).map Cell.bit) u T ↔ P.Halts v 0 := by
  have hK : 0 < P.K := Nat.mul_pos hP.M (by omega)
  exact (RH_iff_CH P.f P.K hK P.f_per _ u T).trans (P.CH_iff_PH hP v hv)

/-- the rounds with a token: each one appends the code of 0 -/
theorem RH_toks (hP : P.WF) : ∀ (j : ℕ) (w : List Bool) (u T : ℕ), ∃ u' T',
    (RH P.cs (List.replicate j Cell.tok ++ w.map Cell.bit) u T ↔
      RH P.cs ((w ++ (List.replicate j 0).flatMap P.code).map Cell.bit) u' T') := by
  obtain ⟨rest, hr⟩ := P.cs_eq hP
  intro j
  induction j with
  | zero => intro w u T; exact ⟨u, T, by simp⟩
  | succ j ih =>
    intro w u T
    have h1 : round P.cs (List.replicate (j + 1) Cell.tok ++ w.map Cell.bit) u
        = some (List.replicate j Cell.tok ++ (w ++ P.code 0).map Cell.bit, u + 1) := by
      rw [hr, List.replicate_succ, List.cons_append, round_blk_tok]; simp
    obtain ⟨u', T', h2⟩ := ih (w ++ P.code 0) (u + 1) (T + 1)
    refine ⟨u', T', (RH_of_round_some T h1).trans (h2.trans ?_)⟩
    simp [List.replicate_succ]

end PS

theorem partieA : PartieA := by
  intro P hP
  have hr := hP.r
  have hM := hP.M
  obtain ⟨rest, hcs⟩ := P.cs_eq hP
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- x
    show RH (parse P.txt) [Cell.tok] 0 0 ↔ _
    rw [P.parse_txt]
    have h1 : round P.cs [Cell.tok] 0 = some (([0].flatMap P.code).map Cell.bit, 0 + 1) := by
      rw [hcs, round_blk_tok]; simp
    refine (RH_of_round_some 0 h1).trans (P.RH_bits hP [0] ?_ _ _)
    intro a ha; simp at ha; omega
  · -- fin (final run)
    intro s hs
    obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := ⟨s - 1, by omega⟩
    show RH (parse P.txt) (Cell.spec :: List.replicate (j + 1) Cell.tok) 0 0 ↔ _
    rw [P.parse_txt]
    have h1 : round P.cs (Cell.spec :: List.replicate (j + 1) Cell.tok) 0
        = some (List.replicate j Cell.tok ++ (P.code 0 ++ P.code 1).map Cell.bit, 0 + 1 + 1) := by
      rw [hcs, round_blk_spec, List.replicate_succ, List.cons_append, round_blk_tok]; simp
    obtain ⟨u', T', h2⟩ := P.RH_toks hP j (P.code 0 ++ P.code 1) (0 + 1 + 1) (0 + 1)
    have e : P.code 0 ++ P.code 1 ++ (List.replicate j 0).flatMap P.code
        = (0 :: 1 :: List.replicate j 0).flatMap P.code := by simp
    rw [e] at h2
    have e2 : j + 1 - 1 = j := by omega
    rw [e2]
    refine (RH_of_round_some 0 h1).trans (h2.trans (P.RH_bits hP _ ?_ _ _))
    intro a ha
    simp at ha
    omega
  · -- head
    have hK : 0 < P.M * (P.r + 2) := Nat.mul_pos hM (by omega)
    obtain ⟨k, hk⟩ : ∃ k, P.M * (P.r + 2) = k + 1 := ⟨P.M * (P.r + 2) - 1, by omega⟩
    simp [PS.txt, hk, List.range_succ_eq_map, bloc, PS.app, PS.code, List.replicate_succ]
  · -- ge
    have h : ∀ As : List (List Bool), As.length ≤ (bloc As).length := by
      intro As
      induction As with
      | nil => simp [bloc]
      | cons A As ih =>
        have e : bloc (A :: As) = (A.flatMap fun x => [true, x]) ++ false :: bloc As := by
          simp [bloc]
        rw [e]; simp; omega
    have h1 := h ((List.range (P.M * (P.r + 2))).map P.app)
    simp only [List.length_map, List.length_range] at h1
    have h2 : 1 * (P.r + 2) ≤ P.M * (P.r + 2) := Nat.mul_le_mul_right _ hM
    unfold PS.txt
    omega
  · -- le
    intro l hl
    have h : ∀ (B : ℕ) (As : List (List Bool)), (∀ A ∈ As, A.length ≤ B) →
        (bloc As).length ≤ As.length * (1 + 2 * B) := by
      intro B As
      induction As with
      | nil => intro _; simp [bloc]
      | cons A As ih =>
        intro hA
        have e : bloc (A :: As) = (A.flatMap fun x => [true, x]) ++ false :: bloc As := by
          simp [bloc]
        have h1 := ih (fun A' hA' => hA A' (List.mem_cons_of_mem _ hA'))
        have h2 := hA A (by simp)
        have h3 : (A.flatMap fun x => [true, x]).length = 2 * A.length := by
          induction A with
          | nil => rfl
          | cons x A ihA => simp [List.flatMap_cons] at *; omega
        have e5 : (As.length + 1) * (1 + 2 * B) = As.length * (1 + 2 * B) + (1 + 2 * B) := by ring
        rw [e, List.length_append, List.length_cons, h3, List.length_cons, e5]
        omega
    have hc : ∀ w : List ℕ, (∀ b ∈ w, b < P.r) →
        (w.flatMap P.code).length ≤ w.length * ((P.r + 2) * P.M) := by
      intro w
      induction w with
      | nil => intro _; simp
      | cons b w ih =>
        intro hw
        have h1 := ih (fun b' hb' => hw b' (List.mem_cons_of_mem _ hb'))
        have h2 := P.code_length_le hM b (hw b (by simp))
        rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        omega
    have h1 := h ((l + 1) * ((P.r + 2) * P.M)) ((List.range (P.M * (P.r + 2))).map P.app) (by
      intro A hA
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hA
      have hp' : p < P.M * (P.r + 2) := by simpa using hp
      have hX : (P.r + 2) * P.M ≤ (l + 1) * ((P.r + 2) * P.M) := Nat.le_mul_of_pos_left _ (by omega)
      unfold PS.app
      split
      · exact le_trans (P.code_length_le hM 0 (by omega)) hX
      · split
        · exact le_trans (P.code_length_le hM 1 (by omega)) hX
        · split
          · simp
          · rename_i h3
            have hh : p / (P.r + 2) < P.M := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hp')
            have ha : p % (P.r + 2) - 2 < P.r := by
              have := Nat.mod_lt p (show 0 < P.r + 2 by omega); omega
            have h4 := hc _ (hP.W _ hh _ ha)
            have h5 := hl _ hh _ ha
            have h6 := Nat.mul_le_mul_right ((P.r + 2) * P.M) h5
            have h7 : l * ((P.r + 2) * P.M) ≤ (l + 1) * ((P.r + 2) * P.M) :=
              Nat.mul_le_mul_right _ (by omega)
            omega)
    simp only [List.length_map, List.length_range] at h1
    unfold PS.txt
    have e : 2 * ((l + 1) * ((P.r + 2) * P.M)) = 2 * (l + 1) * ((P.r + 2) * P.M) := by ring
    rw [e] at h1
    exact h1

end M22x18
