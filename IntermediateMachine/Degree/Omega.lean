import IntermediateMachine.Degree.SetA
import IntermediateMachine.Degree.Counting
/-! Omega, without real numbers or measure. A word of length `s` in base 4 is a number `i < 4^s`;
its prefix of length `r` is `i / 4^(s-r)`. -/
open Nat.Partrec Nat.Partrec.Code
namespace PoC

/-- Test number `e`, at level `n`, covers the word `i` (of length `s`) within time `s`. -/
def raw (e n s i : ℕ) : Prop :=
  ∃ r < s + 1, halts e (Nat.pair n (Nat.pair r (i / 4 ^ (s - r)))) s
instance (e n s i : ℕ) : Decidable (raw e n s i) := inferInstanceAs (Decidable (∃ r < s + 1, _))
/-- At time `s` the test respects its budget `2^-n`. -/
def good (e n s : ℕ) : Prop := Nat.count (raw e n s) (4 ^ s) * 2 ^ n ≤ 4 ^ s
instance (e n s : ℕ) : Decidable (good e n s) := inferInstanceAs (Decidable (_ ≤ _))
def Cov (e n s i : ℕ) : Prop := ∃ s' < s + 1, good e n s' ∧ raw e n s' (i / 4 ^ (s - s'))
instance (e n s i : ℕ) : Decidable (Cov e n s i) := inferInstanceAs (Decidable (∃ r < s + 1, _))
/-- The word `i` of length `s` is forbidden at time `s`. -/
def Bad (s i : ℕ) : Prop := ∃ e < s, Cov e (e + 2) s i
instance (s i : ℕ) : Decidable (Bad s i) := inferInstanceAs (Decidable (∃ e < s, _))
/-- `i ≤ Omega|l`: everything to the left of `i` is forbidden at some time. -/
def Left (l i : ℕ) : Prop := ∃ d, ∀ j < i * 4 ^ d, Bad (l + d) j

theorem raw_mono {e n s s' i : ℕ} (h : s' ≤ s) (H : raw e n s' (i / 4 ^ (s - s'))) :
    raw e n s i := by
  obtain ⟨r, hr, H⟩ := H
  rw [div_pow_div 4 (by omega) h] at H
  exact ⟨r, by omega, halts_mono h H⟩

theorem cov_mono {e n s s' i : ℕ} (h : s' ≤ s) (H : Cov e n s' (i / 4 ^ (s - s'))) :
    Cov e n s i := by
  obtain ⟨r, hr, hg, H⟩ := H
  rw [div_pow_div 4 (by omega) h] at H
  exact ⟨r, by omega, hg, H⟩

theorem bad_mono {s s' i : ℕ} (h : s' ≤ s) (H : Bad s' (i / 4 ^ (s - s'))) : Bad s i := by
  obtain ⟨e, he, H⟩ := H
  exact ⟨e, by omega, cov_mono h H⟩

theorem cov_count (e n s : ℕ) : Nat.count (Cov e n s) (4 ^ s) * 2 ^ n ≤ 4 ^ s := by
  by_cases h : ∃ s' ≤ s, good e n s'
  · obtain ⟨s', hs', hg'⟩ := h
    set g := Nat.findGreatest (good e n) s with hgdef
    have hg : good e n g := Nat.findGreatest_spec hs' hg'
    have hgs : g ≤ s := Nat.findGreatest_le s
    have hsub : ∀ i < 4 ^ s, Cov e n s i → raw e n g (i / 4 ^ (s - g)) := by
      rintro i _ ⟨r, hr, hgr, H⟩
      have hrg : r ≤ g := Nat.le_findGreatest (by omega) hgr
      refine raw_mono hrg ?_
      rwa [div_pow_div 4 hrg hgs]
    have e4 : 4 ^ s = 4 ^ g * 4 ^ (s - g) := by rw [← pow_add]; congr 1; omega
    have h1 := Nat.count_mono_left hsub
    have h2 : Nat.count (fun i => raw e n g (i / 4 ^ (s - g))) (4 ^ s)
        = Nat.count (raw e n g) (4 ^ g) * 4 ^ (s - g) := by
      rw [e4]; exact count_block (raw e n g) (by positivity) _
    rw [h2] at h1
    calc _ ≤ Nat.count (raw e n g) (4 ^ g) * 4 ^ (s - g) * 2 ^ n := Nat.mul_le_mul_right _ h1
      _ = Nat.count (raw e n g) (4 ^ g) * 2 ^ n * 4 ^ (s - g) := by ring
      _ ≤ 4 ^ g * 4 ^ (s - g) := Nat.mul_le_mul_right _ hg
      _ = 4 ^ s := e4.symm
  · have : Nat.count (Cov e n s) (4 ^ s) = 0 :=
      Nat.count_of_forall_not fun i _ ⟨r, hr, hg, _⟩ => h ⟨r, by omega, hg⟩
    simp [this]

theorem bad_count (s : ℕ) : 2 * Nat.count (Bad s) (4 ^ s) ≤ 4 ^ s :=
  le_trans (Nat.mul_le_mul_left 2 (count_exists_le (fun e => Cov e (e + 2) s) s (4 ^ s)))
    (geo' (fun e => cov_count e (e + 2) s) s)

theorem left_mono {l i j : ℕ} (h : i ≤ j) (H : Left l j) : Left l i := by
  obtain ⟨d, H⟩ := H
  exact ⟨d, fun k hk => H k (lt_of_lt_of_le hk (Nat.mul_le_mul_right _ h))⟩

theorem left_zero (l : ℕ) : Left l 0 := ⟨0, by simp⟩

theorem not_left_top (l : ℕ) : ¬ Left l (4 ^ l) := by
  rintro ⟨d, H⟩
  have h1 := bad_count (l + d)
  rw [Nat.count_of_forall (fun j hj => H j (by rwa [← pow_add]))] at h1
  have : 0 < 4 ^ (l + d) := by positivity
  omega

theorem left_step (l i : ℕ) : Left l i ↔ Left (l + 1) (4 * i) := by
  constructor
  · rintro ⟨d, H⟩
    refine ⟨d, fun j hj => ?_⟩
    refine bad_mono (s' := l + d) (by omega) (H _ ?_)
    have : l + 1 + d - (l + d) = 1 := by omega
    rw [this, pow_one, Nat.div_lt_iff_lt_mul (by norm_num)]
    calc j < _ := hj
      _ = _ := by ring
  · rintro ⟨d, H⟩
    refine ⟨d + 1, fun j hj => ?_⟩
    have := H j (by calc j < _ := hj
                      _ = _ := by ring)
    rwa [show l + (d + 1) = l + 1 + d by omega]

open Classical in
/-- The prefix of length `l` of Omega, as a number `< 4^l`. -/
noncomputable def om (l : ℕ) : ℕ := Nat.findGreatest (Left l) (4 ^ l)

theorem om_left (l : ℕ) : Left l (om l) := by
  classical exact Nat.findGreatest_spec (Nat.zero_le _) (left_zero l)

theorem om_lt (l : ℕ) : om l < 4 ^ l := by
  classical
  refine lt_of_le_of_ne (Nat.findGreatest_le _) fun h => not_left_top l ?_
  have := om_left l
  rwa [h] at this

theorem left_iff (l i : ℕ) : Left l i ↔ i ≤ om l := by
  classical
  refine ⟨fun h => ?_, fun h => left_mono h (om_left l)⟩
  by_contra hc
  rcases le_total i (4 ^ l) with h' | h'
  · exact hc (Nat.le_findGreatest h' h)
  · exact not_left_top l (left_mono h' h)

theorem om_step (l : ℕ) : om (l + 1) / 4 = om l := by
  have h1 := (left_iff _ _).1 ((left_step l (om l)).1 (om_left l))
  have h2 : ¬ 4 * (om l + 1) ≤ om (l + 1) := fun h => by
    have := (left_iff _ _).1 ((left_step l (om l + 1)).2 ((left_iff _ _).2 h))
    omega
  omega

theorem om_prefix {r s : ℕ} (h : r ≤ s) : om s / 4 ^ (s - r) = om r := by
  induction s, h using Nat.le_induction with
  | base => simp
  | succ s h ih =>
    rw [show s + 1 - r = (s - r) + 1 by omega, pow_succ', ← Nat.div_div_eq_div_mul, om_step, ih]

/-- Omega is never forbidden. -/
theorem om_not_bad (s : ℕ) : ¬ Bad s (om s) := by
  intro hb
  obtain ⟨d, H⟩ := om_left s
  have : Left s (om s + 1) := by
    refine ⟨d, fun j hj => ?_⟩
    rcases lt_or_ge j (om s * 4 ^ d) with h | h
    · exact H j h
    · refine bad_mono (s' := s) (by omega) ?_
      have : j / 4 ^ (s + d - s) = om s := by
        rw [show s + d - s = d by omega]
        exact Nat.div_eq_of_lt_le h hj
      rwa [this]
  have := (left_iff _ _).1 this
  omega

/-- Every c.e. set is the domain of a numbered program. -/
theorem re_code {α : Type*} [Primcodable α] {R : α → Prop} (h : REPred R) :
    ∃ e, ∀ a, R a ↔ ∃ t, halts e (Encodable.encode a) t := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 (show Nat.Partrec _ from h)
  refine ⟨Encodable.encode c, fun a => ?_⟩
  rw [← dom_iff, Denumerable.ofNat_encode, hc]
  simp [Part.assert]

open Classical in
/-- Omega is random: it escapes every c.e. test `W` whose level `n` has measure `≤ 2^-n`. -/
theorem om_random {W : ℕ × ℕ × ℕ → Prop} (hW : REPred W)
    (bound : ∀ n s, Nat.count (fun i => ∃ r ≤ s, W (n, r, i / 4 ^ (s - r))) (4 ^ s) * 2 ^ n
      ≤ 4 ^ s) : ∃ n, ∀ r, ¬ W (n, r, om r) := by
  obtain ⟨e, he⟩ := re_code hW
  refine ⟨e + 2, fun r hr => ?_⟩
  obtain ⟨t, ht⟩ := (he _).1 hr
  set s := max (max r t) (e + 1)
  have hrs : r ≤ s := (le_max_left r t).trans (le_max_left _ _)
  have hts : t ≤ s := (le_max_right r t).trans (le_max_left _ _)
  have hes : e + 1 ≤ s := le_max_right _ _
  refine om_not_bad s ⟨e, hes, s, by omega, ?_, ?_⟩
  · refine le_trans (Nat.mul_le_mul_right _ (Nat.count_mono_left ?_)) (bound (e + 2) s)
    rintro i _ ⟨q, hq, H⟩
    exact ⟨q, by omega, (he (e + 2, q, i / 4 ^ (s - q))).2 ⟨s, H⟩⟩
  · refine ⟨r, by omega, ?_⟩
    simp only [Nat.sub_self, pow_zero, Nat.div_one]
    rw [om_prefix hrs]
    exact halts_mono hts ht

end PoC
