import IntermediateMachine.Degree.Omega
/-! The effective side of Omega: `Left` is c.e. -/
namespace PoC

theorem raw_prim : PrimrecPred fun q : (ℕ × ℕ) × (ℕ × ℕ) => raw q.1.1 q.1.2 q.2.1 q.2.2 := by
  have e : Primrec fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => p.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have n : Primrec fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => p.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have s : Primrec fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => p.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have i : Primrec fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => p.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have d := Primrec.nat_div.comp i ((prim_pow 4).comp (Primrec.nat_sub.comp s Primrec.snd))
  exact prim_exists_lt (P := fun (q : (ℕ × ℕ) × (ℕ × ℕ)) r =>
      halts q.1.1 (Nat.pair q.1.2 (Nat.pair r (q.2.2 / 4 ^ (q.2.1 - r)))) q.2.1)
    (f := fun q => q.2.1 + 1)
    (halts_prim.comp ((e.pair (Primrec₂.natPair.comp n (Primrec₂.natPair.comp Primrec.snd d))).pair s))
    (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))

theorem good_prim : PrimrecPred fun q : (ℕ × ℕ) × ℕ => good q.1.1 q.1.2 q.2 := by
  have h : PrimrecPred fun p : ((ℕ × ℕ) × ℕ) × ℕ => raw p.1.1.1 p.1.1.2 p.1.2 p.2 :=
    raw_prim.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
  have c := (prim_count (P := fun (q : (ℕ × ℕ) × ℕ) i => raw q.1.1 q.1.2 q.2 i) h).comp
    Primrec.id ((prim_pow 4).comp Primrec.snd)
  exact Primrec.nat_le.comp
    (Primrec.nat_mul.comp c ((prim_pow 2).comp (Primrec.snd.comp Primrec.fst)))
    ((prim_pow 4).comp Primrec.snd)

theorem cov_prim : PrimrecPred fun q : (ℕ × ℕ) × (ℕ × ℕ) => Cov q.1.1 q.1.2 q.2.1 q.2.2 := by
  have en : Primrec fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
  have s : Primrec fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => p.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have i : Primrec fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => p.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have d := Primrec.nat_div.comp i ((prim_pow 4).comp (Primrec.nat_sub.comp s Primrec.snd))
  exact prim_exists_lt (P := fun (q : (ℕ × ℕ) × (ℕ × ℕ)) r =>
      good q.1.1 q.1.2 r ∧ raw q.1.1 q.1.2 r (q.2.2 / 4 ^ (q.2.1 - r)))
    (f := fun q => q.2.1 + 1)
    ((good_prim.comp (en.pair Primrec.snd)).and (raw_prim.comp (en.pair (Primrec.snd.pair d))))
    (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))

theorem bad_prim : PrimrecPred fun q : ℕ × ℕ => Bad q.1 q.2 :=
  prim_exists_lt (P := fun (q : ℕ × ℕ) e => Cov e (e + 2) q.1 q.2) (f := fun q => q.1)
    (cov_prim.comp ((Primrec.snd.pair (Primrec.nat_add.comp Primrec.snd (Primrec.const 2))).pair
      Primrec.fst)) Primrec.fst

/-- Decidable version of `Left`, with witness `d`. -/
def LeftAt (l i d : ℕ) : Prop := ∀ j < i * 4 ^ d, Bad (l + d) j

theorem leftAt_prim : PrimrecPred fun q : (ℕ × ℕ) × ℕ => LeftAt q.1.1 q.1.2 q.2 :=
  prim_forall_lt (P := fun (q : (ℕ × ℕ) × ℕ) j => Bad (q.1.1 + q.2) j)
    (f := fun q => q.1.2 * 4 ^ q.2)
    (bad_prim.comp ((Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) ((prim_pow 4).comp Primrec.snd))

/-- The watcher: one program `c`, which halts on `4^l + i` iff `i ≤ Omega|l`. -/
theorem watcher : ∃ c, ∀ l i, i < 4 ^ l → ((∃ t, halts c (4 ^ l + i) t) ↔ i ≤ om l) := by
  have h : REPred fun y : ℕ => ∃ d, ∃ l < y, 4 ^ l ≤ y ∧ y < 2 * 4 ^ l ∧ LeftAt l (y - 4 ^ l) d := by
    refine re_exists (prim_exists_lt (P := fun (q : ℕ × ℕ) l =>
      4 ^ l ≤ q.1 ∧ q.1 < 2 * 4 ^ l ∧ LeftAt l (q.1 - 4 ^ l) q.2) (f := fun q => q.1) ?_ Primrec.fst)
    have y : Primrec fun p : (ℕ × ℕ) × ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
    have w : Primrec fun p : (ℕ × ℕ) × ℕ => 4 ^ p.2 := (prim_pow 4).comp Primrec.snd
    exact (Primrec.nat_le.comp w y).and ((Primrec.nat_lt.comp y
      (Primrec.nat_mul.comp (Primrec.const 2) w)).and
      (leftAt_prim.comp ((Primrec.snd.pair (Primrec.nat_sub.comp y w)).pair
        (Primrec.snd.comp Primrec.fst))))
  obtain ⟨c, hc⟩ := re_code h
  refine ⟨c, fun l i hi => ?_⟩
  rw [← left_iff]
  refine (hc (4 ^ l + i)).symm.trans ⟨?_, ?_⟩
  · rintro ⟨d, l', _, h1, h2, h3⟩
    have : l' = l := by
      rcases lt_trichotomy l' l with h | h | h
      · have := Nat.pow_le_pow_right (show 0 < 4 by norm_num) h
        rw [pow_succ] at this; omega
      · exact h
      · have := Nat.pow_le_pow_right (show 0 < 4 by norm_num) h
        rw [pow_succ] at this; omega
    subst this
    rw [Nat.add_sub_cancel_left] at h3
    exact ⟨d, h3⟩
  · rintro ⟨d, h3⟩
    refine ⟨d, l, ?_, by omega, by omega, ?_⟩
    · have := Nat.lt_pow_self (show 1 < 4 by norm_num) (n := l); omega
    · rw [Nat.add_sub_cancel_left]; exact h3

end PoC
