import IntermediateMachine.A3.Term.Reader
import IntermediateMachine.A3.Texts
/-! The watchers: `M` (one stream of ticks per program), `GEN` and `DBL` (all the programs of a given length). -/
namespace A3.Term
open A3 (Tm State HaltsWithin read readF)
open PoC (lg)

/-- The computation halts exactly at tick `k`. -/
def StopsAt (st : State) (k : ℕ) : Prop := HaltsWithin st k ∧ ∀ k' < k, ¬ HaltsWithin st k'

abbrev fixM (em : List Cl) : Cl := fixC (.mk cM em)

theorem watcher {st γ Z} (h : ∀ s, Fut (Z, s) fun B => ∃ l w em, Simulates st l [] ∧ BitStream γ w ∧
      B = (.mk cM em, fixM em :: l :: w :: s)) : BitStream (fun k => γ k ∨ StopsAt st k) Z := by
  refine ⟨fun β Z => BitStream β Z ∨ ∃ st γ, β = (fun k => γ k ∨ StopsAt st k) ∧
    ∀ s, Fut (Z, s) fun B => ∃ l w em, Simulates st l [] ∧ BitStream γ w ∧ B = (.mk cM em, fixM em :: l :: w :: s),
    .inr ⟨st, γ, rfl, h⟩, ?_⟩
  rintro β Z (h | ⟨st, γ, rfl, h⟩)
  · exact h.out.mono (fun _ h => h) fun _ => .inl
  intro k s
  refine (h (k :: s)).andThen ?_
  rintro _ ⟨l, w, em, hl, hw, rfl⟩
  adv; refine hw.out.use fun b w' hb hw' => ?_
  adv
  rcases simulates_cases l [] _ st le_rfl hl with ⟨h0, h1⟩ | ⟨h0, st', h1, h2⟩
  · refine (h1 _).andThen ?_
    rintro _ ⟨e, rfl⟩
    adv
    refine fut_now ⟨_, _, ?_, .inl ?_, rfl⟩
    · refine ⟨fun h => absurd (.inr ⟨h0, fun _ h => absurd h (Nat.not_lt_zero _)⟩) h, fun _ x y s => ?_⟩
      adv; exact fut_now rfl
    · have : (fun i => γ (i + 1) ∨ StopsAt st (i + 1)) = fun i => γ (i + 1) := by
        funext i; apply propext
        exact ⟨fun h => h.resolve_right fun h => h.2 0 (Nat.succ_pos _) h0, .inl⟩
      rw [this]; exact hw'
  · refine (h2 _ _).andThen ?_
    rintro _ ⟨k', u, rfl, hu⟩
    adv
    refine fut_now ⟨_, _, ?_, .inr ⟨st', fun i => γ (i + 1), ?_, fun s => ?_⟩, rfl⟩
    · have : (γ 0 ∨ StopsAt st 0) = γ 0 := propext ⟨fun h => h.resolve_right fun h => h0 h.1, .inl⟩
      simp only [this]; exact hb
    · funext i; apply propext
      refine or_congr .rfl ⟨fun h => ⟨(h1 i).1 h.1, fun k hk a => h.2 (k + 1) (by omega) ((h1 k).2 a)⟩,
        fun h => ⟨(h1 i).2 h.1, fun k hk a => ?_⟩⟩
      cases k with
      | zero => exact h0 a
      | succ k => exact h.2 k (by omega) ((h1 k).1 a)
    · adv until cM; exact fut_now ⟨_, _, _, hu, hw', rfl⟩

/-! ### Program texts -/
theorem foldl_bits (l : List Bool) : ∃ r < 2 ^ l.length, ∀ a, l.foldl (fun x b => 2 * x + b.toNat) a = 2 ^ l.length * a + r := by
  induction l with
  | nil => exact ⟨0, by simp, fun a => by simp⟩
  | cons b l ih =>
    obtain ⟨r, h, e⟩ := ih
    refine ⟨2 ^ l.length * b.toNat + r, ?_, fun a => ?_⟩
    · have : b.toNat ≤ 1 := by cases b <;> simp
      rw [List.length_cons, pow_succ]; nlinarith
    · rw [List.foldl_cons, e, List.length_cons, pow_succ]; ring
theorem lg_rowNumber (l : List Bool) : lg (rowNumber l) = l.length := by
  obtain ⟨r, h, e⟩ := foldl_bits l
  unfold rowNumber; rw [e]
  exact A3.lg_eq (by omega) (by rw [pow_succ]; omega)
/-- The text `l`, followed by zeros. -/
def textStream (l : List Bool) : ℕ → Prop := textBits (rowNumber l) l.length
theorem textStream_nil : textStream [] = fun _ => False := by funext i; simp [textStream, textBits]
theorem textStream_zero (b l) : textStream (b :: l) 0 ↔ b = true := by
  obtain ⟨r, h, e⟩ := foldl_bits l
  unfold textStream textBits rowNumber
  rw [List.foldl_cons, e, List.length_cons, show l.length + 1 - 1 - 0 = l.length by omega,
    Nat.testBit_two_pow_mul_add _ h]
  cases b <;> simp
theorem textStream_succ (b l) : (fun i => textStream (b :: l) (i + 1)) = textStream l := by
  obtain ⟨r, h, e⟩ := foldl_bits l
  funext i
  unfold textStream
  rw [List.length_cons, show textBits (rowNumber (b :: l)) (l.length + 1) (i + 1) = textBits (rowNumber (b :: l)) l.length i from
    congrFun (textBits_succ _ _) i]
  unfold textBits rowNumber
  apply propext
  refine and_congr_right fun hi => ?_
  rw [List.foldl_cons, e, e, Nat.testBit_two_pow_mul_add _ h, Nat.testBit_two_pow_mul_add _ h]
  simp [show l.length - 1 - i < l.length by omega]
theorem bitStream_cons {b l B p Z} (hB : IsBit (b = true) B) (hp : BitStream (textStream l) p)
    (h : ∀ k s, Fut (Z, k :: s) (· = (k, B :: p :: s))) : BitStream (textStream (b :: l)) Z := by
  apply BitStream.mk
  intro k s
  refine use_eq (h k s) (fut_now ⟨_, _, ?_, ?_, rfl⟩)
  · simp only [textStream_zero]; exact hB
  · rw [textStream_succ]; exact hp
theorem isBit_false (e) : IsBit (false = true) (.mk p40 e) :=
  ⟨fun _ x y s => by adv; exact fut_now rfl, fun h => by cases h⟩
theorem isBit_true (e) : IsBit (true = true) (.mk p10 e) :=
  ⟨fun h => absurd rfl h, fun _ x y s => by adv; exact fut_now rfl⟩

/-- Reading the program `l`. -/
theorem read_program {l c p s} (hp : BitStream (textStream l) p) : Fut (.mk cE envE, fixE :: c :: p :: s) fun B => ∃ X p',
    B = (c, X :: p' :: s) ∧ TmRep (read (rowNumber l)) X := by
  refine (reader (rowNumber l) l.length _ le_rfl c p s hp).andThen ?_
  rintro _ ⟨X, p', rfl, h, _⟩
  refine fut_now ⟨X, p', rfl, ?_⟩
  unfold read; rw [lg_rowNumber]; exact h

/-! ### All the programs of a given length -/
/-- `V p w` is the stream `w` plus the halting times of all the programs `c ++ l` with `|c| = N`,
where `p` is the text `l`. -/
def VRep (N : ℕ) (V : Cl) : Prop := ∀ l p γ w Z, BitStream (textStream l) p → BitStream γ w → (∀ s, Fut (Z, s) (· = (V, p :: w :: s))) →
  BitStream (fun k => γ k ∨ ∃ c : List Bool, c.length = N ∧ StopsAt (read (rowNumber (c ++ l)), []) k) Z
def GRep (N : ℕ) (g : Cl) : Prop := ∀ V M Z, VRep M V → (∀ s, Fut (Z, s) (· = (g, V :: s))) → VRep (M + N) Z

abbrev eC : Cl := .mk p68 envE
theorem nil_code (e) : Nil (.mk p0 e) := fun k s => by adv; exact fut_now ⟨_, rfl⟩

theorem vRep_zero (a0 a1 a2 a3 a4 a5 a6 a8 e) :
    VRep 0 (.mk p30 (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: eC :: a8 :: yC :: e)) := by
  intro l p γ w Z hp hw hZ
  have e1 : ∀ k, (∃ c : List Bool, c.length = 0 ∧ StopsAt (read (rowNumber (c ++ l)), []) k) ↔
      StopsAt (read (rowNumber l), []) k := fun k =>
    ⟨fun ⟨c, h, a⟩ => by rw [List.length_eq_zero_iff] at h; subst h; exact a, fun a => ⟨[], rfl, a⟩⟩
  simp only [e1]
  apply watcher
  intro s
  refine use_eq (hZ s) ?_
  adv until cE
  refine (read_program hp).andThen ?_
  rintro _ ⟨X, p', rfl, hX⟩
  adv until cM
  refine fut_now ⟨_, _, _, fun s => ?_, hw, rfl⟩
  adv; exact fut_now ⟨X, _, hX, nil_code _, rfl⟩

theorem genRep_gen (a0 a1 e) : GRep 1 (.mk cGEN (a0 :: a1 :: consC :: e)) := by
  intro V M Z hV hZ l p γ w Z' hp hw hZ'
  have h1 := hV (true :: l) (.mk p42 (w :: p :: V :: a0 :: a1 :: consC :: e)) γ w
    (.mk p43 (w :: p :: V :: a0 :: a1 :: consC :: e))
    (bitStream_cons (isBit_true _) hp fun k s => by adv; exact fut_now rfl) hw (fun s => by adv; exact fut_now rfl)
  have h2 := hV (false :: l) (.mk p41 (w :: p :: V :: a0 :: a1 :: consC :: e)) _ _ Z'
    (bitStream_cons (isBit_false _) hp fun k s => by adv; exact fut_now rfl) h1
    (fun s => use_eq (hZ' s) (use_eq (hZ _) (by adv; exact fut_now rfl)))
  refine (congrArg (fun β => BitStream β Z') ?_).mp h2
  funext k; apply propext
  constructor
  · rintro ((h | ⟨c, h, a⟩) | ⟨c, h, a⟩)
    · exact .inl h
    · exact .inr ⟨c ++ [true], by simp [h], by simpa using a⟩
    · exact .inr ⟨c ++ [false], by simp [h], by simpa using a⟩
  · rintro (h | ⟨c, h, a⟩)
    · exact .inl (.inl h)
    · rcases List.eq_nil_or_concat c with rfl | ⟨c, b, rfl⟩
      · simp at h
      · simp only [List.length_append, List.length_singleton, List.concat_eq_append, Nat.add_right_cancel_iff] at h
        cases b
        · exact .inr ⟨c, h, by simpa using a⟩
        · exact .inl (.inr ⟨c, h, by simpa using a⟩)

theorem genRep_dbl {N f} (hf : GRep N f) (a0 a1 a2 a3 a4 e) :
    GRep (N + N) (.mk cDBL (a0 :: a1 :: a2 :: a3 :: a4 :: f :: e)) := by
  intro V M Z hV hZ
  rw [← Nat.add_assoc]
  exact hf (.mk p33 (V :: a0 :: a1 :: a2 :: a3 :: a4 :: f :: e)) _ Z (hf V M _ hV fun s => by adv; exact fut_now rfl)
    fun s => use_eq (hZ s) (by adv; exact fut_now rfl)
end A3.Term
