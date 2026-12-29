import IntermediateMachine.A3.Term.Definitions
/-! An environment machine (Krivine), and its equivalence with weak head reduction. -/
namespace A3.Term
/-- A closure: a term and its environment. -/
inductive Cl
  | mk (t : Lam) (e : List Cl)

def envGet : List Cl → ℕ → Cl
  | [], _ => .mk (.lam (.var 0)) []
  | c :: _, 0 => c
  | _ :: e, i + 1 => envGet e i
def arg : Lam → List Cl → Cl
  | .var i, e => envGet e i
  | .lam b, e => .mk (.lam b) e
  | .app f a, e => .mk (.app f a) e
abbrev St := Cl × List Cl
def step : St → St
  | (.mk (.app f a) e, s) => (.mk f e, arg a e :: s)
  | (.mk (.var i) e, s) => (envGet e i, s)
  | (.mk (.lam b) e, c :: s) => (.mk b (c :: e), s)
  | (.mk (.lam b) e, []) => (.mk (.lam b) e, [])
def run : ℕ → St → St
  | 0, A => A
  | n + 1, A => run n (step A)
def Final (A : St) : Prop := ∃ b e, A = (.mk (.lam b) e, [])
def Halts (A : St) : Prop := ∃ n, Final (run n A)

theorem run_add (m n A) : run (m + n) A = run n (run m A) := by
  induction m generalizing A with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add]; exact ih _
theorem run_final {A} (h : Final A) (n) : run n A = A := by
  obtain ⟨b, e, rfl⟩ := h
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-! ### Closed terms -/

theorem FreeBelow.lift {t : Lam} : ∀ {k j}, FreeBelow k t → k ≤ j → t.lift j = t := by
  induction t with
  | var i => intro k j h hj; simp only [FreeBelow] at h; simp [Lam.lift, show i < j by omega]
  | lam b ih => intro k j h hj; simp only [Lam.lift]; rw [ih h (by omega)]
  | app f a hf ha => intro k j h hj; simp only [Lam.lift]; rw [hf h.1 hj, ha h.2 hj]

def closedGet : List Lam → ℕ → Lam
  | [], _ => .lam (.var 0)
  | c :: _, 0 => c
  | _ :: e, i + 1 => closedGet e i
/-- Simultaneous substitution of closed terms. -/
def inst (σ : List Lam) : ℕ → Lam → Lam
  | k, .var i => if i < k then .var i else closedGet σ (i - k)
  | k, .lam b => .lam (inst σ (k + 1) b)
  | k, .app f a => .app (inst σ k f) (inst σ k a)

theorem closedGet_closed {σ : List Lam} (h : ∀ c ∈ σ, FreeBelow 0 c) : ∀ i, FreeBelow 0 (closedGet σ i) := by
  induction σ with
  | nil => intro i; simp [closedGet, FreeBelow]
  | cons c σ ih =>
    intro i; cases i with
    | zero => exact h c (by simp)
    | succ i => exact ih (fun c hc => h c (by simp [hc])) i

theorem FreeBelow.mono {t : Lam} : ∀ {k j}, FreeBelow k t → k ≤ j → FreeBelow j t := by
  induction t with
  | var i => intro k j h hj; simp only [FreeBelow] at *; omega
  | lam b ih => intro k j h hj; exact ih (k := k + 1) h (by omega)
  | app f a hf ha => intro k j h hj; exact ⟨hf h.1 hj, ha h.2 hj⟩

theorem subst_closed {t a : Lam} : ∀ {k j}, FreeBelow k t → k ≤ j → t.subst j a = t := by
  induction t generalizing a with
  | var i => intro k j h hj; simp only [FreeBelow] at h; simp [Lam.subst, show i < j by omega]
  | lam b ih => intro k j h hj; simp only [Lam.subst]; rw [ih h (by omega)]
  | app f c hf hc => intro k j h hj; simp only [Lam.subst]; rw [hf h.1 hj, hc h.2 hj]

theorem subst_inst {σ : List Lam} (h : ∀ c ∈ σ, FreeBelow 0 c) {a : Lam} (ha : FreeBelow 0 a) (t : Lam) :
    ∀ k, (inst σ (k + 1) t).subst k a = inst (a :: σ) k t := by
  induction t with
  | var i =>
    intro k
    simp only [inst]
    split
    · rename_i h1
      by_cases h2 : i < k
      · simp [Lam.subst, h2]
      · obtain rfl : i = k := by omega
        simp [Lam.subst, closedGet]
    · rename_i h1
      rw [subst_closed (closedGet_closed h _) (Nat.zero_le _), ite_eq_right (by omega), show i - k = (i - (k + 1)) + 1 by omega]
      rfl
  | lam b ih => intro k; simp only [inst, Lam.subst]; rw [ha.lift le_rfl, ih]
  | app f c hf hc => intro k; simp only [inst, Lam.subst]; rw [hf, hc]

theorem inst_fv {σ : List Lam} (h : ∀ c ∈ σ, FreeBelow 0 c) (t : Lam) : ∀ k, FreeBelow k (inst σ k t) := by
  induction t with
  | var i =>
    intro k; simp only [inst]; split
    · assumption
    · exact (closedGet_closed h _).mono (Nat.zero_le _)
  | lam b ih => intro k; exact ih (k + 1)
  | app f a hf ha => intro k; exact ⟨hf k, ha k⟩

theorem inst_closed {σ : List Lam} {t : Lam} : ∀ {k}, FreeBelow k t → inst σ k t = t := by
  induction t with
  | var i => intro k h; simp only [FreeBelow] at h; simp [inst, h]
  | lam b ih => intro k h; simp only [inst]; rw [ih h]
  | app f a hf ha => intro k h; simp only [inst]; rw [hf h.1, ha h.2]

/-! ### Reading a state back as a term -/
mutual
def readBack : Cl → Lam
  | .mk t e => inst (readBackEnv e) 0 t
def readBackEnv : List Cl → List Lam
  | [] => []
  | c :: e => readBack c :: readBackEnv e
end
def applyStack (t : Lam) : List Cl → Lam
  | [] => t
  | c :: s => applyStack (.app t (readBack c)) s
def readState (A : St) : Lam := applyStack (readBack A.1) A.2

mutual
theorem readBack_closed : ∀ c : Cl, FreeBelow 0 (readBack c)
  | .mk t e => by rw [readBack]; exact inst_fv (readBackEnv_closed e) t 0
theorem readBackEnv_closed : ∀ e : List Cl, ∀ c ∈ readBackEnv e, FreeBelow 0 c
  | [] => by simp [readBackEnv]
  | c :: e => by
    intro d hd; rw [readBackEnv, List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact readBack_closed c
    · exact readBackEnv_closed e d hd
end
theorem readBack_envGet : ∀ (e : List Cl) (i : ℕ), readBack (envGet e i) = closedGet (readBackEnv e) i
  | [], i => by simp [envGet, readBackEnv, closedGet, readBack, inst]
  | c :: e, 0 => by simp [envGet, readBackEnv, closedGet]
  | c :: e, i + 1 => by simp only [envGet, readBackEnv, closedGet]; exact readBack_envGet e i
theorem readBack_arg (a : Lam) (e : List Cl) : readBack (arg a e) = inst (readBackEnv e) 0 a := by
  cases a with
  | var i => simp [arg, readBack_envGet, inst]
  | lam b => simp [arg, readBack]
  | app f a => simp [arg, readBack]

theorem applyStack_step {t t'} (h : HeadStep t t') (s : List Cl) : HeadStep (applyStack t s) (applyStack t' s) := by
  induction s generalizing t t' with
  | nil => exact h
  | cons c s ih => exact ih (.app _ h)

/-- One machine step: the same term, or one reduction step (when an abstraction has an argument). -/
theorem step_readState (A : St) : readState (step A) = readState A ∨ HeadStep (readState A) (readState (step A)) := by
  obtain ⟨⟨t, e⟩, s⟩ := A
  cases t with
  | var i => left; simp [step, readState, readBack_envGet, readBack, inst]
  | app f a => left; simp [step, readState, applyStack, readBack_arg, readBack, inst]
  | lam b =>
    cases s with
    | nil => left; rfl
    | cons c s =>
      right
      simp only [step, readState, applyStack, readBack, inst]
      apply applyStack_step
      rw [show inst (readBackEnv (c :: e)) 0 b = _ from by rw [readBackEnv, ← subst_inst (readBackEnv_closed e) (readBack_closed c)]]
      exact .beta _ _

theorem HeadStep.det {a b c} (h : HeadStep a b) (k : HeadStep a c) : b = c := by
  induction h generalizing c with
  | beta b a => cases k with
    | beta => rfl
    | app _ h => cases h
  | app a h ih => cases k with
    | beta => cases h
    | app _ h' => rw [ih h']

theorem readState_run (A : St) (n : ℕ) : Relation.ReflTransGen HeadStep (readState A) (readState (run n A)) := by
  induction n generalizing A with
  | zero => exact .refl
  | succ n ih =>
    rcases step_readState A with h | h
    · have := ih (step A); rw [h] at this; exact this
    · exact .head h (ih _)

def sizeTerm : Lam → ℕ
  | .var _ => 1
  | .lam _ => 0
  | .app f a => sizeTerm f + sizeTerm a + 1
mutual
def sizeClosure : Cl → ℕ
  | .mk t e => sizeTerm t + sizeEnv e
def sizeEnv : List Cl → ℕ
  | [] => 0
  | c :: e => sizeClosure c + sizeEnv e
end
theorem size_envGet : ∀ (e : List Cl) (i : ℕ), sizeClosure (envGet e i) ≤ sizeEnv e
  | [], i => by simp [envGet, sizeClosure, sizeEnv, sizeTerm]
  | c :: e, 0 => by simp only [envGet, sizeEnv]; omega
  | c :: e, i + 1 => by have := size_envGet e i; simp only [envGet, sizeEnv]; omega

theorem applyStack_lam {t s b} (h : applyStack t s = .lam b) : s = [] := by
  induction s generalizing t with
  | nil => rfl
  | cons c s ih =>
    exfalso
    have : s = [] := ih h
    subst this; simp [applyStack] at h

/-- An abstraction is reached in at most `n` steps. -/
def ReachesIn : ℕ → Lam → Prop
  | 0, t => ∃ b, t = .lam b
  | n + 1, t => (∃ b, t = .lam b) ∨ ∃ t', HeadStep t t' ∧ ReachesIn n t'
theorem reachesIn_of {t : Lam} (h : HasWHNF t) : ∃ n, ReachesIn n t := by
  obtain ⟨b, h⟩ := h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, b, rfl⟩
  | head h _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .inr ⟨_, h, hn⟩⟩

theorem Halts.of_step {A} (h : Halts (step A)) : Halts A := by obtain ⟨n, h⟩ := h; exact ⟨n + 1, h⟩

theorem halts_of_reachesIn : ∀ n A, ReachesIn n (readState A) → Halts A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
    intro A
    induction hm : sizeClosure A.1 using Nat.strong_induction_on generalizing A with
    | _ m ihm =>
      intro h
      obtain ⟨⟨t, e⟩, s⟩ := A
      cases t with
      | var i =>
        refine .of_step (ihm _ ?_ _ rfl ?_)
        · have := size_envGet e i
          subst hm; simp only [step, sizeClosure, sizeTerm]; omega
        · have : readState (step (Cl.mk (.var i) e, s)) = readState (Cl.mk (.var i) e, s) := by
            simp [step, readState, readBack_envGet, readBack, inst]
          rwa [this]
      | app f a =>
        refine .of_step (ihm _ ?_ _ rfl ?_)
        · subst hm; simp only [step, sizeClosure, sizeTerm]; omega
        · have : readState (step (Cl.mk (.app f a) e, s)) = readState (Cl.mk (.app f a) e, s) := by
            simp [step, readState, applyStack, readBack_arg, readBack, inst]
          rwa [this]
      | lam b =>
        cases s with
        | nil => exact ⟨0, b, e, rfl⟩
        | cons c s =>
          have key : HeadStep (readState (Cl.mk (.lam b) e, c :: s)) (readState (step (Cl.mk (.lam b) e, c :: s))) := by
            simp only [step, readState, applyStack, readBack, inst]
            apply applyStack_step
            rw [show inst (readBackEnv (c :: e)) 0 b = _ from by rw [readBackEnv, ← subst_inst (readBackEnv_closed e) (readBack_closed c)]]
            exact .beta _ _
          have nl : ¬ ∃ b', readState (Cl.mk (.lam b) e, c :: s) = .lam b' := by
            rintro ⟨b', h'⟩; have := applyStack_lam h'; cases this
          cases n with
          | zero => exact absurd h nl
          | succ n =>
            rcases h with h | ⟨t', h1, h2⟩
            · exact absurd h nl
            · rw [h1.det key] at h2
              exact .of_step (ihn n (by omega) _ h2)

/-- The machine halts iff the term has a weak head normal form. -/
theorem halts_iff (A : St) : HasWHNF (readState A) ↔ Halts A := by
  constructor
  · intro h; obtain ⟨n, h⟩ := reachesIn_of h; exact halts_of_reachesIn n A h
  · rintro ⟨n, b, e, h⟩
    have := readState_run A n
    rw [h] at this
    exact ⟨_, by simpa only [readState, applyStack, readBack, inst] using this⟩

/-- The case of a closed term applied to a closed term. -/
theorem halts_app {t a : Lam} (ht : FreeBelow 0 t) (ha : FreeBelow 0 a) : HasWHNF (.app t a) ↔ Halts (.mk t [], [.mk a []]) := by
  rw [← halts_iff]; simp only [readState, applyStack, readBack, readBackEnv]; rw [inst_closed ht, inst_closed ha]
end A3.Term

