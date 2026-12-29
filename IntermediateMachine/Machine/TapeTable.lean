import IntermediateMachine.Machine.RegisterMachine
/-! The Turing machine. A tape cell carries marks: the origin (`none`) and one mark per register
(`some i`). Register `i` has value `v` if the first mark `i` to the right of the origin is at distance `v`. -/
namespace Mach
open Function Relation
set_option linter.all false

variable {S : Type} {k : ℕ}
abbrev Sym (k : ℕ) := Option (Fin k) → Bool

inductive Q (S : Type) (k : ℕ) where
  | back (s : S) | bounce (s : S)
  | seekI (i : Fin k) (s : S) | putI (i : Fin k) (s : S)
  | seekD (i : Fin k) (s : S) | putD (i : Fin k) (s : S)

/-- what the machine does on the origin cell (true = move right) -/
def act (x : Sym k) : Instr (Fin k) S → Option (Sym k × Bool × Q S k)
  | .halt => none
  | .inc i s => if x (some i) then some (update x (some i) false, true, .putI i s) else some (x, true, .seekI i s)
  | .dec i a b => if x (some i) then some (x, true, .bounce b) else some (x, true, .seekD i a)

/-- the table -/
def table (δ : S → Instr (Fin k) S) : Q S k → Sym k → Option (Sym k × Bool × Q S k)
  | .back s, x => if x none then act x (δ s) else some (x, false, .back s)
  | .bounce s, x => some (update x none false, false, .back s)
  | .seekI i s, x => if x (some i) then some (update (update x none false) (some i) false, true, .putI i s)
      else some (update x none false, true, .seekI i s)
  | .putI i s, x => some (update (update x none false) (some i) true, false, .back s)
  | .seekD i s, x => if x (some i) then some (update (update x none false) (some i) false, false, .putD i s)
      else some (update x none false, true, .seekD i s)
  | .putD i s, x => if x none then some (update x (some i) true, true, .bounce s)
      else some (update x (some i) true, false, .back s)

/-- configuration: state, position of the head, tape -/
structure FC (Q' Γ : Type) where
  q : Q'
  p : ℤ
  T : ℤ → Γ

def mv (b : Bool) : ℤ := if b then 1 else -1
def fstep {Q' Γ : Type} (M : Q' → Γ → Option (Γ × Bool × Q')) (f : FC Q' Γ) : Option (FC Q' Γ) :=
  (M f.q (f.T f.p)).map fun y => ⟨y.2.2, f.p + mv y.2.1, update f.T f.p y.1⟩

variable (δ : S → Instr (Fin k) S)
abbrev R1 (f g : FC (Q S k) (Sym k)) : Prop := fstep (table δ) f = some g

/-- the machine looks for a mark that is absent: it will never halt -/
def Dead (f : FC (Q S k) (Sym k)) : Prop :=
  match f.q with
  | .back _ => ∀ x ≤ f.p, f.T x none = false
  | .seekI i _ => ∀ x ≥ f.p, f.T x (some i) = false
  | .seekD i _ => ∀ x ≥ f.p, f.T x (some i) = false
  | _ => False

theorem dead_step (f : FC (Q S k) (Sym k)) (h : Dead f) : ∃ g, R1 δ f g ∧ Dead g := by
  obtain ⟨q, p, T⟩ := f
  cases q with
  | back s =>
    have h : ∀ x ≤ p, T x none = false := h
    refine ⟨⟨.back s, p + mv false, update T p (T p)⟩, by simp [R1, fstep, table, h p le_rfl], ?_⟩
    intro x hx
    simp only [mv] at hx
    simp only [update_eq_self]
    exact h x (by simp at hx; omega)
  | seekI i s =>
    have h : ∀ x ≥ p, T x (some i) = false := h
    refine ⟨⟨.seekI i s, p + mv true, update T p (update (T p) none false)⟩, by simp [R1, fstep, table, h p le_rfl], ?_⟩
    intro x hx
    simp only [mv] at hx
    simp at hx
    show update T p _ x (some i) = false
    rw [update_of_ne (by omega)]; exact h x (by omega)
  | seekD i s =>
    have h : ∀ x ≥ p, T x (some i) = false := h
    refine ⟨⟨.seekD i s, p + mv true, update T p (update (T p) none false)⟩, by simp [R1, fstep, table, h p le_rfl], ?_⟩
    intro x hx
    simp only [mv] at hx
    simp at hx
    show update T p _ x (some i) = false
    rw [update_of_ne (by omega)]; exact h x (by omega)
  | bounce s => exact h.elim
  | putI i s => exact h.elim
  | putD i s => exact h.elim

/-- register `i` has value `v` -/
def Val (T : ℤ → Sym k) (p : ℤ) (i : Fin k) (v : ℕ) : Prop :=
  T (p + v) (some i) = true ∧ ∀ w : ℕ, w < v → T (p + w) (some i) = false

theorem Val.uniq {T : ℤ → Sym k} {p i v w} (h : Val T p i v) (h' : Val T p i w) : v = w := by
  rcases lt_trichotomy v w with l | l | l
  · have := h'.2 v l; rw [h.1] at this; cases this
  · exact l
  · have := h.2 w l; rw [h'.1] at this; cases this

/-- the machine is on the origin, about to execute instruction `s`, with registers `r` -/
structure F (c : RC (Fin k) S) (f : FC (Q S k) (Sym k)) : Prop where
  q : f.q = .back c.1
  o : f.T f.p none = true
  r : ∀ i v, c.2 i = some v ↔ Val f.T f.p i v

theorem F.none_iff {c : RC (Fin k) S} {f} (h : F c f) (i : Fin k) (hi : c.2 i = none) (v : ℕ) :
    f.T (f.p + v) (some i) = false := by
  classical
  by_contra hv
  have ex : ∃ v : ℕ, f.T (f.p + v) (some i) = true := ⟨v, by simpa using hv⟩
  have : Val f.T f.p i (Nat.find ex) := ⟨Nat.find_spec ex, fun w hw => by simpa using Nat.find_min ex hw⟩
  rw [← h.r, hi] at this; cases this

theorem F.of_origin (s : S) (p : ℤ) (T : ℤ → Sym k) (h : T p none = true) : ∃ r, F (s, r) ⟨.back s, p, T⟩ := by
  classical
  refine ⟨fun i => if ex : ∃ v : ℕ, T (p + v) (some i) = true then some (Nat.find ex) else none, rfl, h, fun i v => ?_⟩
  dsimp only
  by_cases ex : ∃ v : ℕ, T (p + v) (some i) = true
  · have hv : Val T p i (Nat.find ex) := ⟨Nat.find_spec ex, fun w hw => by simpa using Nat.find_min ex hw⟩
    rw [dite_eq_left ex]
    constructor
    · intro e; cases e; exact hv
    · intro e; rw [hv.uniq e]
  · rw [dite_eq_right ex]
    exact ⟨fun e => (by cases e), fun e => (ex ⟨v, e.1⟩).elim⟩

theorem F.next {s s' : S} {r : Fin k → Option ℕ} {p : ℤ} {T T' : ℤ → Sym k} (h : F (s, r) ⟨.back s, p, T⟩) (i : Fin k) (v : ℕ)
    (h1 : T' p none = true) (h2 : ∀ x j, j ≠ i → T' x (some j) = T x (some j)) (h3 : Val T' p i v) :
    F (s', update r i (some v)) ⟨.back s', p, T'⟩ := by
  refine ⟨rfl, h1, fun j w => ?_⟩
  by_cases e : j = i
  · subst e
    show update r j (some v) j = some w ↔ Val T' p j w
    rw [update_self]
    exact ⟨fun e => by cases e; exact h3, fun e => by rw [h3.uniq e]⟩
  · show update r i (some v) j = some w ↔ Val T' p j w
    rw [update_of_ne e, h.r j w]
    simp only [Val, h2 _ j e]

/-- erase the spurious origins between p and p+d -/
def wipe (T : ℤ → Sym k) (p : ℤ) (d : ℕ) : ℤ → Sym k :=
  fun x => if p ≤ x ∧ x < p + d then update (T x) none false else T x

theorem seek (sk : Q S k) (i : Fin k)
    (hs : ∀ x : Sym k, x (some i) = false → table δ sk x = some (update x none false, true, sk)) :
    ∀ (d : ℕ) (p : ℤ) (T : ℤ → Sym k), (∀ w : ℕ, w < d → T (p + w) (some i) = false) →
      ReflTransGen (R1 δ) ⟨sk, p, T⟩ ⟨sk, p + d, wipe T p d⟩ := by
  intro d
  induction d with
  | zero =>
    intro p T _
    have : wipe T p 0 = T := by funext x; simp only [wipe]; rw [ite_eq_right (by push_cast; omega)]
    rw [this]; simp; exact .refl
  | succ d ih =>
    intro p T h
    refine (ih p T fun w hw => h w (by omega)).tail ?_
    have e : wipe T p d (p + d) = T (p + d) := by simp only [wipe]; rw [ite_eq_right (by omega)]
    show fstep _ _ = _
    simp only [fstep, e, hs _ (h d (by omega)), Option.map_some, mv]
    congr 2
    · push_cast; omega
    · funext x
      by_cases hx : x = p + d
      · subst hx; rw [update_self]; simp only [wipe]; rw [ite_eq_left (by push_cast; omega)]
      · rw [update_of_ne hx]; simp only [wipe]
        by_cases c : p ≤ x ∧ x < p + d
        · rw [ite_eq_left c, ite_eq_left (by push_cast; omega)]
        · rw [ite_eq_right c, ite_eq_right (by push_cast; omega)]

theorem goback (s : S) (T : ℤ → Sym k) (p : ℤ) :
    ∀ d : ℕ, (∀ w : ℕ, 0 < w → w ≤ d → T (p + w) none = false) →
      ReflTransGen (R1 δ) ⟨.back s, p + d, T⟩ ⟨.back s, p, T⟩ := by
  intro d
  induction d with
  | zero => intro _; simp; exact .refl
  | succ d ih =>
    intro h
    refine .head ?_ (ih fun w h1 h2 => h w h1 (by omega))
    show fstep _ _ = _
    have := h (d + 1) (by omega) le_rfl
    simp only [fstep, table, this, update_eq_self, mv]
    simp; omega

theorem r1 {q q' : Q S k} {p p' : ℤ} {T T' : ℤ → Sym k} (y : Sym k × Bool × Q S k) (h : table δ q (T p) = some y)
    (h1 : y.2.2 = q') (h2 : p + mv y.2.1 = p') (h3 : update T p y.1 = T') : R1 δ ⟨q, p, T⟩ ⟨q', p', T'⟩ := by
  simp only [R1, fstep, h, Option.map_some]; subst h1 h2 h3; rfl

theorem sim_inc {s s' : S} {r : Fin k → Option ℕ} {i v} (hi : δ s = .inc i s') (hr : r i = some v) {f} (h : F (s, r) f) :
    ∃ g, TransGen (R1 δ) f g ∧ F (s', update r i (some (v + 1))) g := by
  obtain ⟨q, p, T⟩ := f
  obtain rfl : q = .back s := h.q
  have ho : T p none = true := h.o
  have hv : Val T p i v := (h.r i v).1 hr
  cases v with
  | zero =>
    have h0 : T p (some i) = true := by simpa using hv.1
    let T1 := update T p (update (T p) (some i) false)
    let T2 := update T1 (p + 1) (update (update (T1 (p + 1)) none false) (some i) true)
    have a : R1 δ ⟨.back s, p, T⟩ ⟨.putI i s', p + 1, T1⟩ :=
      r1 δ (update (T p) (some i) false, true, .putI i s') (by simp [table, ho, act, hi, h0]) rfl rfl rfl
    have b : R1 δ ⟨.putI i s', p + 1, T1⟩ ⟨.back s', p, T2⟩ :=
      r1 δ _ rfl rfl (by simp [mv]) rfl
    refine ⟨_, .head a (.single b), h.next i 1 ?_ ?_ ⟨?_, ?_⟩⟩
    · simp [T2, T1, update_apply, ho]
    · intro x j hj
      simp only [T2, T1, update_apply]
      split_ifs <;> simp_all
    · simp [T2]
    · intro w hw
      obtain rfl : w = 0 := by omega
      simp [T2, T1, update_apply]
  | succ v =>
    have h0 : T p (some i) = false := by simpa using hv.2 0 (by omega)
    have a : R1 δ ⟨.back s, p, T⟩ ⟨.seekI i s', p + 1, T⟩ :=
      r1 δ (T p, true, .seekI i s') (by simp [table, ho, act, hi, h0]) rfl rfl (update_eq_self ..)
    have b := seek δ (.seekI i s') i (fun x hx => by simp [table, hx]) v (p + 1) T
      (fun w hw => by have := hv.2 (w + 1) (by omega); push_cast at this; rwa [add_assoc, add_comm (1 : ℤ)])
    let T1 := wipe T (p + 1) v
    have e : T1 (p + 1 + v) (some i) = true := by
      simp only [T1, wipe]; rw [ite_eq_right (by omega)]
      have := hv.1; push_cast at this; rwa [add_assoc, add_comm (1 : ℤ)]
    let T2 := update T1 (p + 1 + v) (update (update (T1 (p + 1 + v)) none false) (some i) false)
    let T3 := update T2 (p + 1 + v + 1) (update (update (T2 (p + 1 + v + 1)) none false) (some i) true)
    have c : R1 δ ⟨.seekI i s', p + 1 + v, T1⟩ ⟨.putI i s', p + 1 + v + 1, T2⟩ :=
      r1 δ _ (by simp only [table]; rw [ite_eq_left e]) rfl rfl rfl
    have d : R1 δ ⟨.putI i s', p + 1 + v + 1, T2⟩ ⟨.back s', p + (v + 1 : ℕ), T3⟩ :=
      r1 δ _ rfl rfl (by simp [mv]; omega) rfl
    have g := goback δ s' T3 p (v + 1) (fun w h1 h2 => by
      simp only [T3, T2, T1, wipe, update_apply]
      split_ifs <;> first | rfl | (exfalso; omega) | simp_all)
    refine ⟨_, .head' a ((b.tail c).tail d |>.trans g), h.next i (v + 1 + 1) ?_ ?_ ⟨?_, ?_⟩⟩
    · simp only [T3, T2, T1, wipe, update_apply]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact ho
    · intro x j hj
      simp only [T3, T2, T1, wipe, update_apply]
      split_ifs <;> simp_all
    · simp only [T3]
      rw [show p + ((v + 1 + 1 : ℕ) : ℤ) = p + 1 + v + 1 by push_cast; omega, update_self, update_self]
    · intro w hw
      simp only [T3]
      rw [update_of_ne (by omega)]
      by_cases hw' : w = v + 1
      · subst hw'
        simp only [T2]
        rw [show p + ((v + 1 : ℕ) : ℤ) = p + 1 + v by push_cast; omega, update_self, update_self]
      · simp only [T2]
        rw [update_of_ne (by omega)]
        have := hv.2 w (by omega)
        simp only [T1, wipe]
        split_ifs
        · rw [update_of_ne (by simp)]; exact this
        · exact this

theorem sim_decZ {s a b : S} {r : Fin k → Option ℕ} {i} (hi : δ s = .dec i a b) (hr : r i = some 0) {f} (h : F (s, r) f) :
    ∃ g, TransGen (R1 δ) f g ∧ F (b, r) g := by
  obtain ⟨q, p, T⟩ := f
  obtain rfl : q = .back s := h.q
  have ho : T p none = true := h.o
  have hv : Val T p i 0 := (h.r i 0).1 hr
  have h0 : T p (some i) = true := by simpa using hv.1
  let T1 := update T (p + 1) (update (T (p + 1)) none false)
  have a' : R1 δ ⟨.back s, p, T⟩ ⟨.bounce b, p + 1, T⟩ :=
    r1 δ (T p, true, .bounce b) (by simp [table, ho, act, hi, h0]) rfl rfl (update_eq_self ..)
  have b' : R1 δ ⟨.bounce b, p + 1, T⟩ ⟨.back b, p, T1⟩ := r1 δ _ rfl rfl (by simp [mv]) rfl
  have e : update r i (some 0) = r := by rw [← hr, update_eq_self]
  refine ⟨_, .head a' (.single b'), e ▸ h.next i 0 ?_ ?_ ⟨?_, fun w hw => absurd hw (by omega)⟩⟩
  · simp [T1, update_apply, ho]
  · intro x j hj
    simp only [T1, update_apply]
    split_ifs <;> simp_all
  · simp [T1, update_apply, h0]

theorem sim_decS {s a b : S} {r : Fin k → Option ℕ} {i v} (hi : δ s = .dec i a b) (hr : r i = some (v + 1)) {f}
    (h : F (s, r) f) : ∃ g, TransGen (R1 δ) f g ∧ F (a, update r i (some v)) g := by
  obtain ⟨q, p, T⟩ := f
  obtain rfl : q = .back s := h.q
  have ho : T p none = true := h.o
  have hv : Val T p i (v + 1) := (h.r i _).1 hr
  have h0 : T p (some i) = false := by simpa using hv.2 0 (by omega)
  have a' : R1 δ ⟨.back s, p, T⟩ ⟨.seekD i a, p + 1, T⟩ :=
    r1 δ (T p, true, .seekD i a) (by simp [table, ho, act, hi, h0]) rfl rfl (update_eq_self ..)
  have b' := seek δ (.seekD i a) i (fun x hx => by simp [table, hx]) v (p + 1) T
    (fun w hw => by have := hv.2 (w + 1) (by omega); push_cast at this; rwa [add_assoc, add_comm (1 : ℤ)])
  let T1 := wipe T (p + 1) v
  have e : T1 (p + 1 + v) (some i) = true := by
    simp only [T1, wipe]; rw [ite_eq_right (by omega)]
    have := hv.1; push_cast at this; rwa [add_assoc, add_comm (1 : ℤ)]
  let T2 := update T1 (p + 1 + v) (update (update (T1 (p + 1 + v)) none false) (some i) false)
  let T3 := update T2 (p + v) (update (T2 (p + v)) (some i) true)
  have c : R1 δ ⟨.seekD i a, p + 1 + v, T1⟩ ⟨.putD i a, p + v, T2⟩ :=
    r1 δ _ (by simp only [table]; rw [ite_eq_left e]) rfl (by simp [mv]; omega) rfl
  have t1 : T3 p none = true := by
    have e2 : T2 p = T p := by
      simp only [T2, T1]; rw [update_of_ne (by omega)]; simp only [wipe]; rw [ite_eq_right (by omega)]
    simp only [T3]
    by_cases hh : p = p + v
    · rw [← hh, update_self, update_of_ne (by simp), e2]; exact ho
    · rw [update_of_ne hh, e2]; exact ho
  have t2 : ∀ x j, j ≠ i → T3 x (some j) = T x (some j) := by
    intro x j hj
    simp only [T3, T2, T1, wipe, update_apply]
    split_ifs <;> simp_all
  have t3 : Val T3 p i v := by
    refine ⟨by simp [T3], fun w hw => ?_⟩
    have := hv.2 w (by omega)
    simp only [T3, T2, T1]
    rw [update_of_ne (by omega), update_of_ne (by omega)]
    simp only [wipe]
    split_ifs
    · rw [update_of_ne (by simp)]; exact this
    · exact this
  cases v with
  | zero =>
    have o2 : T2 (p + (0 : ℕ)) none = true := by
      simp only [T2, T1, wipe, update_apply]
      split_ifs <;> first | (exfalso; omega) | simp_all
    let T4 := update T3 (p + 1) (update (T3 (p + 1)) none false)
    have d : R1 δ ⟨.putD i a, p + (0 : ℕ), T2⟩ ⟨.bounce a, p + 1, T3⟩ :=
      r1 δ _ (by simp only [table]; rw [ite_eq_left o2]) rfl (by simp [mv]) rfl
    have g : R1 δ ⟨.bounce a, p + 1, T3⟩ ⟨.back a, p, T4⟩ := r1 δ _ rfl rfl (by simp [mv]) rfl
    refine ⟨_, .head' a' (((b'.tail c).tail d).tail g), h.next i 0 ?_ ?_ ⟨?_, fun w hw => absurd hw (by omega)⟩⟩
    · simp only [T4]; rw [update_of_ne (by omega)]; exact t1
    · intro x j hj
      rw [← t2 x j hj]
      simp only [T4, update_apply]
      split_ifs <;> simp_all
    · simp only [T4]; rw [update_of_ne (by push_cast; omega)]; exact t3.1
  | succ v =>
    have o2 : T2 (p + (v + 1 : ℕ)) none = false := by
      simp only [T2, T1, wipe, update_apply]
      split_ifs <;> first | (exfalso; push_cast at *; omega) | simp_all
    have d : R1 δ ⟨.putD i a, p + (v + 1 : ℕ), T2⟩ ⟨.back a, p + v, T3⟩ :=
      r1 δ _ (by simp only [table]; rw [ite_eq_right (by rw [o2]; simp)]) rfl (by simp [mv]; omega) rfl
    have g := goback δ a T3 p v (fun w h1 h2 => by
      simp only [T3, T2, T1, wipe, update_apply]
      split_ifs <;> first | rfl | (exfalso; push_cast at *; omega) | simp_all)
    exact ⟨_, .head' a' (((b'.tail c).tail d).trans g), h.next i (v + 1) t1 t2 t3⟩

theorem sim {c c' : RC (Fin k) S} (hc : RS δ c c') {f} (h : F c f) : ∃ g, TransGen (R1 δ) f g ∧ F c' g := by
  cases hc with
  | inc hi hr => exact sim_inc δ hi hr h
  | decS hi hr => exact sim_decS δ hi hr h
  | decZ hi hr => exact sim_decZ δ hi hr h

theorem sims {c c' : RC (Fin k) S} (hc : ReflTransGen (RS δ) c c') {f} (h : F c f) :
    ∃ g, ReflTransGen (R1 δ) f g ∧ F c' g := by
  induction hc with
  | refl => exact ⟨f, .refl, h⟩
  | tail _ hs ih =>
    obtain ⟨g, h1, h2⟩ := ih
    obtain ⟨g', h3, h4⟩ := sim δ hs h2
    exact ⟨g', h1.trans h3.to_reflTransGen, h4⟩

theorem simt {c c' : RC (Fin k) S} (hc : TransGen (RS δ) c c') {f} (h : F c f) :
    ∃ g, TransGen (R1 δ) f g ∧ F c' g := by
  induction hc with
  | single hs => exact sim δ hs h
  | tail _ hs ih =>
    obtain ⟨g, h1, h2⟩ := ih
    obtain ⟨g', h3, h4⟩ := sim δ hs h2
    exact ⟨g', h1.trans h3, h4⟩

theorem stuck_dead {c : RC (Fin k) S} (hc : Stuck δ c) {f} (h : F c f) : ∃ g, R1 δ f g ∧ Dead g := by
  obtain ⟨i, hi, hs⟩ := hc
  obtain ⟨s, r⟩ := c
  have hn := h.none_iff i hi
  obtain ⟨q, p, T⟩ := f
  obtain rfl : q = .back s := h.q
  have ho : T p none = true := h.o
  have hn : ∀ v : ℕ, T (p + v) (some i) = false := hn
  have h0 : T p (some i) = false := by simpa using hn 0
  have dd : ∀ x ≥ p + 1, T x (some i) = false := by
    intro x hx
    have := hn (x - p).toNat
    rwa [show p + ((x - p).toNat : ℤ) = x by omega] at this
  rcases hs with ⟨s', hs⟩ | ⟨a, b, hs⟩
  · exact ⟨⟨.seekI i s', p + 1, T⟩,
      r1 δ (T p, true, .seekI i s') (by have : δ s = _ := hs; simp [table, ho, act, this, h0]) rfl rfl (update_eq_self ..), dd⟩
  · exact ⟨⟨.seekD i a, p + 1, T⟩,
      r1 δ (T p, true, .seekD i a) (by have : δ s = _ := hs; simp [table, ho, act, this, h0]) rfl rfl (update_eq_self ..), dd⟩

/-- From ANY configuration: the machine searches in vain, or arrives on an origin, ready to execute an instruction. -/
theorem clean (f : FC (Q S k) (Sym k)) : ∃ g, ReflTransGen (R1 δ) f g ∧ (Dead g ∨ ∃ c, F c g) := by
  classical
  have hb : ∀ s p T, ∃ g, ReflTransGen (R1 δ) ⟨.back s, p, T⟩ g ∧ (Dead g ∨ ∃ c, F c g) := by
    intro s p T
    by_cases ex : ∃ d : ℕ, T (p - d) none = true
    · have g := goback δ s T (p - Nat.find ex) (Nat.find ex) (fun w h1 h2 => by
        have := Nat.find_min ex (m := Nat.find ex - w) (by omega)
        rw [show p - ((Nat.find ex - w : ℕ) : ℤ) = p - Nat.find ex + w by omega] at this
        simpa using this)
      rw [sub_add_cancel] at g
      obtain ⟨r, hr⟩ := F.of_origin s (p - Nat.find ex) T (Nat.find_spec ex)
      exact ⟨_, g, .inr ⟨_, hr⟩⟩
    · refine ⟨_, .refl, .inl fun x hx => ?_⟩
      by_contra hc
      exact ex ⟨(p - x).toNat, by
        have hx : x ≤ p := hx
        rw [show p - ((p - x).toNat : ℤ) = x by omega]; simpa using hc⟩
  have h1 : ∀ s p T, ∃ g, ReflTransGen (R1 δ) ⟨.bounce s, p, T⟩ g ∧ (Dead g ∨ ∃ c, F c g) := by
    intro s p T
    obtain ⟨g, a, b⟩ := hb s (p + mv false) (update T p (update (T p) none false))
    exact ⟨g, .head (r1 δ _ rfl rfl rfl rfl) a, b⟩
  have h2 : ∀ i s p T, ∃ g, ReflTransGen (R1 δ) ⟨.putI i s, p, T⟩ g ∧ (Dead g ∨ ∃ c, F c g) := by
    intro i s p T
    obtain ⟨g, a, b⟩ := hb s (p + mv false) (update T p (update (update (T p) none false) (some i) true))
    exact ⟨g, .head (r1 δ _ rfl rfl rfl rfl) a, b⟩
  have h3 : ∀ i s p T, ∃ g, ReflTransGen (R1 δ) ⟨.putD i s, p, T⟩ g ∧ (Dead g ∨ ∃ c, F c g) := by
    intro i s p T
    by_cases ho : T p none = true
    · obtain ⟨g, a, b⟩ := h1 s (p + mv true) (update T p (update (T p) (some i) true))
      exact ⟨g, .head (r1 δ _ (by simp only [table]; rw [ite_eq_left ho]) rfl rfl rfl) a, b⟩
    · obtain ⟨g, a, b⟩ := hb s (p + mv false) (update T p (update (T p) (some i) true))
      exact ⟨g, .head (r1 δ _ (by simp only [table]; rw [ite_eq_right ho]) rfl rfl rfl) a, b⟩
  obtain ⟨q, p, T⟩ := f
  cases q with
  | back s => exact hb s p T
  | bounce s => exact h1 s p T
  | putI i s => exact h2 i s p T
  | putD i s => exact h3 i s p T
  | seekI i s =>
    by_cases ex : ∃ d : ℕ, T (p + d) (some i) = true
    · have g := seek δ (.seekI i s) i (fun x hx => by simp [table, hx]) (Nat.find ex) p T
        (fun w hw => by simpa using Nat.find_min ex hw)
      have e : wipe T p (Nat.find ex) (p + Nat.find ex) (some i) = true := by
        simp only [wipe]; rw [ite_eq_right (by omega)]; exact Nat.find_spec ex
      obtain ⟨g', a, b⟩ := h2 i s _ _
      exact ⟨g', (g.tail (r1 δ _ (by simp only [table]; rw [ite_eq_left e]) rfl rfl rfl)).trans a, b⟩
    · refine ⟨_, .refl, .inl fun x hx => ?_⟩
      by_contra hc
      exact ex ⟨(x - p).toNat, by
        have hx : x ≥ p := hx
        rw [show p + ((x - p).toNat : ℤ) = x by omega]; simpa using hc⟩
  | seekD i s =>
    by_cases ex : ∃ d : ℕ, T (p + d) (some i) = true
    · have g := seek δ (.seekD i s) i (fun x hx => by simp [table, hx]) (Nat.find ex) p T
        (fun w hw => by simpa using Nat.find_min ex hw)
      have e : wipe T p (Nat.find ex) (p + Nat.find ex) (some i) = true := by
        simp only [wipe]; rw [ite_eq_right (by omega)]; exact Nat.find_spec ex
      obtain ⟨g', a, b⟩ := h3 i s _ _
      exact ⟨g', (g.tail (r1 δ _ (by simp only [table]; rw [ite_eq_left e]) rfl rfl rfl)).trans a, b⟩
    · refine ⟨_, .refl, .inl fun x hx => ?_⟩
      by_contra hc
      exact ex ⟨(x - p).toNat, by
        have hx : x ≥ p := hx
        rw [show p + ((x - p).toNat : ℤ) = x by omega]; simpa using hc⟩
end Mach
