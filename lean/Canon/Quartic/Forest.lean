import Canon.Quartic.Fourier

/-!
A certificate for monomial coinvariants. A generator sends the basis
symbol x to phase · y. A functional on the quotient assigns values f
with f(x) = phase · f(y). Tree edges pin each value to a root value.
Non-tree edges determine exactly which root values are independent.
-/
namespace Canon.Quartic

abbrev Move := Nat → Nat × Phase

structure Node where
  root : Nat
  weight : Phase
  parent : Nat
  height : Nat
  deriving Inhabited, Repr, DecidableEq

abbrev Table := Nat → Node

def Matches (t : Table) (x : Nat) (g : Move) : Prop :=
  (t x).weight = compose (g x).2 (t (g x).1).weight

def Parent (gs : List Move) (n : Nat) (t : Table) (x : Nat) : Prop :=
  let p := (t x).parent
  p < n ∧ (t p).height < (t x).height ∧
  ∃ g ∈ gs, (g p).1 = x ∧ Matches t p g

def Valid (gs : List Move) (n : Nat) (t : Table) : Prop :=
  ∀ x < n,
    (∀ g ∈ gs, (g x).1 < n ∧ (t (g x).1).root = (t x).root) ∧
    ((t x).root = x ∧ (t x).weight = (false, 0) ∨ Parent gs n t x)

/-- Complete closure, including dead classes. Every non-root has an earlier
parent with the claimed label. No trust in the traversal order is needed. -/
def check (gs : List Move) (n : Nat) (t : Table) : Bool :=
  (List.range n).all fun x =>
    (gs.all fun g => decide ((g x).1 < n ∧ (t (g x).1).root = (t x).root)) &&
    (decide ((t x).root = x ∧ (t x).weight = (false, 0)) ||
    (let p := (t x).parent
     decide (p < n ∧ (t p).height < (t x).height) &&
       gs.any fun g => decide ((g p).1 = x ∧ (t p).weight = compose (g p).2 (t (g p).1).weight)))

theorem check_iff {gs : List Move} {n : Nat} {t : Table} :
    check gs n t ↔ Valid gs n t := by
  simp [check, Valid, Parent, List.all_eq_true, List.any_eq_true, Matches, and_assoc]

def Free (gs : List Move) (n : Nat) (t : Table) (r : Nat) : Prop :=
  ∀ x < n, (t x).root = r → ∀ g ∈ gs, Matches t x g

def live (gs : List Move) (n : Nat) (t : Table) (r : Nat) : Bool :=
  (List.range n).all fun x =>
    (t x).root != r || gs.all fun g => (t x).weight == compose (g x).2 (t (g x).1).weight

def Respects (gs : List Move) (n : Nat) (f : Nat → K) : Prop :=
  ∀ x < n, ∀ g ∈ gs, f x = unit (g x).2 * f (g x).1

def extend (t : Table) (a : Nat → K) (x : Nat) : K :=
  unit (t x).weight * a (t x).root

variable {gs : List Move} {n x r : Nat} {t : Table} {f a : Nat → K}

theorem live_iff : live gs n t r ↔ Free gs n t r := by
  simp only [live, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne,
    beq_iff_eq, Free, Matches]
  grind

/-- Descending parent height gives the root and determines every value. -/
theorem follow (h : Valid gs n t) (hf : Respects gs n f) (hx : x < n) :
    (t x).root < n ∧ (t (t x).root).root = (t x).root ∧
    (t (t x).root).weight = (false, 0) ∧ f x = extend t f x := by
  generalize he : (t x).height = k
  induction k using Nat.strongRecOn generalizing x with
  | ind k ih =>
    rcases (h x hx).2 with ⟨hr, hw⟩ | ⟨hp, hl, g, hg, hy, hw⟩
    · simp [extend, hr, hw, one_unit, hx]
    · let p := (t x).parent
      have root := ((h p hp).1 g hg).2
      unfold Matches at hw
      rw [hy] at root hw
      obtain ⟨a, b, c, d⟩ := ih _ (he ▸ hl) hp rfl
      refine ⟨root.symm ▸ a, ?_, ?_, ?_⟩
      · rw [root]; exact b
      · rw [root]; exact c
      apply unit_cancel (g p).2
      have e := hf p hp g hg
      rw [hy] at e
      rw [← e, d]
      unfold extend
      rw [hw, unit_compose, K.mul_assoc, root]

/-- A conflicting edge is a certificate that the entire block vanishes. -/
theorem killed (h : Valid gs n t) (hf : Respects gs n f) (hd : ¬Free gs n t r) :
    f r = 0 := by
  unfold Free at hd
  simp only [Classical.not_forall] at hd
  obtain ⟨x, hx, hr, g, hg, bad⟩ := hd
  have e := hf x hx g hg
  have edge := (h x hx).1 g hg
  rw [(follow h hf hx).2.2.2, (follow h hf edge.1).2.2.2] at e
  unfold extend at e
  rw [edge.2, hr, K.mul_assoc, ← unit_compose] at e
  exact collision bad e

/-- Every assignment to the free roots extends to an invariant functional. -/
theorem freely (h : Valid gs n t) (ha : ∀ r, ¬Free gs n t r → a r = 0) :
    Respects gs n (extend t a) := by
  intro x hx g hg
  unfold extend
  rw [((h x hx).1 g hg).2, K.mul_assoc, ← unit_compose]
  by_cases ok : Free gs n t (t x).root
  · rw [show (t x).weight = _ from ok x hx rfl g hg]
  · simp [ha _ ok]

/-- The extension is unique on the frequency domain. Together with
`freely` and `root_value`, this is the dual basis theorem for any table. -/
theorem normal_form (h : check gs n t) :
    Respects gs n f ↔
      (∀ r, ¬Free gs n t r → f r = 0) ∧ ∀ x < n, f x = extend t f x := by
  have v := check_iff.mp h
  constructor
  · exact fun hf => ⟨fun _ => killed v hf, fun _ hx => (follow v hf hx).2.2.2⟩
  · rintro ⟨dead, values⟩ x hx g hg
    rw [values x hx, values _ ((v x hx).1 g hg).1]
    exact freely v dead x hx g hg

theorem root_value (h : Valid gs n t) (hx : x < n) (hr : (t x).root = x) :
    extend t a x = a x := by
  have zero : Respects gs n (fun _ => 0) := by simp [Respects]
  have hw := (follow h zero hx).2.2.1
  rw [hr] at hw
  simp [extend, hr, hw, one_unit]

/-- The binary frequency complement is conjugation. A self-conjugate
orbit obeys exactly one rational parameter equation. -/
theorem real_root (h : check gs n t) (hf : Respects gs n f)
    (hx : x < n) (hr : (t x).root = r) (hc : f x = (f r).bar) :
    let eta := (t x).weight
    (f r).bar = K.scale (coordinate eta (f r).bar) (multiplier eta) := by
  have eq := (normal_form h).mp hf |>.2 x hx
  unfold extend at eq
  rw [hr, hc] at eq
  exact (descent _ _).1.mp (by rw [K.bar_bar]; exact eq)

end Canon.Quartic
