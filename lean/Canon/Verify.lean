import Canon.Answer

namespace Canon

/-- A word and two independent permutations per signed generator. -/
structure Problem where
  n : Nat
  m : Nat
  input : Word
  generators : List Generator
  deriving Repr, DecidableEq

def Problem.root (p : Problem) : State := (p.input, false)
def Problem.steps (p : Problem) : List (State → State) := p.generators.map Generator.step

def Problem.Valid (p : Problem) : Prop :=
  ValidWord p.n p.m p.input ∧ ∀ g ∈ p.generators, g.Valid p.n p.m

structure Certificate where
  edges : List (Nat × Nat)
  claim : Claim
  deriving Repr, DecidableEq

/-- The gate for results produced by any engine. No claimed orbit size is read. -/
def verify (p : Problem) (c : Certificate) : Bool :=
  validInput p.n p.m p.input p.generators &&
    match checkOrbit p.steps p.root c.edges with
    | none => false
    | some xs => checkAnswer p.steps p.root xs c.claim

/-- A declarative contract with no reference to the verifier or search order. -/
structure Verified (p : Problem) (c : Certificate) : Prop where
  valid : p.Valid
  coverage : ∃ xs, OrbitTree p.steps p.root c.edges xs ∧
    ∀ t, t ∈ xs ↔ Reach p.steps p.root t
  paths : Witnesses p.steps p.root c.claim
  answer : Canonical p.steps p.root c.claim.image c.claim.sign

theorem verify_iff {p : Problem} {c : Certificate} :
    verify p c = true ↔ Verified p c := by
  rw [verify, Bool.and_eq_true, validInput_iff]
  constructor
  · rintro ⟨hp, h⟩
    cases he : checkOrbit p.steps p.root c.edges with
    | none => simp [he] at h
    | some xs =>
      rw [he] at h
      have ex := (checkOrbit_exact he).2
      have claim := (checkAnswer_iff ex).mp h
      exact ⟨hp, ⟨xs, (checkOrbit_iff.mp he).1, ex⟩, claim.1, claim.2⟩
  · intro h
    obtain ⟨xs, tree, ex⟩ := h.coverage
    have closed : OrbitClosed p.steps xs := by
      intro t ht g hg
      exact (ex _).mpr (.step ((ex _).mp ht) hg)
    rw [checkOrbit_complete tree closed]
    exact ⟨h.valid, (checkAnswer_iff ex).mpr ⟨h.paths, h.answer⟩⟩

/-- Two accepted proofs also certify the same *number* of distinct signed states. -/
theorem verify_agree {p : Problem} {a b : Certificate}
    (ha : verify p a = true) (hb : verify p b = true) :
    a.claim.image = b.claim.image ∧ a.claim.sign = b.claim.sign ∧
    a.edges.length = b.edges.length := by
  have va := verify_iff.mp ha
  have vb := verify_iff.mp hb
  obtain ⟨w, s⟩ := va.answer.unique vb.answer
  obtain ⟨xs, xt, hx⟩ := va.coverage
  obtain ⟨ys, yt, hy⟩ := vb.coverage
  have xy : xs ⊆ ys := fun {t} h => (hy t).mpr ((hx t).mp h)
  have yx : ys ⊆ xs := fun {t} h => (hx t).mpr ((hy t).mp h)
  have len := Nat.le_antisymm (xt.nodup.length_le_of_subset xy)
    (yt.nodup.length_le_of_subset yx)
  rw [xt.length, yt.length] at len
  exact ⟨w, s, Nat.succ.inj len⟩

end Canon
