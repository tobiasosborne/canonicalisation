import Canon.AnswerSupport
import Canon.CosetProtocol
import Canon.Protocol

/-!
# Replay compact signed word proposals against a separate action

Input validation and both stabiliser chains are part of the executable
check. An order belongs to the submitted subgroup until the minimum and
the index have also been checked.
-/

namespace Canon.Answer

open Chain Embedding
open CosetBound (Words)

abbrev WordProposal (n m : Nat) := Proposal (SignedPerm n m) (Words n m)

variable {n m budget : Nat} {p : Problem} {q : WordProposal p.n p.m}

def asClaim (a : WordProposal n m) : CosetCheck.Claim n m :=
  ⟨a.image, a.sign, a.transporter, a.fixers⟩

def ofClaim (c : CosetCheck.Claim n m) (order : Nat) : WordProposal n m :=
  ⟨c.image, c.sign, c.transporter, c.fixers, order⟩

def check (p : Problem) (q : WordProposal p.n p.m) (r : Request) : Verdict :=
  if h : validInput p.n p.m p.input p.generators then
    let hp : p.Valid := validInput_iff.mp h
    let S := encodeAll hp.2
    match Support.chains S q.fixers with
    | some (ls, fs) =>
      replay (pointAction p.n p.m) (validWordAction p.n p.m) SignedPerm.negative
        (CosetCheck.input hp) S q ls fs r
    | none => .rejected
  else .rejected

theorem invalid (bad : ¬ p.Valid) (q : WordProposal p.n p.m) (r : Request) :
    check p q r = .rejected := by
  simp only [check, dite_eq_right (mt validInput_iff.mp bad)]

private theorem ready (hp : p.Valid) (q : WordProposal p.n p.m) :
    ∃ ls fs, Valid (pointAction p.n p.m) (CosetCheck.allowed hp) ls ∧
      Valid (pointAction p.n p.m) (Schreier.Generated (group p.n p.m) q.fixers) fs ∧
      ∀ r, check p q r = replay (pointAction p.n p.m) (validWordAction p.n p.m)
        SignedPerm.negative (CosetCheck.input hp) (encodeAll hp.2) q ls fs r := by
  obtain ⟨ls, fs, chains, valid, fix⟩ := Support.chains_valid (encodeAll hp.2) q.fixers
  refine ⟨ls, fs, valid, fix, fun r => ?_⟩
  simp only [check, dite_eq_left (validInput_iff.mpr hp), chains]

theorem check_witnesses_iff :
    check p q .witnesses = .accepted ↔
      ∃ hp : p.Valid, Witnessed (validWordAction p.n p.m) SignedPerm.negative
        (CosetCheck.input hp) (encodeAll hp.2) q := by
  by_cases hp : p.Valid
  · obtain ⟨ls, fs, valid, fix, run⟩ := ready hp q
    rw [run, replay_witnesses_iff valid fix]
    exact ⟨fun h => ⟨hp, h⟩, fun ⟨_, h⟩ => h⟩
  · simp [invalid hp, hp]

theorem check_complete_iff :
    check p q (.complete budget) = .accepted ↔
      ∃ hp : p.Valid, Complete (validWordAction p.n p.m) SignedPerm.negative
        (CosetCheck.input hp) (encodeAll hp.2) q ∧
        Fits (validWordAction p.n p.m) (CosetCheck.input hp) (encodeAll hp.2) budget := by
  by_cases hp : p.Valid
  · obtain ⟨ls, fs, valid, fix, run⟩ := ready hp q
    rw [run, replay_complete_iff valid fix]
    exact ⟨fun h => ⟨hp, h⟩, fun ⟨_, h⟩ => h⟩
  · simp [invalid hp, hp]

theorem check_inconclusive_iff :
    check p q (.complete budget) = .inconclusive ↔
      ∃ hp : p.Valid, Witnessed (validWordAction p.n p.m) SignedPerm.negative
        (CosetCheck.input hp) (encodeAll hp.2) q ∧
        ¬ Fits (validWordAction p.n p.m) (CosetCheck.input hp) (encodeAll hp.2) budget := by
  by_cases hp : p.Valid
  · obtain ⟨ls, fs, valid, fix, run⟩ := ready hp q
    rw [run, replay_inconclusive_iff valid fix]
    exact ⟨fun h => ⟨hp, h⟩, fun ⟨_, h⟩ => h⟩
  · simp [invalid hp, hp]

/-- Only a missing witness or a refuted claim leads to rejection. -/
theorem check_rejected_iff :
    check p q (.complete budget) = .rejected ↔ ¬ ∃ hp : p.Valid,
      Witnessed (validWordAction p.n p.m) SignedPerm.negative
        (CosetCheck.input hp) (encodeAll hp.2) q ∧
      (Fits (validWordAction p.n p.m) (CosetCheck.input hp) (encodeAll hp.2) budget →
        Complete (validWordAction p.n p.m) SignedPerm.negative
          (CosetCheck.input hp) (encodeAll hp.2) q) := by
  have yes := check_complete_iff (p := p) (q := q) (budget := budget)
  have short := check_inconclusive_iff (p := p) (q := q) (budget := budget)
  constructor
  · rintro no ⟨hp, w, all⟩
    by_cases fit : Fits (validWordAction p.n p.m) (CosetCheck.input hp) (encodeAll hp.2) budget
    · exact Verdict.noConfusion (no.symm.trans (yes.mpr ⟨hp, all fit, fit⟩))
    · exact Verdict.noConfusion (no.symm.trans (short.mpr ⟨hp, w, fit⟩))
  · intro no
    cases run : check p q (.complete budget) with
    | rejected => rfl
    | accepted =>
      obtain ⟨hp, c, _⟩ := yes.mp run
      exact False.elim (no ⟨hp, c.toWitnessed, fun _ => c⟩)
    | inconclusive =>
      obtain ⟨hp, w, over⟩ := short.mp run
      exact False.elim (no ⟨hp, w, fun fit => False.elim (over fit)⟩)

/-- A larger budget never revises a settled verdict. It need not settle an
inconclusive one. -/
theorem check_monotone {limit : Nat} (le : budget ≤ limit)
    (settled : check p q (.complete budget) ≠ .inconclusive) :
    check p q (.complete limit) = check p q (.complete budget) := by
  have wider {hp : p.Valid}
      (fit : Fits (validWordAction p.n p.m) (CosetCheck.input hp) (encodeAll hp.2) budget) :
      Fits (validWordAction p.n p.m) (CosetCheck.input hp) (encodeAll hp.2) limit := by
    obtain ⟨n, size, small⟩ := fit
    exact ⟨n, size, Nat.le_trans small le⟩
  cases run : check p q (.complete budget) with
  | inconclusive => exact absurd run settled
  | accepted =>
    obtain ⟨hp, c, fit⟩ := check_complete_iff.mp run
    exact check_complete_iff.mpr ⟨hp, c, wider fit⟩
  | rejected =>
    refine check_rejected_iff.mpr fun ⟨hp, w, all⟩ => ?_
    exact check_rejected_iff.mp run ⟨hp, w, fun fit => all (wider fit)⟩

/-- Acceptance at the stronger scope, or exhaustion there, includes the
weaker scope. The converse can fail. With enough budget the stronger scope
rejects a witnessed proper subgroup. -/
theorem check_weaken (run : check p q (.complete budget) ≠ .rejected) :
    check p q .witnesses = .accepted := by
  cases h : check p q (.complete budget) with
  | rejected => exact absurd h run
  | accepted =>
    obtain ⟨hp, c, _⟩ := check_complete_iff.mp h
    exact check_witnesses_iff.mpr ⟨hp, c.toWitnessed⟩
  | inconclusive =>
    obtain ⟨hp, w, _⟩ := check_inconclusive_iff.mp h
    exact check_witnesses_iff.mpr ⟨hp, w⟩

/-- Replay binds the word itself, including when lengths, labels and orbits
agree. The allowed group can still change, so callers must supply it again. -/
theorem check_binds_input {y : Word} (ok : check p q .witnesses = .accepted)
    (other : check { p with input := y } q .witnesses = .accepted) : p.input = y := by
  obtain ⟨_, w⟩ := check_witnesses_iff.mp ok
  obtain ⟨_, v⟩ := check_witnesses_iff.mp other
  exact congrArg Subtype.val (w.input_unique v)

/-- At the weaker scope this is a statement about the submitted word, even
if it is not the least image. -/
theorem witness_zero (ok : check p q .witnesses = .accepted) (hz : q.sign = .zero) (b : Bool) :
    Reach p.steps p.root (q.image.val, b) := by
  obtain ⟨hp, w⟩ := check_witnesses_iff.mp ok
  obtain ⟨g, allowed, reached, bit⟩ := w.zero negative_mul hz b
  apply (signed_orbit_iff hp _).mpr
  refine ⟨g, allowed, Prod.ext ?_ ((Bool.false_xor g.negative).trans bit)⟩
  exact (congrArg Prod.fst (decode_step g (s := p.root) hp.1)).trans
    (congrArg Subtype.val reached)

theorem complete_verified {hp : p.Valid}
    (c : Complete (validWordAction p.n p.m) SignedPerm.negative
      (CosetCheck.input hp) (encodeAll hp.2) q) :
    ∃ total, CosetCheck.Verified p (asClaim q) ⟨total, q.order⟩ := by
  obtain ⟨ls, _, valid, _, _⟩ := ready hp q
  have total := valid.order_exact (Coset.generated_subgroup _ _)
  have size := c.size
  rw [c.exact.stabiliser] at size
  refine ⟨order ls, hp, CosetCheck.canonical hp c.exact c.sign, c.exact,
    ?_, total, size, CosetCheck.orbit_order total size⟩
  change q.sign = .zero ↔ _
  rw [c.sign]
  exact c.exact.zero_iff negative_mul

/-- The complete replay establishes the same public mathematics as the
existing coset certificate checker, including the original signed orbit
semantics, stabiliser order and exact transporter coset. -/
theorem check_verified (ok : check p q (.complete budget) = .accepted) :
    ∃ total, CosetCheck.Verified p (asClaim q) ⟨total, q.order⟩ := by
  obtain ⟨_, c, _⟩ := check_complete_iff.mp ok
  exact complete_verified c

variable {c : CosetCheck.Claim p.n p.m} {a : CosetCheck.Counts}

/-- An independently verified claim needs no special choice of transporter
or choice of strong generators to be accepted here. -/
theorem from_verified (v : CosetCheck.Verified p c a) :
    Complete (validWordAction p.n p.m) SignedPerm.negative (CosetCheck.input v.valid)
      (encodeAll v.valid.2) (ofClaim c a.stabiliserOrder) := by
  let bit := Coset.resultSign SignedPerm.negative c.transporter c.fixers
  have sign := CosetCheck.canonical (c := {c with sign := bit}) v.valid v.exact rfl
  have size := v.stabiliserOrder
  rw [← v.exact.stabiliser] at size
  exact ⟨⟨v.exact.minimum.permitted, v.exact.minimum.reaches,
    fun _ h => v.exact.stabiliser ▸ h, size, (v.answer.unique sign).2⟩, v.exact⟩

theorem verified_replay (v : CosetCheck.Verified p c a) (budget : Nat) :
    check p (ofClaim c a.stabiliserOrder) (.complete budget) =
      if a.orbit ≤ budget then .accepted else .inconclusive := by
  split
  · rename_i enough
    exact check_complete_iff.mpr ⟨v.valid, from_verified v, a.orbit, v.orbit, enough⟩
  · rename_i short
    refine check_inconclusive_iff.mpr ⟨v.valid, (from_verified v).toWitnessed, ?_⟩
    rintro ⟨n, size, le⟩
    exact short (v.orbit.unique size ▸ le)

/-- Cross-check a previously accepted compact coset trace by an algorithm
that ignores its chain presentations, branch order and pruning decisions. -/
theorem compact_replay {proof : CompactCoset.Proof p.n p.m} (ok : CompactCoset.check p proof = some a)
    (budget : Nat) :
    check p (ofClaim proof.claim a.stabiliserOrder) (.complete budget) =
      if a.orbit ≤ budget then .accepted else .inconclusive :=
  verified_replay (CompactCoset.check_verified ok) budget

/-- All valid actions admit a replayable answer with a sufficient budget. -/
theorem check_exists (hp : p.Valid) :
    ∃ q budget, check p q (.complete budget) = .accepted := by
  obtain ⟨proof, a, _, accepted⟩ := CosetCheck.solve_complete hp
  exact ⟨_, a.orbit, (verified_replay (CosetCheck.explicit_verified accepted) a.orbit).trans
    (ite_eq_left (Nat.le_refl _))⟩

/-! ## The token boundary

The action determines both dimensions. Neither the scope nor the budget
is supplied by the proposal. The mathematical results above concern typed
inputs, independently of parsing and I/O. -/

open Tokens

def parse (n m : Nat) (text : String) : Except String (WordProposal n m) :=
  parseAll (do
    expect "answer-v1"
    expect "result"
    let sign ← resultSign
    let image ← readMany (natural "image label") n
    if h : validInput n m image [] then
      expect "transporter"
      let t ← cosetElement n m
      expect "fixers"
      let fixers ← readMany (cosetElement n m) (← natural "fixer count")
      expect "order"
      return ⟨⟨image, (validInput_iff.mp h).1⟩, sign, t, fixers, ← natural "subgroup order"⟩
    else throw "invalid result word") text

end Canon.Answer
