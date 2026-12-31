import Canon.QEDBatch
import Canon.QEDGraphMark

/-!
# Replay against a specified process

The producer supplies full vertex tables and a claimed canonical answer.
The caller supplies the boundary, loop order, filters and target cardinality.
-/
namespace Canon.QEDReplay

open QEDGraph QEDBatch

inductive Rule | all | even | none | one (requireEven : Bool)

structure Request where
  pairs : Nat
  photons : Nat
  loops : Nat
  proper : Bool
  rule : Rule

def Rule.keep (rule : Rule) (lengths : List Nat) : Bool :=
  match rule with
  | .all => true
  | .even => lengths.all (fun k => k % 2 == 0)
  | .none => lengths.isEmpty
  | .one requireEven =>
    match lengths with
    | [k] => !requireEven || k % 2 == 0
    | _ => false

theorem Rule.one_iff {b : Bool} {ks : List Nat} :
    (Rule.one b).keep ks = true ↔ ∃ k, ks = [k] ∧ (b = true → k % 2 = 0) := by
  cases ks with
  | nil => simp [Rule.keep]
  | cons k ks => cases ks <;> cases b <;> simp [Rule.keep]

def details (c : QEDGraph.Canonical) (info : QEDGraph.Class) : List (List Nat) :=
  let g := c.graph
  [g.incoming, g.next, g.photon, c.image, c.orbit,
    [c.order, info.loops, info.negative.toNat, info.onePI.toNat],
    info.outgoing, info.paths, info.cycles]

/-- Every field is compared with the independently recomputed answer.
The cuts refer to the caller's request, including the loop order. -/
def test (p : Request) : Test := fun g c fields =>
  let info := classify g
  (g.incoming.length == p.pairs) && (g.externalPhotons.length == p.photons) &&
    (info.loops == p.loops) && (!p.proper || info.onePI) && p.rule.keep info.cycles &&
    decide (fields = details c info)

def Matches (p : Request) (g : Graph) : Prop :=
  g.incoming.length = p.pairs ∧ g.externalPhotons.length = p.photons ∧
  (classify g).loops = p.loops ∧ (p.proper = true → (classify g).onePI = true) ∧
  p.rule.keep (classify g).cycles = true

theorem test_iff {p : Request} {g : Graph} {c : QEDGraph.Canonical} {fields : List (List Nat)} :
    test p g c fields = true ↔ Matches p g ∧ fields = details c (classify g) := by
  simp only [test, Matches, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  cases p.proper <;> simp [and_assoc]

/-- The selected records contain pairwise inequivalent, well-formed graphs,
with a verified transporter and group order. -/
theorem accepted {p : Request} {t : Seen} {rs : List Row} (ok : run (test p) ∅ rs = some t) :
    (∀ r ∈ rs, ∃ c : QEDGraph.Canonical,
        Diagram r.input ∧ Matches p r.input ∧ r.fields = details c (classify r.input) ∧
        Iso c.image r.input c.graph ∧ (symmetries r.input).length = c.order) ∧
    rs.Pairwise (fun a b => ¬ Same a.input b.input) ∧ t.size = rs.length := by
  obtain ⟨all, rest⟩ := sound (test p) ok
  refine ⟨fun r hr => ?_, rest⟩
  obtain ⟨c, hc, h⟩ := all r hr
  obtain ⟨matchp, fields⟩ := test_iff.mp h
  exact ⟨c, (canonicalise_eq hc).1, matchp, fields, QEDGraph.transport hc, (QEDGraph.order_exact hc).2.1⟩

/-- This cut concerns the actual cycles of every decoded diagram, independently
of the submitted cycle field, the loop rank and the cardinality check. -/
theorem accepted_one {f p l : Nat} {proper b : Bool} {t : Seen} {rs : List Row}
    (ok : run (test ⟨f, p, l, proper, .one b⟩) ∅ rs = some t) :
    ∀ r ∈ rs, ∃ k, r.input.cycles = [k] ∧ (b = true → k % 2 = 0) := by
  intro r hr
  obtain ⟨_, _, ⟨_, _, _, _, keep⟩, _⟩ := (accepted ok).1 r hr
  obtain ⟨k, eq, parity⟩ := Rule.one_iff.mp keep
  change r.input.cycles.mergeSort = [k] at eq
  have perm : r.input.cycles.mergeSort.Perm r.input.cycles := List.mergeSort_perm ..
  rw [eq] at perm
  exact ⟨k, List.perm_singleton.mp perm.symm, parity⟩

/-! ## One marked claim against separate input tables and edges -/

def parseEdges : List Nat → Option (List Mark.Edge)
  | [] => some []
  | 0 :: a :: b :: rest => (parseEdges rest).map (.fermion a b :: ·)
  | 1 :: a :: b :: rest => (parseEdges rest).map (.photon a b :: ·)
  | _ => none

theorem parseEdges_code (m : List Mark.Edge) :
    parseEdges (m.flatMap Mark.Edge.code) = some m := by
  induction m with
  | nil => rfl
  | cons e m ih => cases e <;> simp [Mark.Edge.code, parseEdges, ih]

/-- The nine unmarked answer fields followed by the sorted representative
edges, marked witness, retained roots and [multiplicity, positive sign]. -/
def markDetails (c : QEDGraph.Canonical) (info : QEDGraph.Class) (m : List Mark.Edge) :=
  details c info ++ [(Mark.key c m).2.flatMap Mark.Edge.code,
    Mark.witness c m, Mark.retained c m, [Mark.multiplicity c m, 1]]

def checkMark (g : Graph) (m : List Mark.Edge) (fields : List (List Nat)) : Bool :=
  match canonicalise g with
  | none => false
  | some c => decide (Mark.Marking g m) && decide (fields = markDetails c (classify g) m)

theorem checkMark_iff {g : Graph} {m : List Mark.Edge} {fields : List (List Nat)} :
    checkMark g m fields = true ↔ ∃ c, canonicalise g = some c ∧
      Mark.Marking g m ∧ fields = markDetails c (classify g) m := by
  cases h : canonicalise g <;> simp [checkMark, h]

private def badEdge (g : Graph) : Mark.Edge → String
  | .fermion a b =>
    if a < g.size && g.succ a == b then "external fermion leg"
    else if a < g.size && b < g.size && g.succ b == a then "reversed fermion edge"
    else "absent fermion edge"
  | .photon a b =>
    if a < g.size && g.mate a == b then
      if b < g.size then "reversed photon endpoints" else "external photon leg"
    else "absent photon edge"

private def badClaim (fields expected : List (List Nat)) : String :=
  if fields.length != 13 || fields[12]?.map List.length != some 2 then "malformed marked claim"
  else if fields.take 9 != expected.take 9 then "incorrect graph claim"
  else if fields[9]? != expected[9]? then "incorrect least marked set"
  else if fields[10]? != expected[10]? then "incorrect first marked transport"
  else if fields[11]? != expected[11]? then "incorrect marked stabiliser roots"
  else if fields[12]?.bind List.head? != expected[12]?.bind List.head? then
    "incorrect placement multiplicity"
  else "incorrect marked coefficient"

/-- Diagnostic replay. The first bad field only selects an error message. -/
def markError (g : Graph) (m : List Mark.Edge) (fields : List (List Nat)) : Option String :=
  match canonicalise g with
  | none => some "invalid input graph"
  | some c =>
    if Mark.Marking g m then
      let expected := markDetails c (classify g) m
      if fields = expected then none else some (badClaim fields expected)
    else some (match m.find? (fun e => !decide (Mark.Internal g e)) with
      | some e => badEdge g e
      | none => "duplicate mark")

theorem markError_none_iff {g : Graph} {m : List Mark.Edge} {fields : List (List Nat)} :
    markError g m fields = none ↔ checkMark g m fields = true := by
  cases h : canonicalise g with
  | none => simp [markError, checkMark, h]
  | some c =>
    simp only [markError, checkMark, h, Bool.and_eq_true, decide_eq_true_eq]
    split <;> rename_i v
    · rw [and_iff_right v]
      split <;> simp_all
    · rw [iff_false_intro v]
      simp

/-- Every part of the accepted answer refers to these input tables and
this mark. The key comparison also applies to a second, separately solved input. -/
structure VerifiedMark (g : Graph) (m : List Mark.Edge) (fields : List (List Nat))
    (c : QEDGraph.Canonical) : Prop where
  solved : canonicalise g = some c
  diagram : Diagram g
  valid : Mark.Marking g m
  claim : fields = markDetails c (classify g) m
  reached : Mark.Carries (Mark.witness c m) g m (Mark.key c m).1 (Mark.key c m).2
  least : ∀ s, Iso s g c.graph → Mark.label m (Mark.witness c m) ≤ Mark.label m s
  complete : ∀ {h n q}, canonicalise h = some q → Mark.Marking h n →
    (Mark.key c m = Mark.key q n ↔ ∃ s, Mark.Carries s g m h n)
  distinct : (Mark.stabiliser c m).Nodup
  members : ∀ s, s ∈ Mark.stabiliser c m ↔ Mark.Carries s g m g m
  identity : List.range g.size ∈ Mark.stabiliser c m
  inverse : ∀ s ∈ Mark.stabiliser c m, QEDGraph.inverse s ∈ Mark.stabiliser c m
  product : ∀ s ∈ Mark.stabiliser c m, ∀ t ∈ Mark.stabiliser c m, compose s t ∈ Mark.stabiliser c m
  ordered : (Mark.retained c m).Pairwise (· < ·)
  roots : ∀ s, Iso s g g → (Mark.root c.image s ∈ Mark.retained c m ↔ Mark.Carries s g m g m)
  transports : ∀ s, Mark.Carries s g m (Mark.key c m).1 (Mark.key c m).2 ↔
    ∃ u ∈ Mark.stabiliser c m, compose u (Mark.witness c m) = s
  mass : Mark.multiplicity c m * (Mark.retained c m).length = c.order
  count : Mark.multiplicity c m = (Mark.placements c m).length
  even : ∀ {s h n}, Mark.Carries s g m h n → odd (Mark.fieldOrder s) = false
  class_eq : classify c.graph = classify g
  character : ∀ bit, (∃ s, Mark.Carries s g m c.graph (Mark.key c m).2 ∧
    ((classify g).negative ^^ (classify c.graph).negative) = bit) ↔ Sign.positive.allows bit = true

theorem accepted_mark {g : Graph} {m : List Mark.Edge} {fields : List (List Nat)}
    (ok : checkMark g m fields = true) : ∃ c, VerifiedMark g m fields c := by
  obtain ⟨c, solved, valid, claim⟩ := checkMark_iff.mp ok
  have d := (canonicalise_eq solved).1
  have reached := (Mark.key_valid solved valid).2
  obtain ⟨nd, mem⟩ := Mark.stabiliser_exact solved m
  obtain ⟨id, inv, prod⟩ := Mark.stabiliser_group solved valid
  obtain ⟨ordered, len, roots⟩ := Mark.retained_spec solved m
  obtain ⟨_, mass, count⟩ := Mark.multiplicity_exact solved valid
  refine ⟨c, solved, d, valid, claim, reached, (Mark.witness_spec solved m).2,
    fun other b => Mark.marked_complete solved other valid b, nd, mem, id, inv, prod,
    ordered, roots, Mark.transport_coset solved valid reached, ?_, count,
    fun f => f.even, classify_canonical solved, Mark.scalar_action d reached⟩
  rw [count, len, mass]

/-- Reusing the *same* claim on another caller input forces literal equality
of the vertex tables and equality of the original marks as sets. -/
theorem mark_bound {g h : Graph} {m n : List Mark.Edge} {fields : List (List Nat)}
    (a : checkMark g m fields = true) (b : checkMark h n fields = true) :
    g = h ∧ m.Perm n := by
  obtain ⟨c, x⟩ := accepted_mark a
  obtain ⟨q, y⟩ := accepted_mark b
  have eq := x.claim.symm.trans y.claim
  simp only [markDetails, details, List.cons_append, List.nil_append, List.cons.injEq] at eq
  obtain ⟨inc, next, photon, _, _, _, _, _, _, sets, maps, _⟩ := eq
  have graphs : c.graph = q.graph := by
    cases hc : c.graph
    cases hq : q.graph
    rw [hc, hq] at inc next photon
    exact Graph.mk.injEq .. ▸ ⟨inc, next, photon⟩
  have left := (Mark.witness_spec x.solved m).1
  have right := (Mark.witness_spec y.solved n).1
  rw [← graphs, ← maps] at right
  refine ⟨left.symm.unique (left.diagram x.diagram).lengths right.symm, ?_⟩
  have same := congrArg parseEdges sets
  rw [parseEdges_code, parseEdges_code] at same
  have e := x.reached.2.trans ((Option.some.inj same) ▸ y.reached.2.symm)
  rw [← maps] at e
  have back := e.map (Mark.push (inverse (Mark.witness c m)))
  exact (Mark.move_back left x.valid) ▸ (Mark.move_back right y.valid) ▸ back

namespace MarkExamples

private def crossed : Graph := ⟨[], [1,2,3,0], [2,3,0,1]⟩

private def claim (multiplicity : Nat) : List (List Nat) :=
  [[], [1,2,3,0], [2,3,0,1], [0,1,2,3], [0,1,2,3], [4,3,1,1], [], [], [4],
    [1,0,2], [1,2,3,0], [0,2], [multiplicity,1]]

example : markError crossed [.photon 1 3] (claim 2) = none := by decide +kernel
example : markError crossed [.fermion 1 0] (claim 2) = some "reversed fermion edge" := by
  decide +kernel
example : markError crossed [.photon 1 3, .photon 1 3] (claim 2) = some "duplicate mark" := by
  decide +kernel
example : markError crossed [.photon 0 1] (claim 2) = some "absent photon edge" := by
  decide +kernel
example : markError ⟨[], [0], [1]⟩ [.photon 0 1]
    [[], [0], [1], [0], [0], [1,1,1,1], [], [], [1], [], [0], [0], [1,1]] =
    some "external photon leg" := by decide +kernel
example : markError crossed [.photon 1 3] (claim 1) = some "incorrect placement multiplicity" := by
  decide +kernel

end MarkExamples
end Canon.QEDReplay
