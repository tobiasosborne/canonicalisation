import Canon.QEDBatch
import Canon.QEDGraphBridge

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

end Canon.QEDReplay
