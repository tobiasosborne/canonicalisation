import Canon.QEDGraphCanonical

/-!
# Replay of a family of graph certificates

A caller specifies a per-record test and the total expected number of
classes. Store the complete canonical graphs, not their hash values.
`sound` and `covers` separate duplicate rejection and local correctness
from the independent hypothesis on the number of admissible classes.
-/
namespace Canon.QEDBatch
open QEDGraph

deriving instance Hashable for Graph

structure Row where
  input : Graph
  fields : List (List Nat)

abbrev Test := Graph → Canonical → List (List Nat) → Bool
abbrev Seen := Std.HashSet Graph

variable (test : Test)

/-- The concrete reader uses this transition once per parsed record. -/
def step (s : Seen) (r : Row) : Option Seen := do
  let c ← canonicalise r.input
  if s.contains c.graph || !test r.input c r.fields then none
  else some (s.insert c.graph)

def run : Seen → List Row → Option Seen
  | s, [] => some s
  | s, r :: rs => (step test s r).bind fun t => run t rs

def key (r : Row) := least r.input
def Good (r : Row) : Prop :=
  ∃ c, canonicalise r.input = some c ∧ test r.input c r.fields = true

private theorem step_spec {s t : Seen} {r : Row} (ok : step test s r = some t) :
    Good test r ∧ key r ∉ s ∧ t = s.insert (key r) := by
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp ok
  change (if s.contains c.graph || !test r.input c r.fields then none
          else some (s.insert c.graph)) = some t at h
  split at h
  · contradiction
  · rename_i passed
    simp only [Bool.or_eq_true, Bool.not_eq_true', Std.HashSet.contains_iff_mem,
      not_or, Bool.not_eq_false] at passed
    obtain ⟨_, rfl⟩ := canonicalise_eq hc
    exact ⟨⟨_, hc, passed.2⟩, passed.1, (Option.some.inj h).symm⟩

private theorem run_spec {s t : Seen} {rs : List Row} (ok : run test s rs = some t) :
    (∀ r ∈ rs, Good test r ∧ key r ∉ s) ∧ (rs.map key).Nodup ∧ t.size = s.size + rs.length := by
  induction rs generalizing s with
  | nil =>
    simp [run] at ok
    simp [ok]
  | cons r rs ih =>
    rw [run] at ok
    obtain ⟨u, base, tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨good, fresh, rfl⟩ := step_spec test base
    obtain ⟨all, distinct, size⟩ := ih tail
    have later (x : Row) (hx : x ∈ rs) : key r ≠ key x ∧ key x ∉ s := by
      simpa only [Std.HashSet.mem_insert, beq_iff_eq, not_or] using (all x hx).2
    constructor
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨good, fresh⟩
      · exact ⟨(all _ ha).1, (later _ ha).2⟩
    constructor
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun h => ?_, distinct⟩
      obtain ⟨x, hx, e⟩ := List.mem_map.mp h
      exact (later x hx).1 e.symm
    · rw [size, Std.HashSet.size_insert, ite_eq_right fresh, List.length_cons]
      omega

/-- All records pass on their own diagram. No two inputs represent the
same class. The cardinality is the number of accepted inputs. -/
theorem sound {t : Seen} {rs : List Row} (ok : run test ∅ rs = some t) :
    (∀ r ∈ rs, Good test r) ∧ rs.Pairwise (fun a b => ¬ Same a.input b.input) ∧
    t.size = rs.length := by
  obtain ⟨all, distinct, size⟩ := run_spec test ok
  refine ⟨fun r hr => (all r hr).1, ?_, by simpa using size⟩
  rw [List.Nodup, List.pairwise_map] at distinct
  apply distinct.imp_of_mem
  intro a b ha hb ne same
  obtain ⟨ca, ea, _⟩ := (all a ha).1
  obtain ⟨cb, eb, _⟩ := (all b hb).1
  exact ne ((least_eq_iff (canonicalise_eq ea).1 (canonicalise_eq eb).1).mpr same)

/-- An independent upper bound, given here by any covering list, upgrades
a family of the specified size to a complete list of canonical graphs. -/
theorem covers {t : Seen} {rs : List Row} (ok : run test ∅ rs = some t)
    (atlas : List Graph) (upper : ∀ r, Good test r → key r ∈ atlas)
    (count : t.size = atlas.length) : atlas ⊆ rs.map key := by
  obtain ⟨all, distinct, size⟩ := run_spec test ok
  intro x hx
  apply Classical.byContradiction
  intro absent
  have longer := List.nodup_cons.mpr (And.intro absent distinct)
  have incl : x :: rs.map key ⊆ atlas := by
    refine List.cons_subset.mpr ⟨hx, ?_⟩
    intro g hg
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
    exact upper r (all r hr).1
  have h := longer.length_le_of_subset incl
  simp only [List.length_cons, List.length_map, Std.HashSet.size_empty] at h size
  omega

/-- Conversely no correct record can be rejected, provided its orbit
is new and the remaining inputs are also pairwise inequivalent. -/
theorem accepts {s : Seen} {rs : List Row}
    (good : ∀ r ∈ rs, Good test r) (fresh : ∀ r ∈ rs, key r ∉ s)
    (distinct : rs.Pairwise (fun a b => ¬ Same a.input b.input)) :
    ∃ t, run test s rs = some t := by
  induction rs generalizing s with
  | nil => exact ⟨s, rfl⟩
  | cons r rs ih =>
    obtain ⟨c, hc, pass⟩ := good r List.mem_cons_self
    have d := (canonicalise_eq hc).1
    have eq : c.graph = key r := by rw [← (canonicalise_eq hc).2]; rfl
    have unseen : c.graph ∉ s := by
      rw [eq]; exact fresh r List.mem_cons_self
    have first : step test s r = some (s.insert c.graph) := by
      simp [step, hc, unseen, pass]
    rw [run, first, Option.bind_some]
    obtain ⟨diff, rest⟩ := List.pairwise_cons.mp distinct
    refine ih (fun a ha => good _ (List.mem_cons_of_mem _ ha)) (fun a ha => ?_) rest
    intro mem
    rcases Std.HashSet.mem_insert.mp mem with collision | earlier
    · obtain ⟨b, hb, _⟩ := good a (List.mem_cons_of_mem _ ha)
      exact diff a ha ((least_eq_iff d (canonicalise_eq hb).1).mp
        (eq.symm.trans (beq_iff_eq.mp collision)))
    · exact fresh a (List.mem_cons_of_mem _ ha) earlier

end Canon.QEDBatch
