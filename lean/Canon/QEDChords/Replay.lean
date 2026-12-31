import Canon.QEDChords.Split
import Canon.QEDBatch

/-!
# Replay of a complete family of rooted tables

Reuse the graph batch checker's set of full keys. Here the exact target
size follows from the caller's dimensions and the attached matching count.
-/

namespace Canon.QEDChords.Replay
open QEDGraph QEDBatch

/-- A fourth field, empty outside the two-chord case. -/
def tag : Option Skeleton → List Nat
  | none => []
  | some .adjacent => [0]
  | some .alternating => [1]

def test (n p : Nat) : Test := fun g _ fields =>
  checkRooted n p g && decide (fields = [tag (readRooted n p g)])

variable {n p : Nat} {r : Row} {rs : List Row} {t : Seen}

theorem good_iff : Good (test n p) r ↔
    Rooted r.input n p ∧ r.fields = [tag (graphSplit r.input)] := by
  have eq (a : Rooted r.input n p) : graphSplit r.input = readRooted n p r.input := by
    simp only [graphSplit, (diagram_iff _).mpr a.single.diagram, ite_true, a.least_eq, a.size,
      a.labels_count, Nat.add_sub_cancel]
  simp only [Good, test, Bool.and_eq_true, checkRooted_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨_, _, a, fields⟩
    exact ⟨a, by rwa [eq a]⟩
  · rintro ⟨a, fields⟩
    refine ⟨result r.input, ?_, a, by rwa [← eq a]⟩
    rw [canonicalise, (diagram_iff _).mpr a.single.diagram]; rfl

/-- The order of rows is immaterial, but all rooted tables and their correct
skeleton bits are required, exactly once. -/
def Complete (n p : Nat) (rs : List Row) : Prop :=
  (rs.map Row.input).Perm (tables n p) ∧ ∀ r ∈ rs, r.fields = [tag (graphSplit r.input)]

theorem accepted (ok : run (test n p) ∅ rs = some t)
    (count : t.size = (QEDCounts.photons n p).toNat) : Complete n p rs := by
  obtain ⟨good, distinct, _⟩ := sound _ ok
  have rows := fun r hr => good_iff.mp (good r hr)
  have bound (r : Row) (h : Good (test n p) r) : key r ∈ tables n p := by
    have a := (good_iff.mp h).1
    rw [key, a.least_eq, mem_tables]
    exact a
  have all := covers _ ok (tables n p) bound (count.trans (tables_length n p).symm)
  have eq : rs.map key = rs.map Row.input :=
    List.map_congr_left fun r hr => (rows r hr).1.least_eq
  rw [eq] at all
  have nd : (rs.map Row.input).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine distinct.imp fun {x y} ne (e : x.input = y.input) => ne ?_
    rw [e]; exact Same.refl _
  refine ⟨(List.perm_ext_iff_of_nodup nd (tables_nodup ..)).mpr fun g =>
    ⟨?_, fun h => all h⟩, fun r hr => (rows r hr).2⟩
  intro mem
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
  exact mem_tables.mpr (rows r hr).1

theorem accepts (h : Complete n p rs) :
    ∃ t, run (test n p) ∅ rs = some t ∧ t.size = (QEDCounts.photons n p).toNat := by
  have a (r : Row) (hr : r ∈ rs) : Rooted r.input n p :=
    mem_tables.mp (h.1.mem_iff.mp (List.mem_map_of_mem hr))
  have nd := h.1.nodup_iff.mpr (tables_nodup ..)
  rw [List.Nodup, List.pairwise_map] at nd
  have distinct : rs.Pairwise (fun x y => ¬ Same x.input y.input) := by
    refine nd.imp_of_mem fun {x y} hx hy ne same => ne ?_
    have b := a x hx
    have c := a y hy
    exact b.toCircle.unique b.toValid c.toValid c.toCircle b.root c.root same
  obtain ⟨t, ok⟩ := QEDBatch.accepts (test n p) (s := ∅)
    (fun r hr => good_iff.mpr ⟨a r hr, h.2 r hr⟩) (by simp) distinct
  refine ⟨t, ok, ?_⟩
  rw [(sound _ ok).2.2, ← tables_length, ← h.1.length_eq, List.length_map]

theorem rooted_example : checkRooted 5 1 (ring 5 [6,3,4,1,2,7]) = true ∧
    readRooted 5 1 (ring 5 [6,3,4,1,2,7]) = some .alternating := by decide +kernel

theorem reject_mutations :
    checkRooted 5 1 ⟨[], [1,0,3,4,5,2], [6,3,4,1,2,7]⟩ = false ∧
    checkRooted 5 1 (ring 5 [6,1,4,3,2,7]) = false ∧
    checkRooted 5 1 (ring 5 [6,3,4,1,2,6]) = false ∧
    checkRooted 5 1 (ring 5 [7,6,4,5,2,3]) = false := by decide +kernel

end Canon.QEDChords.Replay
