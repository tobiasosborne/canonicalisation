import Canon.Quartic.Classes
import Canon.Quartic.Soundness
import Canon.QuarticCheck.Lift

/-!
# A basis of all curvature contractions of one degree

Acceptance of a complete list of claims gives a basis of the rational
combinations of complete contractions of `n` curvature tensors, modulo the
four relations in `Curved`. Each basis element is an explicit combination of
contractions along the diagram that the checker wires up from its row.
-/

namespace Canon.Quartic.Compact

open Lean.Grind Canon.QuarticCheck
open Matching

variable {n : Nat}

/-- The value of an element along `M` for a functional on all contractions. -/
def Element.on (n : Nat) (d : Element) (M : Matching n) (f : Matching n → Rat) : Rat :=
  d.value n (along f M)

/-- Written out, an element is a rational combination of contractions. -/
theorem Element.on_eq (d : Element) (M : Matching n) (f : Matching n → Rat) :
    d.on n M f = lsum (choices n) fun x => d.weight n x * f (act (spin x) M) := rfl

theorem on_linear (d : Element) (M : Matching n) : Linear (d.on n M) :=
  linear_sum (choices n) (d.weight n) fun x => act (spin x) M

/-- A row number and the number of an element in that row. -/
abbrev Index (cs : List Claim) := Σ i : Fin cs.length, Fin cs[i].basis.length

/-- All indices, row by row. -/
def indices (cs : List Claim) : List (Index cs) :=
  (List.finRange cs.length).flatMap fun i =>
    (List.finRange cs[i].basis.length).map fun j => ⟨i, j⟩

theorem mem_indices {cs : List Claim} (p : Index cs) : p ∈ indices cs :=
  List.mem_flatMap.mpr ⟨p.1, List.mem_finRange _, List.mem_map.mpr ⟨p.2, List.mem_finRange _, rfl⟩⟩

theorem indices_nodup (cs : List Claim) : (indices cs).Nodup := by
  rw [indices, List.Nodup, List.pairwise_flatMap]
  refine ⟨fun i _ => ?_, (List.nodup_finRange _).imp fun {i j} ne x hx y hy e => ?_⟩
  · rw [List.pairwise_map]
    exact (List.nodup_finRange _).imp fun ne e => ne (by cases e; rfl)
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Sigma.fst e)

/-- The diagrams of the claims represent every contraction once, and the
listed elements are a basis along each of them. -/
structure Complete (cs : List Claim) (M : Fin cs.length → Matching n) : Prop where
  holds : ∀ i : Fin cs.length, cs[i].Holds (M i)
  unique : ∀ N : Matching n, ∃ i, Same (M i) N ∧ ∀ j, Same (M j) N → j = i

/-- The accepted elements, one for each index. -/
def element {cs : List Claim} (M : Fin cs.length → Matching n) (p : Index cs) :
    (Matching n → Rat) → Rat := cs[p.1].basis[p.2].on n (M p.1)

theorem element_linear {cs : List Claim} (M : Fin cs.length → Matching n) (p : Index cs) :
    Linear (element M p) := on_linear _ _

/-- Distinct fingerprints and the right total make accepted claims complete. -/
theorem complete_of_entries {cs : List Claim} {es : List Entry} (h : checkRows n cs = some es)
    (total : mass n es = oddProduct (2 * n)) (nd : (es.map (·.print)).Nodup) :
    ∃ M, Complete (n := n) cs M := by
  obtain ⟨graphs, bases⟩ := checkRows_sound h
  obtain ⟨M', atlas⟩ := entries_sound graphs total nd
  have rows (i : Fin cs.length) := bases cs[i] (List.getElem_mem _)
  let M (i : Fin cs.length) : Matching n := Classical.choose (rows i)
  have holds (i : Fin cs.length) : cs[i].Holds (M i) := Classical.choose_spec (rows i)
  have len : (cs.map Claim.graph).length = cs.length := List.length_map _
  -- The atlas theorem may use another diagram with the same edge counts.
  have same (i : Fin cs.length) : Same (M' (i.cast len.symm)) (M i) := by
    obtain ⟨g, hg, _⟩ := same_of_triangle (M := M' (i.cast len.symm)) (N := M i) (by
      rw [← (atlas.row (i.cast len.symm)).edges, ← (holds i).graph.edges]
      simp)
    exact ⟨g, hg⟩
  refine ⟨M, holds, fun N => ?_⟩
  obtain ⟨i, hi, only⟩ := atlas.unique N
  refine ⟨i.cast len, (same (i.cast len)).symm.trans hi, fun j hj => ?_⟩
  have := only (j.cast len.symm) ((same j).trans hj)
  rw [← this]
  rfl

/-- What the command line program establishes about its input. -/
theorem complete_sound {cs : List Claim} {es : List Entry} (h : checkRows n cs = some es)
    (ok : complete n es = true) : ∃ M, Complete (n := n) cs M := by
  rw [complete, Bool.and_eq_true, beq_iff_eq] at ok
  exact complete_of_entries h ok.1 (distinct_sound ok.2)

/-- The accepted elements are a basis. Their values may be prescribed, and
determine a functional that respects the curvature relations. -/
theorem Complete.basis {cs : List Claim} {M : Fin cs.length → Matching n} (h : Complete cs M) :
    Coordinates (Curved (n := n)) (element M) := by
  intro q
  have rows (i : Fin cs.length) := (h.holds i).basis fun j => q ⟨i, j⟩
  let g (i : Fin cs.length) := Classical.choose (rows i)
  have hg (i : Fin cs.length) : Riemann (M i) (g i) := (Classical.choose_spec (rows i)).1
  refine ⟨glue h.unique g, glue_curved h.unique hg, fun p => ?_, fun f hf values => ?_⟩
  · rw [element, Element.on, glue_along h.unique hg]
    exact (Classical.choose_spec (rows p.1)).2.1 p.2
  · refine curved_ext h.unique hf (glue_curved h.unique hg) fun i => ?_
    rw [glue_along h.unique hg]
    exact (Classical.choose_spec (rows i)).2.2 _ (hf.riemann (M i)) fun j => values ⟨i, j⟩

/-- Every contraction is a unique rational combination of the accepted
elements, valid for all functionals that respect the curvature relations. -/
theorem Complete.reduce {cs : List Claim} {M : Fin cs.length → Matching n} (h : Complete cs M)
    (N : Matching n) : ∃ a : Index cs → Rat,
      (∀ f, Curved f → f N = lsum (indices cs) fun p => a p * element M p f) ∧
      ∀ a' : Index cs → Rat, (∀ f, Curved f →
        f N = lsum (indices cs) fun p => a' p * element M p f) → a' = a :=
  h.basis.expand (curved_subspace n) (element_linear M) (indices_nodup cs) mem_indices
    (u := fun f => f N) ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The space of all curvature contractions has the reported dimension. -/
theorem Complete.dimension {cs : List Claim} {M : Fin cs.length → Matching n}
    (h : Complete cs M) :
    HasDim (Curved (F := Rat) (n := n)) (cs.map fun c => c.graph.dim).sum := by
  have := h.basis.dim (curved_subspace n) (element_linear M) (indices_nodup cs) mem_indices
  have len : (indices cs).length = (cs.map fun c => c.graph.dim).sum := by
    rw [indices, List.length_flatMap]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.length_map, List.length_finRange, List.getElem_finRange]
      exact (h.holds ⟨i, by simpa using h2⟩).length
  rwa [len] at this

end Canon.Quartic.Compact
