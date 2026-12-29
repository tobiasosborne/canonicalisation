import Canon.Quartic.Classes
import Canon.Quartic.OrdinaryCheck
import Canon.QuarticCheck.Lift

/-!
# A basis of literal contractions in one degree

A complete list of accepted claims gives a list of mate words. Every slot
quadruple is read as `R_abcd`. These single contractions are a basis of all
complete contractions of `n` curvature tensors, modulo exchange of factors,
antisymmetry in a pair, exchange of the pairs and the first Bianchi identity.
-/

namespace Canon.Quartic.Ordinary

open Lean.Grind Canon.QuarticCheck Canon.Quartic.Compact
open Matching

variable {n : Nat}

/-- Bases of the functions along each representative form a basis of the
functionals on all contractions. -/
theorem glue_coordinates {k : Nat} {M : Fin k → Matching n}
    (unique : ∀ N, ∃ i, Same (M i) N ∧ ∀ j, Same (M j) N → j = i) {ι : Fin k → Type}
    {t : (i : Fin k) → ι i → ((Fin n → Fin 3) → Rat) → Rat}
    (rows : ∀ i, Coordinates (Riemann (M i)) (t i)) :
    Coordinates (Curved (n := n)) fun (p : Σ i, ι i) f => t p.1 p.2 (along f (M p.1)) := by
  intro q
  let g (i : Fin k) := Classical.choose (rows i fun j => q ⟨i, j⟩)
  have hg (i : Fin k) := Classical.choose_spec (rows i fun j => q ⟨i, j⟩)
  have inside (i : Fin k) : Riemann (M i) (g i) := (hg i).1
  refine ⟨glue unique g, glue_curved unique inside, fun p => ?_, fun f hf values => ?_⟩
  · show t p.1 p.2 (along (glue unique g) (M p.1)) = q p
    rw [glue_along unique inside]
    exact (hg p.1).2.1 p.2
  · refine curved_ext unique hf (glue_curved unique inside) fun i => ?_
    rw [glue_along unique inside]
    exact (hg i).2.2 _ (hf.riemann (M i)) fun j => values ⟨i, j⟩

/-! ## Claims -/

/-- A graph row and the binary words claimed for it. -/
structure Claim where
  graph : QuarticCheck.Row
  masks : List Nat

/-- The diagram wired up from the edge counts of a row. -/
def diagram (n : Nat) (row : QuarticCheck.Row) : Option (Matching n) :=
  (realise n row.edges).map Subtype.val

/-- Read the slots at `v` as `acdb` when digit `v` of the word is set. -/
def contraction (M : Matching n) (s : Nat) : Matching n := act (spin (point n s)) M

/-- What acceptance of one claim says about its diagram. -/
structure Claim.Holds (c : Claim) (M : Matching n) : Prop where
  wired : diagram n c.graph = some M
  graph : c.graph.Describes M
  length : c.masks.length = c.graph.dim
  basis : Basis M c.masks

theorem Claim.sound {c : Claim} {e : Entry} (h : checkRow n c.graph c.masks = some e) :
    QuarticCheck.checkRow n c.graph = some e ∧ ∃ M : Matching n, c.Holds M := by
  obtain ⟨graph, M, wired, describes, length, basis⟩ := checkRow_sound h
  exact ⟨graph, M, wired, describes, length, basis⟩

/-- Check claims in order, stopping at the first failure. -/
def checkRows (n : Nat) : List Claim → Option (List Entry)
  | [] => some []
  | c :: cs =>
    match checkRow n c.graph c.masks with
    | none => none
    | some e =>
      match checkRows n cs with
      | none => none
      | some es => some (e :: es)

theorem checkRows_sound {cs : List Claim} {es : List Entry} (h : checkRows n cs = some es) :
    QuarticCheck.checkRows n (cs.map Claim.graph) = some es ∧
      ∀ c ∈ cs, ∃ M : Matching n, c.Holds M := by
  induction cs generalizing es with
  | nil => exact ⟨h, fun _ h => nomatch h⟩
  | cons c cs ih =>
    rw [checkRows] at h
    split at h
    · cases h
    · rename_i e he
      split at h
      · cases h
      · rename_i es' hes
        cases h
        obtain ⟨graph, basis⟩ := Claim.sound he
        obtain ⟨graphs, bases⟩ := ih hes
        refine ⟨by rw [List.map_cons, QuarticCheck.checkRows, graph]; dsimp only; rw [graphs],
          fun c' hc => ?_⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · exact basis
        · exact bases c' hc

/-- Checking can be split into batches. -/
theorem checkRows_append {cs more : List Claim} {es fs : List Entry}
    (h : checkRows n cs = some es) (h' : checkRows n more = some fs) :
    checkRows n (cs ++ more) = some (es ++ fs) := by
  induction cs generalizing es with
  | nil => cases h; exact h'
  | cons c cs ih =>
    rw [List.cons_append, checkRows]
    rw [checkRows] at h
    split at h
    · cases h
    · rename_i e he
      split at h
      · cases h
      · rename_i es' hes
        cases h
        rw [ih hes]
        rfl

/-! ## The whole degree -/

/-- A row number and the number of a word in that row. -/
abbrev Index (cs : List Claim) := Σ i : Fin cs.length, Fin cs[i].masks.length

/-- All indices, row by row. -/
def indices (cs : List Claim) : List (Index cs) :=
  (List.finRange cs.length).flatMap fun i =>
    (List.finRange cs[i].masks.length).map fun j => ⟨i, j⟩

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

theorem indices_length {cs : List Claim} (h : ∀ c ∈ cs, c.masks.length = c.graph.dim) :
    (indices cs).length = (cs.map fun c => c.graph.dim).sum := by
  rw [indices, List.length_flatMap]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.length_map, List.length_finRange, List.getElem_finRange]
    exact h _ (List.getElem_mem _)

/-- The diagrams wired up from the claims represent every contraction once,
and the listed words are a basis along each of them. -/
structure Complete (cs : List Claim) (M : Fin cs.length → Matching n) : Prop where
  holds : ∀ i : Fin cs.length, cs[i].Holds (M i)
  unique : ∀ N : Matching n, ∃ i, Same (M i) N ∧ ∀ j, Same (M j) N → j = i

/-- The accepted mate words, one for each index. -/
def word {cs : List Claim} (M : Fin cs.length → Matching n) (p : Index cs) : Matching n :=
  contraction (M p.1) cs[p.1].masks[p.2]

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

namespace Complete

variable {cs : List Claim} {M : Fin cs.length → Matching n} (h : Complete cs M)
include h

/-- The accepted mate words are a basis. A functional that respects the
curvature relations may take any rational values on them, and is determined
by these values. -/
theorem basis : Coordinates (Curved (F := Rat) (n := n)) fun (p : Index cs) f => f (word M p) :=
  glue_coordinates (ι := fun i => Fin cs[i].masks.length)
    (t := fun i j f => f (point n cs[i].masks[j])) h.unique fun i => (h.holds i).basis

/-- Every contraction is a unique rational combination of the accepted ones,
valid for all functionals that respect the curvature relations. -/
theorem reduce (N : Matching n) : ∃ a : Index cs → Rat,
    (∀ f, Curved f → f N = lsum (indices cs) fun p => a p * f (word M p)) ∧
    ∀ a' : Index cs → Rat, (∀ f, Curved f →
      f N = lsum (indices cs) fun p => a' p * f (word M p)) → a' = a :=
  h.basis.expand (curved_subspace n) (fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
    (indices_nodup cs) mem_indices (u := fun f => f N) ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Different indices name different mate words. -/
theorem word_inj {p q : Index cs} (e : word M p = word M q) : p = q := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨f, _, values, _⟩ := h.basis fun r => if r = p then 1 else 0
  have hp : f (word M p) = if p = p then 1 else 0 := values p
  have hq : f (word M q) = if q = p then 1 else 0 := values q
  rw [e, hq, ite_eq_left rfl, ite_eq_right fun h => ne h.symm] at hp
  exact absurd hp (by decide +kernel)

/-- The number of accepted words is the dimension of the whole space. -/
theorem dimension : HasDim (Curved (F := Rat) (n := n)) (cs.map fun c => c.graph.dim).sum := by
  have := h.basis.dim (curved_subspace n) (fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
    (indices_nodup cs) mem_indices
  rwa [indices_length fun c hc => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    exact (h.holds ⟨i, hi⟩).length] at this

end Complete

end Canon.Quartic.Ordinary
