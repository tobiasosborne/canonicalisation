import Canon.FlagIncidence.Generators
import Canon.SparseCoverage.Exact

/-!
# Consequences of sparse replay for typed diagrams

A sparse representative may number vertices and flags in an arbitrary
order. We use its literal equality to compare inputs. Reading a transport
between them passes through the common representative and only then
restricts to the two sorts.
-/

namespace Canon.FlagIncidence

open Sparse Sparse.Coverage
open CycleSymmetry (Bij)

variable {k n f m g : Nat} {D : Diagram k n f} {E : Diagram k m g}
  {c d : Coverage.Certificate} {a : Count.Gen}

/-- Read an actual graph image table, rejecting wrong lengths as well as
invalid permutations, colours or rows. -/
def readTransport (D : Diagram k n f) (E : Diagram k m g) (a : Count.Gen) :
    Option (Transport D E) :=
  if h : checkIso D.graph E.graph a then some (ofIso (checkIso_iff.mp h).2) else none

theorem readTransport_iff {t : Transport D E} :
    readTransport D E a = some t ↔ Coverage.table (n + f) t.push = a := by
  constructor
  · intro h
    rw [readTransport] at h
    split at h <;> try contradiction
    rename_i ok
    cases h
    obtain ⟨len, iso⟩ := checkIso_iff.mp ok
    rw [D.graph_n] at len
    apply Array.toList_inj.mp
    rw [Coverage.table, List.toList_toArray, ← whole, len]
    exact List.map_inj_left.mpr fun x hx => ofIso_push iso x (List.mem_range.mp hx)
  · rintro rfl
    have ok : checkIso D.graph E.graph (Coverage.table (n + f) t.push) = true :=
      checkIso_iff.mpr ⟨by simp [Coverage.table], t.iso_of_agree (fun _ hx => (act_table hx).symm)⟩
    rw [readTransport, dite_eq_left ok]
    exact congrArg some (Transport.faithful fun x hx => (ofIso_push _ x hx).trans (act_table hx))

private theorem word_iso {l : Word} (h : Automorphism D.graph l) :
    Iso D.graph D.graph (Count.act l.toArray) := by
  obtain ⟨p, iso, rfl⟩ := h
  exact iso.congr D.closed fun _ hx => (act_table hx).symm

/-- The order counted by the sparse checker uses literal tables on the
graph's finite range, with each table counted once. -/
def tableBij (D : Diagram k n f) :
    Bij (Transport D D) {l // Automorphism D.graph l} where
  toFun t := ⟨(List.range D.graph.n).map t.push, _, t.iso, rfl⟩
  inv l := ofIso (word_iso l.property)
  left t := by
    apply Transport.faithful
    intro x hx
    exact (ofIso_push _ x hx).trans (act_table (by rwa [D.graph_n]))
  right l := by
    obtain ⟨l, h⟩ := l
    obtain ⟨p, iso, rfl⟩ := h
    apply Subtype.ext
    apply List.map_inj_left.mpr
    intro x hx
    have inside := List.mem_range.mp hx
    exact (ofIso_push _ x (by rwa [D.graph_n] at inside)).trans (act_table inside)

/-- No assumption about generation or a separately supplied group order. -/
theorem checked_order (v : Coverage.Verified D.graph c) :
    CycleSymmetry.Size (Transport D D) c.order := by
  obtain ⟨xs, nd, len, mem⟩ := v.order
  rw [← len]
  exact CycleSymmetry.Size.via (tableBij D) (QuarticCheck.Size.listed nd mem)

/-- A list of actual diagram automorphisms in the submitted generator order. -/
def checkedGenerators (v : Coverage.Verified D.graph c) : List (Transport D D) :=
  liftGenerators (gs := c.generators) (D := D) v.legal

/-- The typed list displays the submitted arrays entry by entry, in the
same order. Only entries on actual graph nodes are compared. -/
theorem checkedGenerators_push (v : Coverage.Verified D.graph c) :
    (checkedGenerators v).map (fun t => (List.range (n + f)).map t.push) =
      c.generators.map fun a => (List.range (n + f)).map (Count.act a) := by
  rw [← List.attach_map_val (l := c.generators)
    (f := fun a => (List.range (n + f)).map (Count.act a))]
  unfold checkedGenerators liftGenerators
  rw [List.map_map]
  apply List.map_congr_left
  intro a _
  exact List.map_congr_left fun x hx => ofIso_push _ x (List.mem_range.mp hx)

theorem checked_full (v : Coverage.Verified D.graph c) (t : Transport D D) :
    Schreier.Generated (Transport.group D) (checkedGenerators v) t :=
  (full_iff (D := D) (gs := c.generators) v.legal).mpr v.full t

theorem checked_canonical (v : Coverage.Verified D.graph c) (w : Coverage.Verified E.graph d) :
    Nonempty (Transport D E) ↔ c.representative = d.representative := by
  rw [← v.canonical w]
  exact ⟨fun ⟨t⟩ => ⟨_, t.iso⟩, fun ⟨_, iso⟩ => ⟨ofIso iso⟩⟩

private theorem through_iso (v : Coverage.Verified D.graph c) (w : Coverage.Verified E.graph d)
    (same : c.representative = d.representative) :
    Iso D.graph E.graph (back E.graph (Count.act d.image) ∘ Count.act c.image) := by
  have a := v.transport
  rw [same] at a
  exact a.trans (w.transport.symm E.closed)

/-- Follow the first image then undo the second. -/
def through (v : Coverage.Verified D.graph c) (w : Coverage.Verified E.graph d)
    (same : c.representative = d.representative) : Transport D E :=
  ofIso (through_iso v w same)

theorem through_push (v : Coverage.Verified D.graph c) (w : Coverage.Verified E.graph d)
    (same : c.representative = d.representative) (x : Nat) (hx : x < n + f) :
    (through v w same).push x = back E.graph (Count.act d.image) (Count.act c.image x) :=
  ofIso_push _ x hx

/-- A common representative gives exactly as many transports as the
reported input order. Each is a generated input symmetry followed by the
displayed route through the representative. -/
theorem checked_routes (v : Coverage.Verified D.graph c) (w : Coverage.Verified E.graph d)
    (same : c.representative = d.representative) :
    CycleSymmetry.Size (Transport D E) c.order ∧
      ∀ t : Transport D E, ∃ a, Schreier.Generated (Transport.group D) (checkedGenerators v) a ∧
        t = a.trans (through v w same) := by
  let routes := (through v w same).routes
  exact ⟨CycleSymmetry.Size.via routes.symm (checked_order v),
    fun t => ⟨routes.inv t, checked_full v _, (routes.right t).symm⟩⟩

end Canon.FlagIncidence
