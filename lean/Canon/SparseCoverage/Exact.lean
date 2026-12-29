import Canon.SparseCoverage.Check

/-!
# Consequences of acceptance

A verified answer attains the global minimum of the stated refinement
tree. Its ties are exactly the automorphism group, in bijection with
ordinary pushforward tables in input order. No hypothesis about pruning,
a generator search or an external group order occurs in these results.
-/

namespace Canon.Sparse.Coverage
open Count

variable {g h : Graph} {p : Nat → Nat} {c d : Certificate} {l : Word} {k : List Word}

theorem Verified.minimum (v : Verified g c) (e : Leaf g (start g) l k) : c.goal.key ≤ k :=
  v.covered.lower l k e

theorem Verified.equal_keys (v : Verified g c) (w : Verified h d) (f : Iso g h p) :
    c.goal.key = d.goal.key :=
  List.le_antisymm (v.minimum (w.attained.transport w.graph (f.symm v.graph)))
    (w.minimum (v.attained.transport v.graph f))

/-- Literal, including the colours and the order inside each adjacency row. -/
theorem Verified.canonical (v : Verified g c) (w : Verified h d) :
    (∃ p, Iso g h p) ↔ c.representative = d.representative := by
  constructor
  · rintro ⟨p, f⟩
    obtain ⟨colours, rows⟩ := List.cons.inj (List.cons.inj (v.equal_keys w f)).2
    have ext {a b : Graph} (x : a.colours = b.colours) (y : a.rows = b.rows) : a = b := by
      cases a; cases b; congr
    exact ext (Array.toList_inj.mp colours) (Array.toList_inj.mp rows)
  · intro eq
    have first := v.transport
    rw [eq] at first
    exact ⟨_, first.trans (w.transport.symm w.graph)⟩

/-- Two successful checks of the very same proof force agreement at every
input vertex. Only the storage order within each row may be different. -/
theorem Verified.bound_to_input (v : Verified g c) (w : Verified h c) : Iso g h id := by
  have f := v.transport.trans (w.transport.symm w.graph)
  refine Iso.congr v.graph f fun i hi => ?_
  exact w.transport.left (by rw [← w.image, v.image]; exact hi)

/-- Generator words describe exactly the full input automorphism group,
with equality restricted to real vertices. -/
theorem Verified.full (v : Verified g c) (p : Nat → Nat) :
    Iso g g p ↔ ∃ z, Generated c.generators z ∧ ∀ i, i < g.n → p i = z i := by
  constructor
  · intro f
    obtain ⟨z, hz, eq⟩ := v.covered.copies _ (v.attained.transport v.graph f)
    exact ⟨z, hz, fun i hi => List.map_inj_left.mp eq.symm i (v.base.mem.mpr hi)⟩
  · rintro ⟨z, hz, eq⟩
    exact (v.legal.generated hz).congr v.graph (fun i hi => (eq i hi).symm)

/-- Right coset in application order. Apply the input automorphism first. -/
theorem Verified.transports (v : Verified g c) (p : Nat → Nat) :
    Iso g c.representative p ↔ ∃ z, Generated c.generators z ∧
      ∀ i, i < g.n → p i = act c.image (z i) := by
  constructor
  · intro f
    obtain ⟨z, hz, eq⟩ := (v.full _).mp (f.trans (v.transport.symm v.graph))
    refine ⟨z, hz, fun i hi => ?_⟩
    rw [← eq _ hi]
    exact (v.transport.right (f.inside hi)).symm
  · rintro ⟨z, hz, eq⟩
    exact ((v.legal.generated hz).trans v.transport).congr v.graph (fun i hi => (eq i hi).symm)

/-- An ordinary image table on the finite input. -/
def Automorphism (g : Graph) (l : Word) :=
  ∃ p, Iso g g p ∧ (List.range g.n).map p = l

theorem Verified.order (v : Verified g c) : Size c.order (Automorphism g) := by
  let encode := fun x : Word => (positions c.goal.vertices).toList.map (act x.toArray)
  let decode := fun y : Word => c.goal.vertices.map (act y.toArray)
  have pack (f : Nat → Nat) :
      encode (c.goal.vertices.map f) = (List.range g.n).map f := v.base.pull f
  have unpack (f : Nat → Nat) :
      decode ((List.range g.n).map f) = c.goal.vertices.map f := v.base.unpull f
  refine v.covered.size.transport encode decode ?_ ?_ ?_ ?_
  · intro x e
    obtain ⟨f, hf, rfl⟩ := v.covered.copies x e
    exact ⟨_, v.legal.generated hf, (pack _).symm⟩
  · rintro _ ⟨f, hf, rfl⟩
    rw [unpack]
    exact v.attained.transport v.graph hf
  · intro x e
    obtain ⟨f, _, rfl⟩ := v.covered.copies x e
    rw [pack, unpack]
  · rintro _ ⟨f, _, rfl⟩
    rw [unpack, pack]

/-- End-to-end statements for an actual successful replay. -/
theorem exact_result (ok : check g c) :
    Iso g c.representative (act c.image) ∧
    Leaf g (start g) c.goal.vertices c.goal.key ∧
    (∀ x y, Leaf g (start g) x y → c.goal.key ≤ y) ∧
    (∀ p, Iso g g p ↔ ∃ z, Generated c.generators z ∧ ∀ i, i < g.n → p i = z i) ∧
    Size c.order (Automorphism g) :=
  let v := sound ok
  ⟨v.transport, v.attained, fun _ _ => v.minimum, v.full, v.order⟩

end Canon.Sparse.Coverage
