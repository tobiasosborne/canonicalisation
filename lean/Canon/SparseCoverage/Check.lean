import Canon.SparseCoverage.Replay

/-!
# Bind replay to the caller's graph

The inverse of the submitted image is the base numbering for all copies.
The certificate is checked against the separate input, including every
colour, neighbourhood and generator. Success requires a positive count
and exact exhaustion of the preorder stream.
-/

namespace Canon.Sparse.Coverage
open Count

structure Certificate where
  image : Gen
  representative : Graph
  trace : Word
  generators : List Gen
  order : Nat
  proof : Tape
  deriving Repr

def Certificate.goal (c : Certificate) : Goal :=
  ⟨(positions c.image.toList).toList, c.trace, c.representative, c.generators⟩

def closed (g : Graph) := (List.range g.n).all fun i => (g.row i).all fun j => decide (j < g.n)

def checkIso (g h : Graph) (a : Gen) :=
  g.n == h.n && checkPerm g.n a.toList &&
  (List.range g.n).all fun i =>
    g.colour i == h.colour (act a i) &&
    ((g.row i).map (act a)).mergeSort == (h.row (act a i)).mergeSort

def check (g : Graph) (c : Certificate) : Bool :=
  closed g && checkIso g c.representative c.image &&
  c.generators.all (checkIso g g) && decide (0 < c.order) &&
  decide (replay g c.goal (g.n + 1) (start g) c.proof = some (c.order, []))

/-- A caller can cap the number of replay records independently of the
producer's budget. Out of budget has no success or rejection verdict. -/
def bounded (g : Graph) (c : Certificate) (limit : Nat) : Option Bool :=
  if c.proof.length ≤ limit then some (check g c) else none

variable {g h : Graph} {p q : Nat → Nat} {l : Word} {a : Gen} {c : Certificate}
  {limit : Nat}

theorem exhausted : bounded g c limit = none ↔ limit < c.proof.length := by
  simp [bounded]

theorem within {b : Bool} : bounded g c limit = some b ↔
    c.proof.length ≤ limit ∧ check g c = b := by
  simp [bounded]

theorem closed_iff : closed g = true ↔ g.Closed := by
  simp only [closed, List.all_eq_true, List.mem_range, decide_eq_true_eq, Graph.Closed]

theorem checkIso_iff : checkIso g h a = true ↔ a.size = g.n ∧ Iso g h (act a) := by
  simp only [checkIso, Bool.and_eq_true, beq_iff_eq, checkPerm_iff, List.all_eq_true,
    List.mem_range, sorted_iff]
  constructor
  · rintro ⟨⟨size, perm⟩, rows⟩
    have same : a.size = g.n := by simpa using perm.length_eq
    refine ⟨same, ⟨?_, fun i hi => (rows i hi).1, fun i hi => (rows i hi).2⟩⟩
    rw [← size, ← same, whole, same]
    exact perm
  · rintro ⟨size, iso⟩
    refine ⟨⟨iso.size, ?_⟩, fun i hi => ⟨iso.colours i hi, iso.rows i hi⟩⟩
    have e := iso.perm
    rwa [← iso.size, ← size, whole, size] at e

theorem numbering.inverse (a : numbering g l) : numbering g (positions l).toList := by
  have t := a.map (act (positions l))
  have eq : g.n = (positions l).size := by simp [positions, table, a.len]
  rw [a.read] at t
  unfold numbering
  rw [← whole, ← eq]
  exact t.symm

theorem numbering.pull (a : numbering g l) (p : Nat → Nat) :
    (positions l).toList.map (act (l.map p).toArray) = (List.range g.n).map p := by
  have eq : (positions l).size = g.n := by simp [positions, table, a.len]
  rw [← whole, eq, List.map_map]
  apply List.map_inj_left.mpr
  intro i hi
  have m := List.idxOf_lt_length_iff.mpr (a.mem.mpr (List.mem_range.mp hi))
  rw [Function.comp_apply, a.index (List.mem_range.mp hi)]
  simp [act, List.getElem?_eq_getElem m, List.getElem_idxOf m]

theorem numbering.unpull (a : numbering g l) (p : Nat → Nat) :
    l.map (act (table g.n p)) = l.map p :=
  List.map_inj_left.mpr fun _ m => act_table (a.mem.mp m)

theorem numbering.inverse_inverse (a : numbering g l) :
    (positions (positions l).toList).toList = l := by
  have x := a.inverse.read
  have y := a.pull id
  simp only [List.map_id] at y
  have eq : (List.range g.n).map (act (positions (positions l).toList)) =
      (List.range g.n).map (act l.toArray) := by
    refine List.map_inj_left.mpr fun i hi =>
      List.map_inj_left.mp (x.trans y.symm) i (a.inverse.mem.mpr (List.mem_range.mp hi))
  have left : g.n = (positions (positions l).toList).size := by
    simp [positions, table, a.len]
  have right : g.n = l.toArray.size := by simp [a.len]
  exact (whole _).symm.trans (by rw [← left, eq, right, whole])

theorem Iso.congr (cg : g.Closed) (f : Iso g h p) (e : ∀ i, i < g.n → p i = q i) :
    Iso g h q := by
  have eq : (List.range g.n).map p = (List.range g.n).map q :=
    List.map_inj_left.mpr fun _ m => e _ (List.mem_range.mp m)
  refine ⟨eq ▸ f.perm, fun i hi => ?_, fun i hi => ?_⟩
  · rw [← e i hi, f.colours i hi]
  · have row : (g.row i).map p = (g.row i).map q :=
      List.map_inj_left.mpr fun j m => e _ (cg i hi j m)
    rw [← e i hi, ← row]
    exact f.rows i hi

theorem Goal.legal.generated {z : Goal} (legal : z.legal g)
    (gen : Generated z.generators p) : Iso g g p := by
  induction gen with
  | one => exact .refl _
  | step _ m ih => exact ih.trans (legal _ m)

/-- The structural proof entails the full tree bound and exact tie count. -/
structure Verified (g : Graph) (c : Certificate) : Prop where
  graph : g.Closed
  image : c.image.size = g.n
  transport : Iso g c.representative (act c.image)
  legal : c.goal.legal g
  positive : 0 < c.order
  covered : Covered g c.goal (start g) c.order

theorem sound (ok : check g c) : Verified g c := by
  simp only [check, Bool.and_eq_true, closed_iff, checkIso_iff, List.all_eq_true,
    decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨cg, size, transport⟩, gens⟩, pos⟩, read⟩ := ok
  have legal : c.goal.legal g := fun a m => (gens a m).2
  exact ⟨cg, size, transport, legal, pos, replay_sound cg legal .root read⟩

theorem Verified.permutation (v : Verified g c) : numbering g c.image.toList := by
  have perm := v.transport.perm
  rw [← v.transport.size, ← v.image, whole, v.image] at perm
  exact perm

theorem Verified.base (v : Verified g c) : numbering g c.goal.vertices :=
  v.permutation.inverse

/-- Positive count ensures the submitted numbering itself is a leaf.
An accepting stream need not have visited it directly. -/
theorem Verified.attained (v : Verified g c) :
    Leaf g (start g) c.goal.vertices c.goal.key := by
  obtain ⟨x, hit⟩ := v.covered.size.witness v.positive
  obtain ⟨p, hp, rfl⟩ := v.covered.copies x hit
  have f := v.legal.generated hp
  have e := hit.transport v.graph (f.symm v.graph)
  rwa [v.base.map_left f] at e

theorem Verified.literal (v : Verified g c) :
    code g c.goal.vertices = c.representative.colours.toList :: c.representative.rows.toList := by
  obtain ⟨_, _, eq⟩ := v.attained.shape
  exact (List.cons.inj eq).2.symm

end Canon.Sparse.Coverage
