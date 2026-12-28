import Canon.Paired

/-!
# Orbit sizes of labelled paired-port wirings

Split a boundary move into its target wiring and a stabiliser element.
The targets are exactly one signature fibre. Counting the resulting product
justifies natural division, and counting the disjoint fibres recovers (2n)!.
-/

namespace Canon.Wiring

open CycleSymmetry (Auto Bij Size)

variable {n : Nat}

/-! ## Transport fibres -/

/-- A labelled wiring with the same signature as the source. -/
abbrev Orbit (w : Raw n) := { v : Raw n // signature v = signature w }

/-- All boundary moves taking the specified source to the specified target. -/
abbrev Transport (w v : Raw n) :=
  { p : Boundary n × Boundary n // act w p.1 p.2 = v }

/-- Products act in written order. A transport to `v` is a fixer of `w`
followed by the chosen transport `r`. -/
def cosetBij {w v : Raw n} (r : Transport w v) : Bij (Stabiliser w) (Transport w v) where
  toFun g := ⟨(g.val.1.mul r.val.1, g.val.2.mul r.val.2), by
    rw [← act_mul, g.property, r.property]⟩
  inv p := ⟨(p.val.1.mul r.val.1.symm, p.val.2.mul r.val.2.symm), by
    rw [← act_mul, p.property.trans r.property.symm, act_mul, Auto.mul_symm, Auto.mul_symm,
      act_one]⟩
  left g := by
    apply Subtype.ext
    simp only [Auto.mul_assoc, Auto.mul_symm, Auto.mul_one]
  right p := by
    apply Subtype.ext
    simp only [Auto.mul_assoc, Auto.symm_mul, Auto.mul_one]

/-- Remembering the value of a function adds no information. -/
private def groupByTarget {α β : Type} (f : α → β) {P : β → Prop} (mem : ∀ x, P (f x)) :
    Bij (Σ y : { b // P b }, { x // f x = y.val }) α where
  toFun t := t.2.val
  inv x := ⟨⟨f x, mem x⟩, ⟨x, rfl⟩⟩
  left t := by
    obtain ⟨⟨y, _⟩, ⟨x, h⟩⟩ := t
    change f x = y at h
    subst y
    rfl
  right _ := rfl

/-- When all fibres have the same parametrisation, split off the target. -/
private def fibreProduct {α β γ : Type} (f : α → β) {P : β → Prop} (mem : ∀ x, P (f x))
    (e : ∀ y : { b // P b }, Bij γ { x // f x = y.val }) :
    Bij ({ b // P b } × γ) α :=
  let split : Bij ({ b // P b } × γ) (Σ y : { b // P b }, { x // f x = y.val }) :=
    { toFun := fun t => ⟨t.1, e t.1 t.2⟩
      inv := fun t => (t.1, (e t.1).inv t.2)
      left := fun t => congrArg (Prod.mk t.1) ((e t.1).left t.2)
      right := fun t => congrArg (Sigma.mk t.1) ((e t.1).right t.2) }
  split.trans (groupByTarget f mem)

/-- Choose one transport per target and use its coset bijection in that fibre. -/
noncomputable def orbitBij (w : Raw n) :
    Bij (Orbit w × Stabiliser w) (Boundary n × Boundary n) :=
  let rep (v : Orbit w) : Nonempty (Transport w v.val) := by
    obtain ⟨a, b, h⟩ := (signature_eq_iff w v.val).mp v.property.symm
    exact ⟨⟨(a, b), h⟩⟩
  fibreProduct (fun p => act w p.1 p.2)
    (fun p => ((signature_eq_iff ..).mpr ⟨p.1, p.2, rfl⟩).symm)
    (fun v => cosetBij (Classical.choice (rep v)))

/-! ## Finite rankings and duplicate-free lists -/

variable {α : Type} {k s : Nat}

private theorem enumerate (h : Size α k) :
    ∃ xs : List α, xs.Nodup ∧ (∀ x, x ∈ xs) ∧ xs.length = k := by
  obtain ⟨e⟩ := h
  refine ⟨(List.finRange k).map e.inv, ?_, ?_, by simp⟩
  · exact (List.nodup_finRange k).map _ fun _ _ ne eq => ne (e.symm.inj eq)
  · exact fun x => List.mem_map.mpr ⟨e x, List.mem_finRange _, e.left x⟩

private theorem size_unique (a : Size α k) (b : Size α s) : k = s := by
  obtain ⟨xs, dx, cx, rfl⟩ := enumerate a
  obtain ⟨ys, dy, cy, rfl⟩ := enumerate b
  exact ((List.perm_ext_iff_of_nodup dx dy).mpr
    (fun x => iff_of_true (cx x) (cy x))).length_eq

private theorem listed_size {P : α → Prop} {xs : List α} (d : xs.Nodup)
    (mem : ∀ x, x ∈ xs ↔ P x) : Size { x // P x } xs.length := by
  have index (x : { x // P x }) := List.mem_iff_get.mp ((mem x.val).mpr x.property)
  let atIndex (i : Fin xs.length) : { x // P x } := ⟨xs.get i, (mem _).mp (xs.get_mem i)⟩
  let rank (x : { x // P x }) := Classical.choose (index x)
  have spec (x) : xs.get (rank x) = x.val := Classical.choose_spec (index x)
  refine ⟨⟨rank, atIndex, fun x => Subtype.ext (spec x), ?_⟩⟩
  intro i
  exact Fin.ext ((d.getElem_inj (hi := (rank (atIndex i)).isLt) (hj := i.isLt)).mp
    (spec (atIndex i)))

/-! ## Orbit–stabiliser -/

theorem orbit_stabiliser (w : Raw n) (ho : Size (Orbit w) k) (hs : Size (Stabiliser w) s) :
    k * s = Partitions.boundaryOrder n ^ 2 :=
  size_unique (Size.prod ho hs) (Size.via (orbitBij w) (acting_order n))

/-- Divisibility and the exact cardinality for any proved stabiliser size. -/
theorem orbit_size_of_stabiliser (w : Raw n) (hs : Size (Stabiliser w) s) :
    Size (Orbit w) (Partitions.boundaryOrder n ^ 2 / s) ∧
      s ∣ Partitions.boundaryOrder n ^ 2 := by
  obtain ⟨xs, d, all, _⟩ := enumerate (raw_order n)
  have ho : Size (Orbit w) (xs.filter fun v => signature v == signature w).length :=
    listed_size (d.filter _) fun v => by simp [all]
  have pos : 0 < s := by
    obtain ⟨e⟩ := hs
    exact (e ⟨(_, _), act_one w⟩).pos
  rw [← orbit_stabiliser w ho hs, Nat.mul_div_cancel _ pos]
  exact ⟨ho, Nat.dvd_mul_left ..⟩

theorem orbit_size (w : Raw n) :
    Size (Orbit w) (Partitions.orbitCount (signature w)) := by
  rw [Partitions.orbitCount, (signature_partition w).1]
  exact (orbit_size_of_stabiliser w (Paired.stabiliser_order w)).1

theorem stabiliser_dvd (w : Raw n) :
    Partitions.stabilizerOrder (signature w) ∣ Partitions.boundaryOrder n ^ 2 :=
  (orbit_size_of_stabiliser w (Paired.stabiliser_order w)).2

/-- Every partition occurs, so the count applies without supplying a representative. -/
theorem signature_size {p : List Nat} (hp : Partitions.IsPartition n p) :
    Size { v : Raw n // signature v = p } (Partitions.orbitCount p) := by
  obtain ⟨w, rfl⟩ := (signature_range n p).mpr (Partitions.mem_partitions.mpr hp)
  exact orbit_size w

/-! ## Exact division on a single boundary -/

/-- Regard the pulled-back right matching as a permutation of left ports. -/
private def rightMatching (w : Raw n) : Raw n :=
  ⟨(matchings w).R, (matchings w).R, (matchings w).RR, (matchings w).RR⟩

/-- Conjugate the right matching by a left boundary move. The diagonal
moves in the coset are exactly the translates of the two-colour automorphisms. -/
private def diagonalCosetBij {w v : Raw n} (r : Boundary n) (hr : act (rightMatching w) r r = v) :
    Bij (Automorphisms w) { a : Boundary n // act (rightMatching w) a a = v } :=
  let e := cosetBij (w := rightMatching w) (v := v) ⟨(r, r), hr⟩
  { toFun g :=
      let a : Boundary n := ⟨g.toBij, g.mapL, g.mapL⟩
      let p := e ⟨(a, a), (act_eq_iff ..).mpr fun x => (g.mapR x).symm⟩
      ⟨p.val.1, p.property⟩
    inv p :=
      let g := e.inv ⟨(p.val, p.val), p.property⟩
      ⟨g.val.1.toBij, g.val.1.mapL, fun x => ((act_eq_iff ..).mp g.property x).symm⟩
    left g := Auto.ext fun x => r.left (g x)
    right p := Subtype.ext (Auto.ext fun x => r.right (p.val x)) }

/-- The stabiliser order already divides the order of one side. -/
theorem stabiliser_dvd_boundary (w : Raw n) :
    Partitions.stabilizerOrder (signature w) ∣ Partitions.boundaryOrder n := by
  classical
  let f (a : Boundary n) := act (rightMatching w) a a
  let P (v : Raw n) := ∃ a, f a = v
  obtain ⟨xs, d, all, _⟩ := enumerate (raw_order n)
  have targets : Size { v // P v } (xs.filter fun v => decide (P v)).length :=
    listed_size (d.filter _) fun v => by simp [all]
  let e := fibreProduct f (P := P) (fun a => ⟨a, rfl⟩) fun v =>
    diagonalCosetBij (w := w) (Classical.choose v.property) (Classical.choose_spec v.property)
  have aut := Size.via (stabiliserBij w).symm (Paired.stabiliser_order w)
  rw [← size_unique (Size.prod targets aut) (Size.via e (boundary_order n))]
  exact Nat.dvd_mul_left ..

/-! ## Partition the labelled wirings by signature -/

/-- Sum whole orbit sizes for any test on signatures. Each accepted labelled
wiring occurs once, including when several parts of its signature coincide. -/
theorem filtered_raw_size (n : Nat) (test : List Nat → Bool) :
    Size { w : Raw n // test (signature w) = true }
      (((Partitions.partitions n).filter test).map Partitions.orbitCount).sum := by
  obtain ⟨xs, d, all, _⟩ := enumerate (raw_order n)
  let fibre (p : List Nat) := xs.filter fun w => signature w == p
  have distinct (p) : (fibre p).Nodup := d.filter _
  have mem (p) (w : Raw n) : w ∈ fibre p ↔ signature w = p := by simp [fibre, all]
  let ps := (Partitions.partitions n).filter test
  have dp : ps.Nodup := (Partitions.partitions_nodup n).filter test
  have lengths : ps.map Partitions.orbitCount = ps.map (fun p => (fibre p).length) := by
    apply List.map_congr_left
    intro p hp
    have part := Partitions.mem_partitions.mp (List.mem_filter.mp hp).1
    exact size_unique (signature_size part) (listed_size (distinct p) (mem p))
  rw [lengths, ← List.length_flatMap]
  apply listed_size
  · rw [List.Nodup, List.pairwise_flatMap]
    refine ⟨fun p _ => distinct p, dp.imp ?_⟩
    intro p q ne x hx y hy eq
    subst y
    exact ne (((mem p x).mp hx).symm.trans ((mem q x).mp hy))
  · intro w
    have hp := Partitions.mem_partitions.mpr (signature_partition w)
    simp [ps, List.mem_flatMap, mem, hp]

end Canon.Wiring

namespace Canon.Partitions

open Wiring

variable {n : Nat} {p : List Nat}

theorem stabilizerOrder_dvd_boundary (hp : IsPartition n p) :
    stabilizerOrder p ∣ boundaryOrder n := by
  obtain ⟨w, rfl⟩ := (signature_range n p).mpr (mem_partitions.mpr hp)
  exact stabiliser_dvd_boundary w

/-- Divide one side first to avoid forming the square. -/
theorem orbitCount_mul_div (hp : IsPartition n p) :
    orbitCount p = boundaryOrder n * (boundaryOrder n / stabilizerOrder p) := by
  rw [orbitCount, hp.1, Nat.pow_two, Nat.mul_div_assoc _ (stabilizerOrder_dvd_boundary hp)]

theorem stabilizerOrder_dvd (hp : IsPartition n p) :
    stabilizerOrder p ∣ boundaryOrder n ^ 2 := by
  obtain ⟨w, rfl⟩ := (signature_range n p).mpr (mem_partitions.mpr hp)
  exact stabiliser_dvd w

theorem orbitCount_exact (hp : IsPartition n p) :
    orbitCount p * stabilizerOrder p = boundaryOrder n ^ 2 := by
  rw [orbitCount, hp.1]
  exact Nat.div_mul_cancel (stabilizerOrder_dvd hp)

/-- With every signature included, the fibres exhaust all labelled bijections. -/
theorem orbitCount_sum (n : Nat) :
    ((partitions n).map orbitCount).sum = factorial (2 * n) := by
  have h := filtered_raw_size n (fun _ => true)
  rw [List.filter_eq_self.mpr (fun _ _ => rfl)] at h
  exact size_unique (CycleSymmetry.Size.via
    ⟨fun w => ⟨w, rfl⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩ h) (raw_order n)

end Canon.Partitions

namespace Canon.Wiring.Examples

open CycleSymmetry (Bij Port Size)

theorem empty_orbit : Size (Orbit (Bij.refl (Port 0))) 1 := by
  have h := orbit_size (Bij.refl (Port 0))
  rw [identity_signature] at h
  exact h

/-- Exchanging the two double edges contributes a factor of two to the stabiliser. -/
theorem two_pairs :
    Size (Orbit (Bij.refl (Port 2))) 8 ∧ Size (Orbit square) 16 := by
  have parallel := orbit_size (Bij.refl (Port 2))
  have cycle := orbit_size square
  rw [identity_signature] at parallel
  rw [square_signature] at cycle
  exact ⟨parallel, cycle⟩

/-- Count all labelled wirings in the seven surviving classes. -/
theorem surviving_wirings_ten :
    Size { w : Raw 10 // ¬ ∃ p : Stabiliser w, negative p.val.1.toBij = true }
      1117505228636160000 := by
  have h := filtered_raw_size 10 Partitions.survives
  have count :
      (((Partitions.partitions 10).filter Partitions.survives).map Partitions.orbitCount).sum =
        1117505228636160000 := by decide +kernel
  simp only [Paired.survives_iff, count] at h
  exact h

end Canon.Wiring.Examples
