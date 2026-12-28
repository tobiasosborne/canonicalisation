import Canon.Wiring

/-!
# Stabiliser order and survival of paired wirings

Put a raw wiring into cycle coordinates by matching its decomposition
against the family indexed by its signature. Transport both the full
stabiliser and the negative-fixer test. Count classes using predicates
on their raw representatives.
-/

namespace Canon.Paired

open Alternating Wiring
open CycleSymmetry (Bij Size Port Edge familyL familyR multiplicity)

variable {n : Nat}

/-! ## The cycle family has exactly the prescribed components -/

section Family

open CycleSymmetry

variable {d : Nat} {μ : Fin d → Nat}

private def family (μ : Fin d → Nat) : Matchings (Edge μ) where
  L := familyL
  R := familyR
  LL x := (family_matchings x).1
  RR x := (family_matchings x).2.2.1
  L_ne x := (family_matchings x).2.1
  R_ne x := (family_matchings x).2.2.2

private theorem returns_iff (x : Edge μ) (k : Nat) :
    (family μ).walk x k = x ↔ x.1.val + 1 ∣ k := by
  have eq : (family μ).walk x k = walk familyL familyR k x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Matchings.walk, walk, ih]; rfl
  rw [eq, family_period]

private def copyCycle (c : Component μ) : Alternating.Cycle (family μ) where
  start := ⟨c.1, c.2, base _⟩
  half := c.1.val + 1
  pos := Nat.succ_pos _
  closes := (returns_iff _ _).mpr (Nat.dvd_refl _)
  first _ pos lt h := Nat.not_le_of_lt lt (Nat.le_of_dvd pos ((returns_iff _ _).mp h))

private theorem mem_copyCycle (c : Component μ) (x : Edge μ) :
    x ∈ (copyCycle c).wires ↔ c = component x :=
  (Alternating.Cycle.reachable_iff (copyCycle c).start_mem).symm.trans
    (family_reachable_iff (copyCycle c).start x)

private theorem family_decomposition (μ : Fin d → Nat) :
    Decomposition ((components μ).map copyCycle) where
  nodup := by
    rw [List.flatMap_map, List.Nodup, List.pairwise_flatMap]
    refine ⟨fun c _ => (copyCycle c).nodup, (components_nodup μ).imp ?_⟩
    intro a b ne x hx y hy eq
    subst y
    exact ne (((mem_copyCycle a x).mp hx).trans ((mem_copyCycle b x).mp hy).symm)
  cover x := by
    rw [List.flatMap_map, List.mem_flatMap]
    exact ⟨component x, components_mem _, (mem_copyCycle _ _).mpr rfl⟩

private theorem family_parts {p : List Nat} (bounds : ∀ k ∈ p, 0 < k ∧ k ≤ d) :
    (parts ((components (multiplicity d p)).map copyCycle)).Perm p := by
  rw [parts, List.map_map]
  exact components_perm bounds

end Family

private theorem signature_bounds (w : Raw n) :
    ∀ k ∈ signature w, 0 < k ∧ k ≤ n :=
  let h := signature_partition w
  fun k hk => ⟨h.2.2 k hk, h.le_total hk⟩

/-- A change of wire coordinates preserving each named matching. -/
theorem family_iso (w : Raw n) :
    ∃ e : Bij (Port n) (Edge (multiplicity n (signature w))),
      (∀ x, e ((matchings w).L x) = familyL (e x)) ∧
      (∀ x, e ((matchings w).R x) = familyR (e x)) := by
  have a := decompose_spec (matchings w) (ports n) ports_cover
  have b := family_decomposition (multiplicity n (signature w))
  have perm := (signature_perm a).symm.trans (family_parts (signature_bounds w)).symm
  obtain ⟨f, h⟩ := iso_of_parts_perm a b perm
  let e : Bij (Port n) (Edge (multiplicity n (signature w))) :=
    ⟨f, fun y => Classical.choose (h.surj y),
      fun x => h.inj (Classical.choose_spec (h.surj (f x))),
      fun y => Classical.choose_spec (h.surj y)⟩
  exact ⟨e, h.left, h.right⟩

/-! ## The full stabiliser and its sign -/

theorem stabiliser_order (w : Raw n) :
    Size (Stabiliser w) (Partitions.stabilizerOrder (signature w)) := by
  obtain ⟨e, hl, hr⟩ := family_iso w
  apply Size.via (stabiliserBij w)
  apply Size.via (CycleSymmetry.autoBij e hl hr)
  exact CycleSymmetry.parts_order_eq Partitions.factorial rfl (fun _ => rfl)
    (Partitions.stabilizerOrder_ofFn (signature_partition w))

theorem survives_iff (w : Raw n) :
    Partitions.survives (signature w) = true ↔
      ¬ ∃ p : Stabiliser w, negative p.val.1.toBij = true := by
  obtain ⟨e, hl, hr⟩ := family_iso w
  have odd := (odd_stabiliser_iff w).trans
    (CycleSymmetry.transported_odd_iff (CycleSymmetry.portPairs n) e hl hr)
  rw [odd, ← CycleSymmetry.family_odd_iff, not_exists]
  exact (CycleSymmetry.parts_survive_iff (signature_bounds w)).trans
    (forall_congr' fun _ => Bool.eq_false_iff)

/-- Classification, connectivity, order and the sign test for the same wiring. -/
theorem paired_blocks_exact (w : Raw n) :
    Partitions.IsPartition n (signature w) ∧
    (∀ v, signature w = signature v ↔ Equivalent w v) ∧
    ((matchings w).Connected ↔ Partitions.connected (signature w) = true) ∧
    Size (Stabiliser w) (Partitions.stabilizerOrder (signature w)) ∧
    (Partitions.survives (signature w) = true ↔
      ¬ ∃ p : Stabiliser w, negative p.val.1.toBij = true) :=
  ⟨signature_partition w, signature_eq_iff w, connected_iff w, stabiliser_order w,
    survives_iff w⟩

/-! ## Counting classes by properties of their representatives -/

/-- Every move fixing any representative has positive sign. -/
def Survives (q : Classes n) : Prop :=
  ∀ w : Raw n, Quot.mk Equivalent w = q →
    ¬ ∃ p : Stabiliser w, negative p.val.1.toBij = true

/-- Every representative is connected under the two matching steps. -/
def Connected (q : Classes n) : Prop :=
  ∀ w : Raw n, Quot.mk Equivalent w = q → (matchings w).Connected

private theorem class_test {P : Raw n → Prop} (test : List Nat → Bool)
    (spec : ∀ w, P w ↔ test (signature w) = true) (q : Classes n) :
    (∀ w, Quot.mk Equivalent w = q → P w) ↔ test (classSignature q) = true := by
  constructor
  · intro h
    obtain ⟨w, rfl⟩ := Quot.exists_rep q
    exact (spec w).mp (h w rfl)
  · rintro h w rfl
    exact (spec w).mpr h

theorem class_survives_iff (q : Classes n) :
    Survives q ↔ Partitions.survives (classSignature q) = true :=
  class_test Partitions.survives (fun w => (survives_iff w).symm) q

theorem class_connected_iff (q : Classes n) :
    Connected q ↔ Partitions.connected (classSignature q) = true :=
  class_test Partitions.connected connected_iff q

/-- A connected class survives exactly when its single part is even. -/
theorem connected_survives_iff {q : Classes n} (h : Connected q) :
    Survives q ↔ n % 2 = 0 := by
  have mem := (classSignature_range n _).mp ⟨q, rfl⟩
  have eq := (Partitions.mem_connected.mp
    (List.mem_filter.mpr ⟨mem, (class_connected_iff q).mp h⟩)).2
  rw [class_survives_iff, eq]
  simp [Partitions.survives]

theorem survivors_size (n : Nat) :
    Size { q : Classes n // Survives q }
      ((Partitions.partitions n).filter Partitions.survives).length := by
  simpa only [class_survives_iff] using filtered_size n Partitions.survives

theorem connected_survivors_size (n : Nat) :
    Size { q : Classes n // Connected q ∧ Survives q }
      (((Partitions.partitions n).filter Partitions.survives).filter
        Partitions.connected).length := by
  simpa only [class_connected_iff, class_survives_iff, List.filter_filter, Bool.and_eq_true]
    using filtered_size n (fun p => Partitions.connected p && Partitions.survives p)

theorem survivors_even (m : Nat) :
    Size { q : Classes (2 * m) // Survives q } (Partitions.partitions m).length :=
  Partitions.count_surviving m ▸ survivors_size (2 * m)

theorem survivors_ten : Size { q : Classes 10 // Survives q } 7 :=
  Partitions.count_partitions_five ▸ survivors_even 5

theorem connected_classes_ten : Size { q : Classes 10 // Connected q } 1 := by
  simpa only [class_connected_iff] using Wiring.connected_ten

theorem connected_survivors_ten :
    Size { q : Classes 10 // Connected q ∧ Survives q } 1 :=
  Partitions.count_connected_surviving_ten ▸ connected_survivors_size 10

/-! ## Small stabilisers of actual wirings -/

namespace Examples

open Wiring.Examples

theorem empty :
    Size (Stabiliser (Bij.refl (Port 0))) 1 ∧
      ¬ ∃ p : Stabiliser (Bij.refl (Port 0)), negative p.val.1.toBij = true := by
  have h := stabiliser_order (Bij.refl (Port 0))
  rw [identity_signature] at h
  rw [← survives_iff, identity_signature]
  exact ⟨h, rfl⟩

theorem two_doubles :
    Size (Stabiliser (Bij.refl (Port 2))) 8 ∧
      ∃ p : Stabiliser (Bij.refl (Port 2)), negative p.val.1.toBij = true := by
  have h := stabiliser_order (Bij.refl (Port 2))
  rw [identity_signature] at h
  exact ⟨h, identity_odd 0⟩

theorem square_survives :
    Size (Stabiliser square) 4 ∧
      ¬ ∃ p : Stabiliser square, negative p.val.1.toBij = true := by
  have h := stabiliser_order square
  rw [square_signature] at h
  rw [← survives_iff, square_signature]
  exact ⟨h, rfl⟩

end Examples

end Canon.Paired
