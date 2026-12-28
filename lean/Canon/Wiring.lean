import Canon.Alternating
import Canon.CycleSymmetry
import Canon.Partitions

/-!
# Paired-port wirings

Both boundaries use the same coordinates, but they are distinguished. A wire
is named by its left endpoint. Projection to the left permutation recovers
every transport between two wirings, including its sign and its right action.
-/

namespace Canon.Wiring

open Alternating
open CycleSymmetry (Auto Bij Port Size left xorFin)

variable {n : Nat}

/-- All bijections from left to right, with no pair constraint. -/
abbrev Raw (n : Nat) := Bij (Port n) (Port n)

/-- An automorphism of one matching. Both fields express the same constraint. -/
abbrev Boundary (n : Nat) := Auto (left (k := n)) left

private theorem flip_flip (x : Port n) : left (left x) = x :=
  Prod.ext rfl (Bool.not_not x.2)

private theorem flip_ne (x : Port n) : left x ≠ x :=
  fun e => (Bool.not_eq_self x.2).mp (congrArg Prod.snd e)

/-- Pull the right matching back across the wiring. -/
def matchings (w : Raw n) : Matchings (Port n) where
  L := left
  R x := w.inv (left (w x))
  LL := flip_flip
  RR x := by rw [w.right, flip_flip, w.left]
  L_ne := flip_ne
  R_ne x e := flip_ne (w x) ((w.right _).symm.trans (congrArg w.toFun e))

/-- Push both endpoints forward. At the new left position we read the
old position using the inverse of the left permutation. -/
def act (w : Raw n) (a b : Boundary n) : Raw n :=
  (a.toBij.symm.trans w).trans b.toBij

theorem act_eq_iff (w v : Raw n) (a b : Boundary n) :
    act w a b = v ↔ ∀ x, v (a x) = b (w x) := by
  constructor
  · rintro rfl x
    change b (w (a.inv (a x))) = _
    rw [a.left]
  · intro h
    apply Bij.ext
    intro x
    change b (w (a.inv x)) = v x
    rw [← h, a.right]

def Equivalent (w v : Raw n) : Prop := ∃ a b, act w a b = v

/-- On pair-preserving maps, count left-pair reversals modulo two.
The value true means negative. -/
def negative (a : Raw n) : Bool := xorFin fun i => (a (i, false)).2

/-- The left map of a wiring transport preserves both named matchings. -/
theorem iso_of_act {w v : Raw n} {a b : Boundary n} (h : act w a b = v) :
    IsIso (matchings w) (matchings v) a.toFun := by
  have square := (act_eq_iff w v a b).mp h
  refine ⟨⟨a.mapL, ?_⟩, fun _ _ => a.toBij.inj, fun y => ⟨a.inv y, a.right y⟩⟩
  intro x
  apply v.inj
  change v (a (w.inv (left (w x)))) = v (v.inv (left (v (a x))))
  rw [square, w.right, b.mapL, v.right, square]

/-- The only possible right permutation once the left map is given. -/
def liftRight (w v : Raw n) (a : Raw n) : Raw n := (w.symm.trans a).trans v

theorem right_unique {w v : Raw n} {a b : Boundary n} (h : act w a b = v) :
    b.toBij = liftRight w v a.toBij := by
  apply Bij.ext
  intro y
  change b y = v (a (w.inv y))
  rw [(act_eq_iff w v a b).mp h, w.right]

theorem liftRight_commutes {w v a : Raw n}
    (h : IsIso (matchings w) (matchings v) a.toFun) (y : Port n) :
    liftRight w v a (left y) = left (liftRight w v a y) := by
  have e := h.right (w.inv y)
  change a (w.inv (left (w (w.inv y)))) = v.inv (left (v (a (w.inv y)))) at e
  change v (a (w.inv (left y))) = left (v (a (w.inv y)))
  rw [w.right] at e
  rw [e, v.right]

theorem act_of_iso {w v a : Raw n} (h : IsIso (matchings w) (matchings v) a.toFun) :
    act w ⟨a, h.left, h.left⟩
      ⟨liftRight w v a, liftRight_commutes h, liftRight_commutes h⟩ = v := by
  apply (act_eq_iff ..).mpr
  intro x
  change v (a x) = v (a (w.inv (w x)))
  rw [w.left]

/-- A function specified by injectivity and surjectivity can also be used
as an explicit bijection. Only the existence proofs need this choice. -/
private noncomputable def pack {α β : Type} (f : α → β)
    (inj : Function.Injective f) (surj : Function.Surjective f) : Bij α β where
  toFun := f
  inv y := Classical.choose (surj y)
  left x := inj (Classical.choose_spec (surj (f x)))
  right y := Classical.choose_spec (surj y)

/-- Every matching isomorphism lifts with exactly the specified left map. -/
theorem isIso_iff (w v : Raw n) (f : Port n → Port n) :
    IsIso (matchings w) (matchings v) f ↔
      ∃ a b : Boundary n, act w a b = v ∧ a.toFun = f := by
  constructor
  · intro h
    let a := pack f h.inj h.surj
    exact ⟨_, _, act_of_iso (a := a) h, rfl⟩
  · rintro ⟨a, b, h, rfl⟩
    exact iso_of_act h

theorem equivalent_iff (w v : Raw n) :
    Equivalent w v ↔ Isomorphic (matchings w) (matchings v) := by
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨_, iso_of_act h⟩
  · rintro ⟨f, h⟩
    obtain ⟨a, b, he, _⟩ := (isIso_iff w v f).mp h
    exact ⟨a, b, he⟩

theorem signed_iff (w v : Raw n) (s : Bool) :
    (∃ a b : Boundary n, act w a b = v ∧ negative a.toBij = s) ↔
    ∃ f, IsIso (matchings w) (matchings v) f ∧ xorFin (fun i => (f (i, false)).2) = s := by
  constructor
  · rintro ⟨a, b, h, sign⟩
    exact ⟨_, iso_of_act h, sign⟩
  · rintro ⟨f, h, sign⟩
    obtain ⟨a, b, he, rfl⟩ := (isIso_iff w v f).mp h
    exact ⟨a, b, he, sign⟩

/-- The actual pairs of permutations fixing a wiring. -/
abbrev Stabiliser (w : Raw n) := { p : Boundary n × Boundary n // act w p.1 p.2 = w }

abbrev Automorphisms (w : Raw n) := Auto (matchings w).L (matchings w).R

/-- Projection and unique lift are inverse, including for the empty wiring. -/
def stabiliserBij (w : Raw n) : Bij (Stabiliser w) (Automorphisms w) where
  toFun p := ⟨p.val.1.toBij, p.val.1.mapL, (iso_of_act p.property).right⟩
  inv g :=
    have h : IsIso (matchings w) (matchings w) g.toFun :=
      ⟨⟨g.mapL, g.mapR⟩, fun _ _ => g.toBij.inj, fun y => ⟨g.inv y, g.right y⟩⟩
    ⟨(_, _), act_of_iso (a := g.toBij) h⟩
  left p := by
    apply Subtype.ext
    refine Prod.ext rfl (Auto.ext ?_)
    intro y
    exact congrArg (fun b : Raw n => b y) (right_unique p.property).symm
  right _ := rfl

theorem stabiliser_sign (w : Raw n) (p : Stabiliser w) :
    negative (stabiliserBij w p).toBij = negative p.val.1.toBij := rfl

/-- Compare any two decompositions, retaining multiplicities. -/
theorem equivalent_iff_parts {w v : Raw n} {cs : List (Cycle (matchings w))}
    {ds : List (Cycle (matchings v))} (hc : Decomposition cs) (hd : Decomposition ds) :
    Equivalent w v ↔ (parts cs).Perm (parts ds) :=
  (equivalent_iff w v).trans (isomorphic_iff hc hd)

/-! ## Fixed pair systems suffice -/

/-- Enumerate both Boolean slots of every pair. -/
def ports (n : Nat) : List (Port n) :=
  (List.finRange n).map (fun i => (i, false)) ++ (List.finRange n).map (fun i => (i, true))

theorem ports_length (n : Nat) : (ports n).length = 2 * n := by
  simp [ports, Nat.two_mul]

theorem ports_cover (x : Port n) : x ∈ ports n := by
  obtain ⟨i, b⟩ := x
  cases b <;> simp [ports, List.mem_finRange]

theorem ports_nodup (n : Nat) : (ports n).Nodup := by
  rw [ports, List.nodup_append]
  refine ⟨(List.nodup_finRange n).map _ (fun _ _ h e => h (congrArg Prod.fst e)),
    (List.nodup_finRange n).map _ (fun _ _ h e => h (congrArg Prod.fst e)), ?_⟩
  intro x hx y hy
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
  exact fun e => Bool.false_ne_true (congrArg Prod.snd e)

variable {α : Type}

/-- If both colours coincide, every two-step walk returns immediately. -/
private theorem repeated_parts {P : Matchings α} (same : ∀ x, P.R x = P.L x)
    {xs : List α} (distinct : xs.Nodup) (all : ∀ x, x ∈ xs) (len : xs.length = 2 * n)
    {cs : List (Cycle P)} (d : Decomposition cs) : parts cs = List.replicate n 1 := by
  have one (k) (hk : k ∈ parts cs) : k = 1 := by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hk
    have h : P.walk c.start 1 = c.start := (same _).trans (P.LL c.start)
    exact Nat.le_antisymm (Nat.le_of_not_gt fun lt => c.first 1 (by decide) lt h) c.pos
  have e := List.eq_replicate_iff.mpr ⟨rfl, one⟩
  have size := d.size distinct all
  rw [e, List.sum_replicate_nat, Nat.mul_one] at size
  exact List.eq_replicate_iff.mpr ⟨by omega, one⟩

/-- Label a single fixed-point-free involution by standard unordered pairs. -/
theorem label_pairs (F : α → α) (sq : ∀ x, F (F x) = x) (ne : ∀ x, F x ≠ x)
    {xs : List α} (distinct : xs.Nodup) (all : ∀ x, x ∈ xs) (len : xs.length = 2 * n) :
    ∃ a : Bij α (Port n), ∀ x, a (F x) = left (a x) := by
  classical
  let P : Matchings α := ⟨F, F, sq, sq, ne, ne⟩
  let Q : Matchings (Port n) := ⟨left, left, flip_flip, flip_flip, flip_ne, flip_ne⟩
  have d := decompose_spec P xs all
  have e := decompose_spec Q (ports n) ports_cover
  have p := repeated_parts (fun _ => rfl) distinct all len d
  have q := repeated_parts (fun _ => rfl) (ports_nodup n) ports_cover (ports_length n) e
  obtain ⟨f, h⟩ := iso_of_parts_perm d e (List.Perm.of_eq (p.trans q.symm))
  exact ⟨pack f h.inj h.surj, h.left⟩

/-- Label the two incidences independently, then join the two labels of
each wire. This works on any finite wire set with exactly 2n elements. -/
theorem realise (P : Matchings α) {xs : List α} (distinct : xs.Nodup)
    (all : ∀ x, x ∈ xs) (len : xs.length = 2 * n) :
    ∃ w : Raw n, Isomorphic P (matchings w) := by
  obtain ⟨a, ha⟩ := label_pairs P.L P.LL P.L_ne distinct all len
  obtain ⟨b, hb⟩ := label_pairs P.R P.RR P.R_ne distinct all len
  refine ⟨a.symm.trans b, a.toFun, ⟨ha, ?_⟩,
    fun _ _ => a.inj, fun y => ⟨a.inv y, a.right y⟩⟩
  intro x
  change a (P.R x) = a (b.inv (left (b (a.inv (a x)))))
  rw [a.left, ← hb, b.left]

/-! ## Exact range of the computable signature -/

/-- Nonincreasing half-lengths, as in the partition enumeration. -/
def signature (w : Raw n) : List Nat :=
  (profile (matchings w) (ports n) ports_cover).reverse

theorem signature_perm {w : Raw n} {cs : List (Cycle (matchings w))} (d : Decomposition cs) :
    (signature w).Perm (parts cs) :=
  (List.reverse_perm _).trans (d.profile_perm _ ports_cover)

theorem signature_eq_iff (w v : Raw n) : signature w = signature v ↔ Equivalent w v := by
  rw [signature, signature, List.reverse_inj, profile_eq_iff, equivalent_iff]

theorem signature_range (n : Nat) (p : List Nat) :
    (∃ w : Raw n, signature w = p) ↔ p ∈ Partitions.partitions n := by
  rw [Partitions.mem_partitions]
  have range := profile_range (ports n) (ports_nodup n) ports_cover p.reverse
  rw [List.pairwise_reverse, ports_length, List.sum_reverse] at range
  constructor
  · rintro ⟨w, h⟩
    obtain ⟨order, pos, len⟩ := range.mp ⟨matchings w, List.reverse_eq_iff.mp h⟩
    exact ⟨by omega, order, fun k hk => pos k (List.mem_reverse.mpr hk)⟩
  · rintro ⟨sum, order, pos⟩
    obtain ⟨P, hp⟩ := range.mpr
      ⟨order, fun k hk => pos k (List.mem_reverse.mp hk), by rw [sum]⟩
    obtain ⟨w, hw⟩ := realise P (ports_nodup n) ports_cover (ports_length n)
    have e := (profile_eq_iff _ _ _ _ ports_cover ports_cover).mpr hw
    exact ⟨w, List.reverse_eq_iff.mpr (e.symm.trans hp)⟩

theorem signature_partition (w : Raw n) : Partitions.IsPartition n (signature w) :=
  Partitions.mem_partitions.mp ((signature_range n _).mp ⟨w, rfl⟩)

theorem connected_iff (w : Raw n) :
    (matchings w).Connected ↔ Partitions.connected (signature w) = true := by
  rw [Partitions.connected_iff, signature, List.length_reverse, connected_iff_profile_length]

/-! ## Counting the actual double cosets -/

theorem equivalence (n : Nat) : Equivalence (Equivalent (n := n)) where
  refl w := (signature_eq_iff w w).mp rfl
  symm h := (signature_eq_iff _ _).mp ((signature_eq_iff _ _).mpr h).symm
  trans h g := (signature_eq_iff _ _).mp
    (((signature_eq_iff _ _).mpr h).trans ((signature_eq_iff _ _).mpr g))

abbrev Classes (n : Nat) := Quot (Equivalent (n := n))

def classSignature : Classes n → List Nat :=
  Quot.lift signature fun w v h => (signature_eq_iff w v).mpr h

theorem classSignature_injective : Function.Injective (classSignature (n := n)) := by
  intro u v
  induction u using Quot.ind with
  | mk w =>
    induction v using Quot.ind with
    | mk x => exact fun e => Quot.sound ((signature_eq_iff w x).mp e)

theorem classSignature_range (n : Nat) (p : List Nat) :
    (∃ q : Classes n, classSignature q = p) ↔ p ∈ Partitions.partitions n := by
  rw [← signature_range]
  constructor
  · rintro ⟨q, h⟩
    induction q using Quot.ind with
    | mk w => exact ⟨w, h⟩
  · rintro ⟨w, h⟩
    exact ⟨Quot.mk _ w, h⟩

/-- An injective invariant with a duplicate-free list as its exact image
numbers its domain by the indices in that list. -/
private theorem count_image {β : Type} (f : α → β) (inj : Function.Injective f)
    {xs : List β} (distinct : xs.Nodup) (image : ∀ b, (∃ a, f a = b) ↔ b ∈ xs) :
    Size α xs.length := by
  have indexed (i : Fin xs.length) := (image _).mpr (xs.get_mem i)
  let g := fun i => Classical.choose (indexed i)
  have spec (i : Fin xs.length) : f (g i) = xs.get i := Classical.choose_spec (indexed i)
  have gi : Function.Injective g := by
    intro i j h
    apply Fin.ext
    apply (distinct.getElem_inj (hi := i.isLt) (hj := j.isLt)).mp
    exact (spec i).symm.trans ((congrArg f h).trans (spec j))
  have gs : Function.Surjective g := by
    intro a
    obtain ⟨i, e⟩ := List.mem_iff_get.mp ((image _).mp ⟨a, rfl⟩)
    exact ⟨i, inj ((spec i).trans e)⟩
  exact ⟨(pack g gi gs).symm⟩

theorem classes_size (n : Nat) : Size (Classes n) (Partitions.partitions n).length :=
  count_image classSignature classSignature_injective (Partitions.partitions_nodup n)
    (classSignature_range n)

/-- Any predicate on signatures can be counted on the quotient by filtering once. -/
theorem filtered_size (n : Nat) (test : List Nat → Bool) :
    Size { q : Classes n // test (classSignature q) = true }
      ((Partitions.partitions n).filter test).length := by
  apply count_image (fun q => classSignature q.val)
    (fun _ _ h => Subtype.ext (classSignature_injective h))
    (List.Pairwise.filter test (Partitions.partitions_nodup n))
  intro p
  rw [List.mem_filter, ← classSignature_range]
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨⟨q.val, rfl⟩, q.property⟩
  · rintro ⟨⟨q, rfl⟩, h⟩
    exact ⟨⟨q, h⟩, rfl⟩

theorem classes_ten : Size (Classes 10) 42 :=
  Partitions.count_partitions_ten ▸ classes_size 10

theorem connected_ten :
    Size { q : Classes 10 // Partitions.connected (classSignature q) = true } 1 :=
  Partitions.count_connected_ten ▸ filtered_size 10 Partitions.connected

/-! ## The boundary action and left character -/

theorem act_one (w : Raw n) : act w (Auto.one left left) (Auto.one left left) = w := rfl

theorem act_mul (w : Raw n) (a b c d : Boundary n) :
    act (act w a b) c d = act w (a.mul c) (b.mul d) := rfl

/-- The reversal bit for each source pair. -/
def flips (a : Boundary n) (i : Fin n) : Bool := (a (i, false)).2

theorem boundary_apply (a : Boundary n) (i : Fin n) (b : Bool) :
    a (i, b) = ((a (i, false)).1, flips a i ^^ b) := by
  cases b
  · rw [Bool.xor_false]
    rfl
  · rw [Bool.xor_true]
    exact a.mapL (i, false)

private theorem pair_index (a : Boundary n) (x : Port n) :
    (a (x.1, false)).1 = (a x).1 := by
  exact (congrArg Prod.fst (boundary_apply a x.1 x.2)).symm

/-- Whole pairs move by a permutation independently of the reversal bits. -/
def pairPerm (a : Boundary n) : Bij (Fin n) (Fin n) where
  toFun i := (a (i, false)).1
  inv i := (a.inv (i, false)).1
  left i := (pair_index a.symm (a (i, false))).trans (congrArg Prod.fst (a.left _))
  right i := (pair_index a (a.inv (i, false))).trans (congrArg Prod.fst (a.right _))

def relabel (s : Fin n → Bool) (p : Bij (Fin n) (Fin n)) : Boundary n where
  toFun x := (p x.1, s x.1 ^^ x.2)
  inv y := (p.inv y.1, s (p.inv y.1) ^^ y.2)
  left x := by simp [p.left]
  right y := by simp [p.right]
  mapL x := Prod.ext rfl (Bool.xor_not _ _)
  mapR x := Prod.ext rfl (Bool.xor_not _ _)

def boundaryBij (n : Nat) :
    Bij (Boundary n) ((Fin n → Bool) × Bij (Fin n) (Fin n)) where
  toFun a := (flips a, pairPerm a)
  inv p := relabel p.1 p.2
  left a := Auto.ext fun x => (boundary_apply a x.1 x.2).symm
  right _ := Prod.ext (funext fun _ => Bool.xor_false _) (Bij.ext fun _ => rfl)

theorem negative_mul (a b : Boundary n) :
    negative (a.mul b).toBij = (negative a.toBij ^^ negative b.toBij) := by
  have e : flips (a.mul b) = fun i => flips a i ^^ flips b (pairPerm a i) := by
    funext i
    change (b (a (i, false))).2 = _
    rw [Bool.xor_comm]
    exact congrArg Prod.snd (boundary_apply b _ _)
  change xorFin (flips (a.mul b)) = (xorFin (flips a) ^^ xorFin (flips b))
  rw [e, CycleSymmetry.xorFin_xor, CycleSymmetry.xorFin_perm]

theorem negative_relabel (s : Fin n → Bool) (p : Bij (Fin n) (Fin n)) :
    negative (relabel s p).toBij = xorFin s := by
  simp [negative, relabel]

theorem whole_pairs_positive (p : Bij (Fin n) (Fin n)) :
    negative (relabel (fun _ => false) p).toBij = false := by
  rw [negative_relabel, CycleSymmetry.xorFin_const]
  rfl

theorem single_flip_negative (i : Fin n) :
    negative (relabel (fun j => if j = i then true else false) (Bij.refl _)).toBij = true :=
  (negative_relabel _ _).trans (CycleSymmetry.xorFin_single i true)

/-- The pullback used to read positions has the same sign as the forward map. -/
theorem negative_symm (a : Boundary n) : negative a.symm.toBij = negative a.toBij := by
  have eq : a.mul a.symm = relabel (fun _ => false) (Bij.refl _) := by
    apply Auto.ext
    intro x
    change a.inv (a x) = (x.1, false ^^ x.2)
    rw [a.left, Bool.false_xor]
  have h := negative_mul a a.symm
  rw [eq, whole_pairs_positive] at h
  exact (Bool.xor_left_inj (z := negative a.symm.toBij)).mp ((Bool.xor_self _).trans h)

theorem boundary_parity (a : Boundary n) {rank : Port n → Nat}
    (hr : Function.Injective rank) {xs : List (Port n)}
    (distinct : xs.Nodup) (all : ∀ x, x ∈ xs) :
    CycleSymmetry.edgeParity rank xs a.toBij = negative a.toBij := by
  let P := CycleSymmetry.portPairs n
  have perm := (List.perm_ext_iff_of_nodup distinct P.nodup).mpr
    (fun x => iff_of_true (all x) (P.cover x))
  rw [CycleSymmetry.edgeParity_perm hr perm, P.parity hr a.toBij a.mapL]
  exact CycleSymmetry.port_negative _

theorem odd_stabiliser_iff (w : Raw n) :
    (∃ p : Stabiliser w, negative p.val.1.toBij = true) ↔
      ∃ g : Automorphisms w, (CycleSymmetry.portPairs n).negative g.toBij = true := by
  constructor
  · rintro ⟨p, h⟩
    exact ⟨stabiliserBij w p, (CycleSymmetry.port_negative _).trans h⟩
  · rintro ⟨g, h⟩
    refine ⟨(stabiliserBij w).inv g, ?_⟩
    rw [← stabiliser_sign, Bij.right]
    exact (CycleSymmetry.port_negative _).symm.trans h

/-! ## Sizes before taking the quotient -/

private theorem factorial_eq : Partitions.factorial = CycleSymmetry.factorial :=
  Partitions.factorial_unique _ rfl (fun _ => rfl)

theorem boundary_order (n : Nat) : Size (Boundary n) (Partitions.boundaryOrder n) := by
  rw [Partitions.boundaryOrder, factorial_eq]
  exact Size.via (boundaryBij n)
    (Size.prod (Size.power Size.bool n) (CycleSymmetry.permutation_order n))

theorem acting_order (n : Nat) :
    Size (Boundary n × Boundary n) (Partitions.boundaryOrder n ^ 2) := by
  rw [Nat.pow_two]
  exact Size.prod (boundary_order n) (boundary_order n)

private def renamePerm {β : Type} (e : Bij α β) : Bij (Bij α α) (Bij β β) where
  toFun g := (e.symm.trans g).trans e
  inv h := (e.trans h).trans e.symm
  left g := by
    apply Bij.ext
    intro x
    change e.inv (e (g (e.inv (e x)))) = g x
    rw [e.left, e.left]
  right h := by
    apply Bij.ext
    intro y
    change e (e.inv (h (e (e.inv y)))) = h y
    rw [e.right, e.right]

theorem raw_order (n : Nat) : Size (Raw n) (Partitions.factorial (2 * n)) := by
  obtain ⟨e⟩ := Size.prod (Size.fin n) Size.bool
  rw [factorial_eq, Nat.mul_comm]
  exact Size.via (renamePerm e) (CycleSymmetry.permutation_order _)

/-- Twenty labelled ports on each side, modulo the two independent pair groups. -/
theorem twenty_ports :
    Size (Raw 10) (Partitions.factorial 20) ∧ Size (Classes 10) 42 :=
  ⟨raw_order 10, classes_ten⟩

/-! ## Empty input, parallel wires and a changed right incidence -/

/-- Each pair of the identity wiring is a separate double edge. -/
theorem identity_signature (n : Nat) :
    signature (Bij.refl (Port n)) = List.replicate n 1 := by
  have d := decompose_spec (matchings (Bij.refl (Port n))) (ports n) ports_cover
  have e := repeated_parts (fun _ => rfl) (ports_nodup n) ports_cover (ports_length n) d
  exact List.perm_replicate.mp ((signature_perm d).trans (List.Perm.of_eq e))

theorem zero_pairs :
    Size (Raw 0) 1 ∧ Size (Classes 0) 1 ∧ signature (Bij.refl (Port 0)) = [] ∧
      ¬ (matchings (Bij.refl (Port 0))).Connected := by
  have h := classes_size 0
  rw [Partitions.partitions_zero] at h
  refine ⟨raw_order 0, h, by decide +kernel, ?_⟩
  rw [connected_iff, identity_signature]
  decide +kernel

/-- Swap the two ports of one pair on both sides of the diagram of double edges. -/
theorem identity_odd (i : Fin n) :
    ∃ p : Stabiliser (Bij.refl (Port n)), negative p.val.1.toBij = true := by
  let a := relabel (fun j => if j = i then true else false) (Bij.refl _)
  have h := (act_eq_iff (Bij.refl _) (Bij.refl _) a a).mpr (fun _ => rfl)
  exact ⟨⟨(a, a), h⟩, single_flip_negative i⟩

namespace Examples

private def swapMiddle (x : Port 2) : Port 2 := (if x.2 then 1 else 0, x.1 == 1)

private theorem swap_twice (x : Port 2) : swapMiddle (swapMiddle x) = x := by
  have check : ∀ (i : Fin 2) (b : Bool), swapMiddle (swapMiddle (i, b)) = (i, b) := by
    decide +kernel
  exact check x.1 x.2

/-- In consecutive port order this is the array [0, 2, 1, 3]. -/
def square : Raw 2 := ⟨swapMiddle, swapMiddle, swap_twice, swap_twice⟩

theorem square_signature : signature square = [2] := by decide +kernel

/-- The modified array is a bijection but it joins two components. -/
theorem different_class : ¬ Equivalent (Bij.refl (Port 2)) square := by
  rw [← signature_eq_iff, identity_signature, square_signature]
  decide +kernel

end Examples

end Canon.Wiring
