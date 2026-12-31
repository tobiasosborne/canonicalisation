import Canon.Answer
import Canon.Combinatorics
import Canon.QEDGraphBridge

/-!
# Reusing a directed diagram answer for propagator placements

The canonical solver acts on lists of vertex images in written order.
We recover the full input group from the symmetries of the representative,
then keep precisely the elements preserving a set of typed internal edges.
The least transported marking is a second, independent part of the key.
-/

namespace Canon.QEDGraph.Mark

variable {g h k : Graph} {p q : Canonical} {s t u v : List Nat}
  {xs ys : List (List Nat)}

/-! ## All maps in input coordinates -/

private theorem at_compose (f : Iso s g h) (a : Iso t h k) (x : Nat) :
    port (compose s t) x = port t (port s x) :=
  port_compose f.perm (f.size ▸ a.perm) x

private theorem undo_left (f : Iso t g h) (a : Iso u g k) :
    compose t (compose (inverse t) u) = u := by
  refine list_eq (f.trans (f.symm.trans a)).length a.length fun x hx => ?_
  rw [at_compose f (f.symm.trans a), at_compose f.symm a, port_inverse_port f.perm hx]

private theorem undo_right (f : Iso t h k) (a : Iso u g k) :
    compose (compose u (inverse t)) t = u := by
  refine list_eq ((a.trans f.symm).trans f).length a.length fun x hx => ?_
  have lt : port u x < h.size := by rw [← f.size, a.size, port_lt a.perm]; exact hx
  obtain ⟨eq, _, back⟩ := port_inverse f.perm lt
  rw [at_compose (a.trans f.symm) f, at_compose a f.symm, eq, back]

private theorem cancel_left (f : Iso s g h) (a : Iso u h k) (b : Iso v h k)
    (eq : compose s u = compose s v) : u = v := by
  refine list_eq a.length b.length fun x hx => ?_
  obtain ⟨_, _, back⟩ := port_inverse f.perm (f.size ▸ hx)
  have := congrArg (fun w => port w (s.idxOf x)) eq
  rwa [at_compose f a, at_compose f b, back] at this

private theorem cancel_right (f : Iso t h k) (eq : compose u t = compose v t) : u = v :=
  (List.map_inj_right fun _ _ => port_inj f.perm).mp eq

/-- A list of vertex maps without omissions or repetitions. -/
structure Maps (xs : List (List Nat)) (g h : Graph) : Prop where
  distinct : xs.Nodup
  mem : ∀ s, s ∈ xs ↔ Iso s g h

theorem Maps.pre (m : Maps xs h k) (f : Iso t g h) :
    Maps (xs.map (compose t)) g k := by
  constructor
  · rw [List.Nodup, List.pairwise_map]
    exact m.distinct.imp_of_mem fun hu hv ne eq =>
      ne (cancel_left f ((m.mem _).mp hu) ((m.mem _).mp hv) eq)
  · intro s
    rw [List.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact f.trans ((m.mem u).mp hu)
    · intro a
      exact ⟨_, (m.mem _).mpr (f.symm.trans a), undo_left f a⟩

theorem Maps.post (m : Maps xs g h) (f : Iso t h k) :
    Maps (xs.map (compose · t)) g k := by
  constructor
  · rw [List.Nodup, List.pairwise_map]
    exact m.distinct.imp fun ne eq => ne (cancel_right f eq)
  · intro s
    rw [List.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ((m.mem _).mp hu).trans f
    · intro a
      exact ⟨_, (m.mem _).mpr (a.trans f.symm), undo_right f a⟩

theorem Maps.perm (a : Maps xs g h) (b : Maps ys g h) : xs.Perm ys :=
  (List.perm_ext_iff_of_nodup a.distinct b.distinct).mpr fun s => (a.mem s).trans (b.mem s).symm

private theorem automorphisms (d : Diagram g) : Maps (symmetries g) g g :=
  ⟨symmetries_nodup d, fun _ => mem_symmetries d⟩

/-- First the displayed map, then each symmetry of its target. -/
def transports (p : Canonical) := (symmetries p.graph).map (compose p.image)

/-- The adapter's conjugation t a t⁻¹, in written order. -/
def inputGroup (p : Canonical) := (transports p).map (compose · (inverse p.image))

theorem transports_exact (ok : canonicalise g = some p) : Maps (transports p) g p.graph :=
  (automorphisms ((transport ok).diagram (canonicalise_eq ok).1)).pre (transport ok)

theorem input_exact (ok : canonicalise g = some p) :
    Maps (inputGroup p) g g ∧ (inputGroup p).length = p.order := by
  have maps := (transports_exact ok).post (transport ok).symm
  have reindex := maps.perm (automorphisms (canonicalise_eq ok).1)
  exact ⟨maps, reindex.length_eq.trans (order_exact ok).2.1⟩

/-- The full input group precedes the displayed transport. -/
theorem coset (ok : canonicalise g = some p) :
    ((inputGroup p).map (compose · p.image)).Perm (transports p) :=
  (((input_exact ok).1.post (transport ok)).perm (transports_exact ok))

/-! The compact representation uses the image of canonical vertex zero.
The number is measured after returning to canonical coordinates. -/

def root (t s : List Nat) := port t (port s (port (inverse t) 0))

theorem root_injective (ok : canonicalise g = some p) (a : Iso u g g) (b : Iso v g g)
    (eq : root p.image u = root p.image v) : u = v := by
  have d := (canonicalise_eq ok).1
  have f := transport ok
  have bound : port (inverse p.image) 0 < g.size :=
    (port_lt (inverse_perm f.perm)).mpr d.connected.1
  exact a.rigid d d.toValid b bound (port_inj f.perm eq)

/-- Test membership in any selected input subgroup by searching its root list,
after first checking the candidate is a graph automorphism. -/
theorem root_iff (ok : canonicalise g = some p) (sub : xs ⊆ inputGroup p) (a : Iso s g g) :
    root p.image s ∈ xs.map (root p.image) ↔ s ∈ xs := by
  rw [List.mem_map]
  refine ⟨?_, fun h => ⟨s, h, rfl⟩⟩
  rintro ⟨u, hu, eq⟩
  exact root_injective ok (((input_exact ok).1.mem _).mp (sub hu)) a eq ▸ hu

theorem roots_exact (ok : canonicalise g = some p) :
    ((inputGroup p).map (root p.image)).Perm p.orbit := by
  have d := (canonicalise_eq ok).1
  have f := transport ok
  have b := f.diagram d
  have nd : ((inputGroup p).map (root p.image)).Nodup := by
    have m := (input_exact ok).1
    rw [List.Nodup, List.pairwise_map]
    exact m.distinct.imp_of_mem fun hu hv ne eq =>
      ne (root_injective ok ((m.mem _).mp hu) ((m.mem _).mp hv) eq)
  have changeFrame : (inputGroup p).map (root p.image) =
      (symmetries p.graph).map (fun a => port a 0) := by
    rw [inputGroup, transports, List.map_map, List.map_map]
    refine List.map_congr_left fun s hs => ?_
    have a := (mem_symmetries b).mp hs
    obtain ⟨eq, _, back⟩ := port_inverse f.perm d.connected.1
    simp only [Function.comp_apply, root]
    rw [← at_compose ((f.trans a).trans f.symm) f, undo_right f (f.trans a),
      at_compose f a, eq, back]
  obtain ⟨ordered, _, mem⟩ := orbit_exact ok
  refine (List.perm_ext_iff_of_nodup nd (ordered.imp Nat.ne_of_lt)).mpr fun w => ?_
  rw [changeFrame, List.mem_map, mem]
  simp only [mem_symmetries b]

/-! ## Internal propagators and their setwise action

The undirected pairs used by the bridge test forget the species and the
arrow. Keep both here, including when several edges share endpoints. -/

inductive Edge
  | fermion (src dst : Nat)
  | photon (left right : Nat)
  deriving DecidableEq, Repr

open Edge

def Internal (g : Graph) : Edge → Prop
  | .fermion a b => a < g.size ∧ b < g.size ∧ g.succ a = b
  | .photon a b => a < b ∧ b < g.size ∧ g.mate a = b

instance (g : Graph) (e : Edge) : Decidable (Internal g e) := by
  cases e <;> unfold Internal <;> infer_instance

abbrev Marking (g : Graph) (m : List Edge) := m.Nodup ∧ ∀ e ∈ m, Internal g e

def push (s : List Nat) : Edge → Edge
  | .fermion a b => .fermion (port s a) (port s b)
  | .photon a b => .photon (min (port s a) (port s b)) (max (port s a) (port s b))

def move (m : List Edge) (s : List Nat) := m.map (push s)

variable {e : Edge} {m n l : List Edge}

theorem internal_push (d : Valid g) (f : Iso s g h) (a : Internal g e) :
    Internal h (push s e) := by
  have lt (x : Nat) : port s x < h.size ↔ x < g.size := by rw [f.size, port_lt f.perm]
  cases e with
  | fermion x y =>
    obtain ⟨hx, hy, hx'⟩ := a
    exact ⟨(lt _).mpr hx, (lt _).mpr hy, (f.next x hx).trans (congrArg _ hx')⟩
  | photon x y =>
    obtain ⟨xy, hy, mate⟩ := a
    have hx := Nat.lt_trans xy hy
    have back : g.mate y = x := by
      have := (d.paired x hx (mate ▸ hy)).2
      rwa [mate] at this
    have ne : port s x ≠ port s y := fun eq => Nat.ne_of_lt xy (port_inj f.perm eq)
    simp only [push, Internal]
    rcases Nat.lt_or_gt_of_ne ne with a | b
    · rw [Nat.min_eq_left (Nat.le_of_lt a), Nat.max_eq_right (Nat.le_of_lt a), f.photon x hx, mate]
      exact ⟨a, (lt _).mpr hy, rfl⟩
    · rw [Nat.min_eq_right (Nat.le_of_lt b), Nat.max_eq_left (Nat.le_of_lt b), f.photon y hy, back]
      exact ⟨b, (lt _).mpr hx, rfl⟩

theorem push_compose (f : Iso s g h) (a : Iso t h k) (e : Edge) :
    push (compose s t) e = push t (push s e) := by
  cases e with
  | fermion => simp only [push, at_compose f a]
  | photon x y =>
    simp only [push, at_compose f a]
    rcases Nat.le_total (port s x) (port s y) with le | le
    · rw [Nat.min_eq_left le, Nat.max_eq_right le]
    · rw [Nat.min_eq_right le, Nat.max_eq_left le, Nat.min_comm, Nat.max_comm]

theorem move_compose (f : Iso s g h) (a : Iso t h k) (m : List Edge) :
    move m (compose s t) = move (move m s) t := by
  rw [move, move, move, List.map_map]
  exact List.map_congr_left fun e _ => push_compose f a e

theorem push_back (f : Iso s g h) (a : Internal g e) :
    push (inverse s) (push s e) = e := by
  cases e with
  | fermion x y =>
    obtain ⟨hx, hy, _⟩ := a
    rw [← push_compose f f.symm, push, at_compose f f.symm, at_compose f f.symm,
      port_inverse_port f.perm hx, port_inverse_port f.perm hy]
  | photon x y =>
    obtain ⟨xy, hy, _⟩ := a
    rw [← push_compose f f.symm, push, at_compose f f.symm, at_compose f f.symm,
      port_inverse_port f.perm (Nat.lt_trans xy hy), port_inverse_port f.perm hy,
      Nat.min_eq_left (Nat.le_of_lt xy), Nat.max_eq_right (Nat.le_of_lt xy)]

theorem move_back (f : Iso s g h) (a : Marking g m) :
    move (move m s) (inverse s) = m := by
  rw [move, move, List.map_map]
  exact (List.map_congr_left (g := id) fun e he => push_back f (a.2 e he)).trans (List.map_id _)

theorem marking_move (d : Valid g) (f : Iso s g h) (a : Marking g m) :
    Marking h (move m s) := by
  constructor
  · rw [move, List.Nodup, List.pairwise_map]
    refine a.1.imp_of_mem fun {e e'} he he' ne eq => ne ?_
    rw [← push_back f (a.2 e he), eq, push_back f (a.2 e' he')]
  · intro b hb
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
    exact internal_push d f (a.2 e he)

/-! An edge set compares by sorting in the derived Rust order, with
fermions before photons and lexicographic endpoints within each species. -/

def Edge.code : Edge → List Nat
  | .fermion a b => [0, a, b]
  | .photon a b => [1, a, b]

private theorem code_injective (e f : Edge) : e.code = f.code → e = f := by
  cases e <;> cases f <;> simp [Edge.code]

def sorted (m : List Edge) := m.mergeSort (fun a b => decide (a.code ≤ b.code))

private theorem sorted_perm (m : List Edge) : (sorted m).Perm m := List.mergeSort_perm ..

private theorem in_order (m : List Edge) :
    (sorted m).Pairwise (fun a b => a.code ≤ b.code) := by
  refine (List.pairwise_mergeSort (le := fun (a b : Edge) => decide (a.code ≤ b.code))
    ?_ ?_ m).imp of_decide_eq_true
  · intro a b c ab bc
    exact decide_eq_true (List.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc))
  · intro a b
    simpa using List.le_total a.code b.code

theorem sorted_eq : sorted m = sorted n ↔ m.Perm n := by
  constructor
  · intro eq
    exact (sorted_perm m).symm.trans (eq ▸ sorted_perm n)
  · intro eq
    exact List.Perm.eq_of_pairwise (fun a b _ _ h k => code_injective a b (List.le_antisymm h k))
      (in_order m) (in_order n) ((sorted_perm m).trans (eq.trans (sorted_perm n).symm))

def label (m : List Edge) (s : List Nat) := (sorted (move m s)).map Edge.code

theorem label_eq : label m s = label n t ↔ (move m s).Perm (move n t) :=
  (List.map_inj_right code_injective).trans sorted_eq

/-- Two marks arrive at the same set iff the relative map carries the
first mark to the second. The target diagrams must agree. -/
theorem relative (f : Iso s g k) (a : Iso t h k) (b : Marking h n) :
    label m s = label n t ↔ (move m (compose s (inverse t))).Perm n := by
  rw [label_eq]
  constructor
  · intro eq
    have e : (move (move m s) (inverse t)).Perm (move (move n t) (inverse t)) := eq.map _
    rwa [← move_compose f a.symm, move_back a b] at e
  · intro eq
    have e : (move (move m (compose s (inverse t))) t).Perm (move n t) := eq.map _
    rwa [← move_compose (f.trans a.symm) a, undo_right a f] at e

/-! ## Restriction and the marked transport fibre -/

def Carries (s : List Nat) (g : Graph) (m : List Edge) (h : Graph) (n : List Edge) :=
  Iso s g h ∧ (move m s).Perm n

def stabiliser (p : Canonical) (m : List Edge) :=
  (inputGroup p).filter fun s => decide ((move m s).Perm m)

theorem stabiliser_exact (ok : canonicalise g = some p) (m : List Edge) :
    (stabiliser p m).Nodup ∧ ∀ s, s ∈ stabiliser p m ↔ Carries s g m g m := by
  have maps := (input_exact ok).1
  refine ⟨maps.distinct.filter _, fun s => ?_⟩
  rw [stabiliser, List.mem_filter, maps.mem, decide_eq_true_eq, Carries]

/-- The scan can compare images on the representative and keep just the
indices that tie the initial mark. Moving to a smaller mark does not change
this test. -/
theorem stabiliser_pullback (ok : canonicalise g = some p) (a : Marking g m) :
    stabiliser p m =
      ((transports p).filter fun s => decide (label m s = label m p.image)).map
        (compose · (inverse p.image)) := by
  rw [stabiliser, inputGroup, List.filter_map]
  apply congrArg (List.map _)
  refine List.filter_congr fun s hs => ?_
  rw [Function.comp_apply, decide_eq_decide]
  exact (relative ((transports_exact ok).mem s |>.mp hs) (transport ok) a).symm

/-- All maps giving the same marked image as t, with no repetitions. -/
theorem fibre (ok : canonicalise g = some p) (a : Marking g m)
    (maps : Maps xs g h) (f : Iso t g h) :
    ((stabiliser p m).map (compose · t)).Perm
      (xs.filter fun s => decide (label m s = label m t)) := by
  obtain ⟨nd, mem⟩ := stabiliser_exact ok m
  have distinct : ((stabiliser p m).map (compose · t)).Nodup :=
    List.pairwise_map.mpr (nd.imp fun ne eq => ne (cancel_right f eq))
  refine (List.perm_ext_iff_of_nodup distinct (maps.distinct.filter _)).mpr fun s => ?_
  rw [List.mem_map, List.mem_filter, maps.mem, decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨b, h⟩ := (mem _).mp hu
    refine ⟨b.trans f, label_eq.mpr ?_⟩
    rw [move_compose b f]
    exact h.map _
  · rintro ⟨b, eq⟩
    exact ⟨_, (mem _).mpr ⟨b.trans f.symm, (relative b f a).mp eq⟩, undo_right f b⟩

/-! ## Least transported set and a complete joint key -/

/-- A fallback for malformed records only. On a solved graph the displayed
transport is already a member of the nonempty list. -/
def witness (p : Canonical) (m : List Edge) :=
  ((transports p).minOn? (label m)).getD p.image

def key (p : Canonical) (m : List Edge) :=
  (p.graph, sorted (move m (witness p m)))

theorem witness_spec (ok : canonicalise g = some p) (m : List Edge) :
    Iso (witness p m) g p.graph ∧
      ∀ s, Iso s g p.graph → label m (witness p m) ≤ label m s := by
  have maps := transports_exact ok
  have nonempty := List.ne_nil_of_mem ((maps.mem _).mpr (transport ok))
  rw [witness, List.minOn?_eq_some_minOn nonempty, Option.getD_some]
  exact ⟨(maps.mem _).mp (List.minOn_mem ..),
    fun s hs => List.apply_minOn_le_of_mem ((maps.mem _).mpr hs)⟩

theorem key_valid (ok : canonicalise g = some p) (a : Marking g m) :
    Marking (key p m).1 (key p m).2 ∧ Carries (witness p m) g m (key p m).1 (key p m).2 := by
  have t := (witness_spec ok m).1
  have b := marking_move (canonicalise_eq ok).1.toValid t a
  have eq := sorted_perm (move m (witness p m))
  exact ⟨⟨eq.nodup_iff.mpr b.1, fun e he => b.2 e (eq.mem_iff.mp he)⟩, t, eq.symm⟩

/-- This is the map returned by comparing two successful reductions. -/
theorem between (ok : canonicalise g = some p) (ok' : canonicalise h = some q)
    (b : Marking h n) (eq : key p m = key q n) :
    Carries (compose (witness p m) (inverse (witness q n))) g m h n := by
  obtain ⟨graphs, sets⟩ := Prod.mk.inj eq
  have i := (witness_spec ok m).1
  have j := (witness_spec ok' n).1
  rw [← graphs] at j
  exact ⟨i.trans j.symm, (relative i j b).mp (label_eq.mpr (sorted_eq.mp sets))⟩

private theorem least_le (ok : canonicalise g = some p) (ok' : canonicalise h = some q)
    (f : Carries s g m h n) : label m (witness p m) ≤ label n (witness q n) := by
  have same := (complete ok ok').mpr ⟨s, f.1⟩
  have j := (witness_spec ok' n).1
  have eq : label m (compose s (witness q n)) = label n (witness q n) := by
    rw [label_eq, move_compose f.1 j]
    exact f.2.map _
  rw [← eq]
  rw [← same] at j
  exact (witness_spec ok m).2 _ (f.1.trans j)

theorem marked_complete (ok : canonicalise g = some p) (ok' : canonicalise h = some q)
    (a : Marking g m) (b : Marking h n) :
    key p m = key q n ↔ ∃ s, Carries s g m h n := by
  refine ⟨fun eq => ⟨_, between ok ok' b eq⟩, ?_⟩
  rintro ⟨s, f⟩
  have back : Carries (inverse s) h n g m := by
    have e : (move n (inverse s)).Perm (move (move m s) (inverse s)) := f.2.symm.map _
    rw [move_back f.1 a] at e
    exact ⟨f.1.symm, e⟩
  have eq := List.le_antisymm (least_le ok ok' f) (least_le ok' ok back)
  exact Prod.ext ((complete ok ok').mpr ⟨s, f.1⟩) (sorted_eq.mpr (label_eq.mp eq))

/-! ## Counting distinct images without building the orbit -/

/-- Partition a finite, duplicate-free list into equal-size fibres. No
faithfulness is required of the map used to group the entries. -/
theorem equal_fibres {X Y : Type} [DecidableEq Y] {us : List X} {r : Nat}
    (nd : us.Nodup) (f : X → Y)
    (size : ∀ u ∈ us, (us.filter fun v => decide (f v = f u)).length = r) :
    (us.map f).eraseDups.length * r = us.length := by
  let values := (us.map f).eraseDups
  let group (y : Y) := us.filter fun v => decide (f v = y)
  have mem (x : X) (y : Y) : x ∈ group y ↔ x ∈ us ∧ f x = y := by
    simp [group]
  have distinct : (values.flatMap group).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun _ _ => nd.filter _, ?_⟩
    have unique : values.Nodup := nodup_eraseDups _
    refine unique.imp fun {a b} ne x hx y hy eq => ne ?_
    rw [← ((mem _ _).mp hx).2, eq, ((mem _ _).mp hy).2]
  have full : (values.flatMap group).Perm us := by
    refine (List.perm_ext_iff_of_nodup distinct nd).mpr fun x => ?_
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨y, _, hx⟩
      exact ((mem _ _).mp hx).1
    · intro hx
      exact ⟨f x, List.mem_eraseDups.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩),
        (mem _ _).mpr ⟨hx, rfl⟩⟩
  have lengths : values.map (fun y => (group y).length) = values.map (fun _ => r) := by
    refine List.map_congr_left fun y hy => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hy)
    exact size u hu
  have h := full.length_eq
  rw [List.length_flatMap, lengths, List.map_const', List.sum_replicate_nat] at h
  exact h

/-- Distinct sorted images of the mark. Equality of labels is decided, the
same test `equal_fibres` uses to group the list. -/
def placements (p : Canonical) (m : List Edge) : List (List (List Nat)) :=
  @List.eraseDups _ instBEqOfDecidableEq ((inputGroup p).map (label m))

def multiplicity (p : Canonical) (m : List Edge) := p.order / (stabiliser p m).length

theorem placements_exact (ok : canonicalise g = some p) (m : List Edge) :
    (placements p m).Nodup ∧ ∀ z, z ∈ placements p m ↔ ∃ s, Iso s g g ∧ label m s = z := by
  refine ⟨nodup_eraseDups _, fun z => ?_⟩
  simp only [placements, List.mem_eraseDups, List.mem_map, (input_exact ok).1.mem]

theorem multiplicity_exact (ok : canonicalise g = some p) (a : Marking g m) :
    0 < (stabiliser p m).length ∧
    (placements p m).length * (stabiliser p m).length = p.order ∧
    multiplicity p m = (placements p m).length := by
  obtain ⟨maps, len⟩ := input_exact ok
  have bound : 0 < p.order := len ▸ List.length_pos_of_mem ((maps.mem _).mpr (.refl g))
  have mass : (placements p m).length * (stabiliser p m).length = p.order := by
    refine Eq.trans (equal_fibres maps.distinct (label m) ?_) len
    intro s hs
    exact (fibre ok a maps ((maps.mem _).mp hs)).length_eq.symm.trans (List.length_map _)
  have pos : 0 < (stabiliser p m).length := by
    by_cases zero : (stabiliser p m).length = 0
    · rw [zero, Nat.mul_zero] at mass
      omega
    · omega
  exact ⟨pos, mass, by rw [multiplicity, ← mass, Nat.mul_div_cancel _ pos]⟩

/-! ## The ordered scan and the input stabiliser -/

/-- The declaration order of the variants, then the fields in declaration order. -/
theorem Edge.code_lt (e f : Edge) : e.code < f.code ↔
    match e, f with
    | .fermion a b, .fermion c d | .photon a b, .photon c d => a < c ∨ (a = c ∧ b < d)
    | .fermion .., .photon .. => True
    | .photon .., .fermion .. => False := by
  cases e <;> cases f <;> simp [Edge.code, List.cons_lt_cons_iff]

/-- It is equivalent to test duplicates before transport or after
transport and sorting, provided each submitted edge was checked. -/
theorem validate_mark (d : Valid g) (f : Iso s g h) :
    Marking g m ↔ (∀ e ∈ m, Internal g e) ∧ (sorted (move m s)).Nodup := by
  rw [(sorted_perm _).nodup_iff]
  exact ⟨fun a => ⟨a.2, (marking_move d f a).1⟩, fun ⟨edges, nd⟩ =>
    ⟨List.Pairwise.of_map (push s) (S := (· ≠ ·))
      (fun _ _ ne eq => ne (congrArg (push s) eq)) nd, edges⟩⟩

/-- Initial sorting and the renormalisation of photon ends do not change
the comparison made at a representative symmetry. -/
theorem scan_label (ok : canonicalise g = some p) (a : Iso s p.graph p.graph) :
    label (sorted (move m p.image)) s = label m (compose p.image s) := by
  rw [label_eq, move_compose (transport ok) a]
  exact (sorted_perm _).map _

private theorem identity_port (n x : Nat) : port (List.range n) x = x := by
  by_cases hx : x < n
  · rw [port, List.getElem?_range hx]; rfl
  · exact port_of_le (.refl _) (Nat.le_of_not_lt hx)

/-- On a representative the least tied root is zero. Consequently the
representative symmetries really are enumerated by increasing image of zero. -/
theorem roots_ordered (ok : canonicalise g = some p) :
    (inputGroup p).map (root p.image) = p.orbit := by
  have d := (canonicalise_eq ok).1
  have f := transport ok
  have b := f.diagram d
  obtain ⟨q, eq, _, id, _, _⟩ := idempotent ok
  obtain ⟨_, rfl⟩ := canonicalise_eq eq
  have zero := image_root b
  rw [id, identity_port] at zero
  have ties_eq : (inputGroup p).map (root p.image) = ties p.graph := by
    rw [inputGroup, transports, symmetries, List.map_map, List.map_map, List.map_map]
    refine (List.map_congr_left (g := fun w => w) fun w hw => ?_).trans (List.map_id _)
    have a := symmetry_iso b hw
    obtain ⟨i, _, back⟩ := port_inverse f.perm d.connected.1
    simp only [Function.comp_apply, root]
    rw [← at_compose ((f.trans a).trans f.symm) f, undo_right f (f.trans a),
      at_compose f a, i, back, ← zero, symmetry_root b hw]
  have ordered : ((inputGroup p).map (root p.image)).Pairwise (· < ·) := by
    rw [ties_eq]
    exact (roots_sorted _).filter _
  exact (roots_exact ok).eq_of_pairwise (fun _ _ _ _ lt gt => absurd lt (Nat.lt_asymm gt))
    ordered (orbit_exact ok).1

theorem input_first (ok : canonicalise g = some p) :
    ∃ rest, inputGroup p = List.range g.size :: rest := by
  have id := ((input_exact ok).1.mem _).mpr (Iso.refl g)
  have sorted := (orbit_exact ok).1
  rw [← roots_ordered ok, List.pairwise_map] at sorted
  have f := transport ok
  obtain ⟨i, _, back⟩ := port_inverse f.perm (canonicalise_eq ok).1.connected.1
  have zero : root p.image (List.range g.size) = 0 := by
    rw [root, identity_port, i, back]
  cases h : inputGroup p with
  | nil => rw [h] at id; contradiction
  | cons s rest =>
    rw [h] at sorted id
    rcases List.mem_cons.mp id with eq | mem
    · exact ⟨rest, by rw [eq]⟩
    · have lt := List.rel_of_pairwise_cons sorted mem
      exact False.elim (Nat.not_lt_zero _ (zero ▸ lt))

/-- Scanning the input group and then applying the displayed graph map
visits the same candidates in the same order as the representative scan. -/
theorem input_scan (ok : canonicalise g = some p) :
    (inputGroup p).map (compose · p.image) = transports p := by
  rw [inputGroup, List.map_map]
  refine (List.map_congr_left (g := id) fun s hs => ?_).trans (List.map_id _)
  exact undo_right (transport ok) ((transports_exact ok).mem _ |>.mp hs)

/-- The scan starts with the displayed graph transport and replaces it
only at a strict improvement, even when several transports give the same set. -/
theorem witness_scan (ok : canonicalise g = some p) (m : List Edge) :
    ∃ rest, transports p = p.image :: rest ∧
      witness p m = rest.foldl (fun best s =>
        if label m s < label m best then s else best) p.image := by
  obtain ⟨_, first⟩ := input_first ok
  unfold inputGroup at first
  cases h : transports p with
  | nil => rw [h] at first; contradiction
  | cons s rest =>
    rw [h, List.map_cons] at first
    have e := (List.cons.inj first).1
    have mem : s ∈ transports p := h ▸ List.mem_cons_self
    have eq := undo_right (transport ok) ((transports_exact ok).mem _ |>.mp mem)
    rw [e, compose, map_port (transport ok).length] at eq
    subst s
    refine ⟨rest, rfl, ?_⟩
    rw [witness, h, List.minOn?, Option.getD_some]
    congr 1
    funext a b
    simp only [minOn, ← List.not_lt, ite_not]

/-- Checking a proposed least label and map needs only a global lower
bound, attainment, and strict inequality at each earlier candidate. -/
theorem first_hit_iff (ok : canonicalise g = some p) (m : List Edge)
    (s : List Nat) (z : List (List Nat)) :
    s = witness p m ∧ z = label m (witness p m) ↔
      ∃ i, ∃ hi : i < (transports p).length,
        (transports p)[i] = s ∧ label m s = z ∧
        (∀ j, ∀ hj : j < (transports p).length, z ≤ label m (transports p)[j]) ∧
        ∀ j, ∀ hj : j < i, z < label m (transports p)[j] := by
  have ne := List.ne_nil_of_mem ((transports_exact ok).mem _ |>.mpr (transport ok))
  rw [witness, List.minOn?_eq_some_minOn ne, Option.getD_some]
  constructor
  · rintro ⟨rfl, rfl⟩
    refine ⟨_, List.minIdxOn_lt_length (f := label m) ne, List.getElem_minIdxOn ne, rfl,
      fun _ _ => List.apply_minOn_le_of_mem (List.getElem_mem ..), ?_⟩
    exact fun _ hj => List.apply_minOn_lt_apply_getElem_of_lt_minIdxOn ne hj
  · rintro ⟨i, hi, rfl, rfl, bound, earlier⟩
    have e := (List.minIdxOn_eq_iff (f := label m) ne).mpr ⟨hi, bound, earlier⟩
    subst i
    rw [List.getElem_minIdxOn]
    exact ⟨rfl, rfl⟩

/-- The retained root values in canonical coordinates, in scan order. -/
def retained (p : Canonical) (m : List Edge) := (stabiliser p m).map (root p.image)

/-- Compare each image with the initial set, even after improving the
incumbent. The indices kept in the representative scan expand to these
exact input permutations and their corresponding root values. -/
theorem scan_members (ok : canonicalise g = some p) (a : Marking g m) :
    let kept := (symmetries p.graph).filter fun s =>
      decide (label (sorted (move m p.image)) s = label m p.image)
    stabiliser p m = kept.map (fun s => compose (compose p.image s) (inverse p.image)) ∧
    retained p m = kept.map (fun s => port s 0) := by
  intro kept
  have f := transport ok
  have d := (canonicalise_eq ok).1
  have b := f.diagram d
  have members : stabiliser p m =
      kept.map (fun s => compose (compose p.image s) (inverse p.image)) := by
    rw [stabiliser_pullback ok a, transports, List.filter_map, List.map_map]
    apply congrArg (List.map _)
    refine List.filter_congr fun s hs => ?_
    simp only [Function.comp_apply, scan_label ok ((mem_symmetries b).mp hs)]
  refine ⟨members, ?_⟩
  rw [retained, members, List.map_map]
  refine List.map_congr_left fun s hs => ?_
  have sym := (mem_symmetries b).mp (List.mem_filter.mp hs).1
  obtain ⟨i, _, back⟩ := port_inverse f.perm d.connected.1
  simp only [Function.comp_apply, root]
  rw [← at_compose ((f.trans sym).trans f.symm) f, undo_right f (f.trans sym),
    at_compose f sym, i, back]

theorem retained_spec (ok : canonicalise g = some p) (m : List Edge) :
    (retained p m).Pairwise (· < ·) ∧ (retained p m).length = (stabiliser p m).length ∧
    ∀ s, Iso s g g → (root p.image s ∈ retained p m ↔ Carries s g m g m) := by
  refine ⟨?_, List.length_map _, fun s hs =>
    (root_iff ok (List.filter_sublist.subset) hs).trans ((stabiliser_exact ok m).2 s)⟩
  have sorted := (orbit_exact ok).1
  rw [← roots_ordered ok, List.pairwise_map] at sorted
  exact List.pairwise_map.mpr (sorted.filter _)

theorem Carries.trans (f : Carries s g m h n) (a : Carries t h n k l) :
    Carries (compose s t) g m k l := by
  refine ⟨f.1.trans a.1, ?_⟩
  rw [move_compose f.1 a.1]
  exact (f.2.map _).trans a.2

theorem Carries.symm (f : Carries s g m h n) (a : Marking g m) :
    Carries (inverse s) h n g m := by
  have e : (move n (inverse s)).Perm (move (move m s) (inverse s)) := f.2.symm.map _
  rw [move_back f.1 a] at e
  exact ⟨f.1.symm, e⟩

theorem Carries.refl (a : Marking g m) : Carries (List.range g.size) g m g m := by
  refine ⟨Iso.refl g, List.Perm.of_eq ?_⟩
  refine (List.map_congr_left (g := id) fun e he => ?_).trans (List.map_id _)
  have h := a.2 _ he
  cases e with
  | fermion => simp [push, identity_port]
  | photon x y =>
    obtain ⟨lt, _, _⟩ := h
    simp [push, identity_port, Nat.min_eq_left (Nat.le_of_lt lt), Nat.max_eq_right (Nat.le_of_lt lt)]

theorem stabiliser_group (ok : canonicalise g = some p) (a : Marking g m) :
    List.range g.size ∈ stabiliser p m ∧
    (∀ s ∈ stabiliser p m, inverse s ∈ stabiliser p m) ∧
    ∀ s ∈ stabiliser p m, ∀ t ∈ stabiliser p m, compose s t ∈ stabiliser p m := by
  simp only [(stabiliser_exact ok m).2]
  exact ⟨.refl a, fun _ hs => hs.symm a, fun _ hs _ ht => hs.trans ht⟩

/-- No permutation hypothesis on the candidate. A non-vertex is left
unchanged by the totalised port function and fails the automorphism test. -/
theorem contains_transport (ok : canonicalise g = some p) (a : Marking g m)
    (f : Carries t g m h n) (s : List Nat) :
    compose s (inverse t) ∈ stabiliser p m ↔ Carries s g m h n := by
  rw [(stabiliser_exact ok m).2]
  refine ⟨fun b => ?_, fun b => b.trans (f.symm a)⟩
  have eq : compose (compose s (inverse t)) t = s := by
    rw [compose, compose, List.map_map]
    refine (List.map_congr_left (g := id) fun x _ => ?_).trans (List.map_id _)
    by_cases hx : x < g.size
    · obtain ⟨i, _, back⟩ := port_inverse f.1.perm hx
      simp only [Function.comp_apply, i, back, id]
    · have le := Nat.le_of_not_lt hx
      simp only [Function.comp_apply, port_of_le (inverse_perm f.1.perm) le, port_of_le f.1.perm le, id]
  exact eq ▸ b.trans f

theorem transport_coset (ok : canonicalise g = some p) (a : Marking g m)
    (f : Carries t g m h n) (s : List Nat) :
    Carries s g m h n ↔ ∃ u ∈ stabiliser p m, compose u t = s := by
  constructor
  · intro b
    exact ⟨_, (contains_transport ok a f s).mpr b, undo_right f.1 b.1⟩
  · rintro ⟨u, hu, rfl⟩
    exact (((stabiliser_exact ok m).2 _).mp hu).trans f

/-! ## The physical sign and the character of a move -/

theorem Carries.classification (f : Carries s g m h n) (d : Diagram g) :
    classify h = classify g ∧ (classify h).negative = (classify g).negative := by
  have eq := classify_eq d.toValid (f.1.diagram d).toValid f.1
  exact ⟨eq, congrArg Class.negative eq⟩

/-- A move's relative Wick sign compares its endpoints. The set of
attainable bits is exactly the positive scalar character, including when
both endpoints have negative Wick sign. Take the identity for fixers. -/
theorem scalar_action (d : Diagram g) (f : Carries t g m h n) (bit : Bool) :
    (∃ s, Carries s g m h n ∧ ((classify g).negative ^^ (classify h).negative) = bit) ↔
      Sign.positive.allows bit = true := by
  rw [(f.classification d).2, Bool.xor_self]
  cases bit <;> simp [Sign.allows, show ∃ s, Carries s g m h n from ⟨_, f⟩]

/-- The only scalar answer describing the bits realised by the retained
members is positive, even if the physical class is negative. -/
theorem stabiliser_character (ok : canonicalise g = some p) (a : Marking g m) (sign : Sign) :
    (∀ bit, (∃ s ∈ stabiliser p m, ((classify g).negative ^^ (classify g).negative) = bit) ↔
      sign.allows bit = true) ↔ sign = .positive := by
  simp only [(stabiliser_exact ok m).2, scalar_action (canonicalise_eq ok).1 (Carries.refl a)]
  cases sign <;> decide

/-! The two theorems above compare the classes of the endpoints. Their bit does
not depend on the map, so they cannot detect a sign carried by a move. The
sign with which a move reorders the fermion fields is a separate question. -/

/-- New positions of the pair of fermion fields at each vertex, in the old
vertex order. External fields are not listed since they stay in place. -/
def fieldOrder (s : List Nat) : List Nat := s.flatMap fun w => [2 * w, 2 * w + 1]

/-- Moving whole vertices is an even permutation of the fermion fields, also
when the permutation of the vertices is odd. -/
theorem fieldOrder_even {s : List Nat} (nd : s.Nodup) : odd (fieldOrder s) = false := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp nd
    have same : (fieldOrder xs).map (fun y => decide (y < 2 * x + 1)) =
        (fieldOrder xs).map (fun y => decide (y < 2 * x)) := by
      refine List.map_congr_left fun y hy => ?_
      obtain ⟨w, hw, h⟩ := List.mem_flatMap.mp hy
      have ne : w ≠ x := fun e => fresh (e ▸ hw)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rw [decide_eq_decide]; omega
    have tail := ih nd
    unfold odd at tail ⊢
    change CycleSymmetry.inversions id (2 * x :: (2 * x + 1) :: fieldOrder xs) = false
    simp only [CycleSymmetry.inversions, tail, List.map_cons, CycleSymmetry.xorList, id_eq, same]
    simp

/-- Every transport of a marked diagram, and in particular every fixer, acts
with positive sign on the fields. No odd fixer can force a zero. -/
theorem Carries.even (f : Carries s g m h n) : odd (fieldOrder s) = false :=
  fieldOrder_even (f.1.perm.nodup_iff.mpr List.nodup_range)

end Canon.QEDGraph.Mark
