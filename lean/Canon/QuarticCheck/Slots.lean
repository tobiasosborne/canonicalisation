import Canon.QuarticCheck.Count

/-!
# Slot matchings under block permutations

A four-valent diagram on `n` vertices is a perfect matching of `4 * n` slots.
Slots `4 * v, ..., 4 * v + 3` belong to vertex `v`. Moves permute the
vertices and the four slots of each vertex. Two matchings give the same
diagram exactly when a move carries one to the other.
-/

namespace Canon.QuarticCheck

open CycleSymmetry (Bij Size Port left)

/-! ## Tables as functions -/

section Tables

variable {α : Type} {m : Nat}

/-- Read a table. -/
@[inline] def Table.get (t : Vector α m) (i : Fin m) : α := t[i.val]

instance : CoeFun (Vector α m) (fun _ => Fin m → α) := ⟨Table.get⟩

/-- Push the last `i` values of a function. This is the loop of `Array.ofFn`,
repeated here so that the compiler can specialise it. -/
@[specialize] def tabLoop (f : Fin m → α) (acc : Array α) : (i : Nat) → i ≤ m → Array α
  | i + 1, h => tabLoop f (acc.push (f ⟨m - i - 1, by omega⟩)) i (Nat.le_of_succ_le h)
  | 0, _ => acc

theorem tabLoop_eq (f : Fin m → α) (acc : Array α) (i : Nat) (h : i ≤ m) :
    tabLoop f acc i h = Array.ofFn.go f acc i h := by
  induction i generalizing acc with
  | zero => rfl
  | succ i ih => exact ih _ _

/-- Store the values of a function. -/
@[inline] def tab (f : Fin m → α) : Vector α m :=
  ⟨tabLoop f (Array.emptyWithCapacity m) m (Nat.le_refl m), by
    rw [tabLoop_eq]
    exact Array.size_ofFn⟩

@[simp] theorem tab_apply (f : Fin m → α) (i : Fin m) : (tab f) i = f i := by
  have : tab f = Vector.ofFn f := Vector.toArray_inj.mp (tabLoop_eq f _ m (Nat.le_refl m))
  rw [this]
  exact Vector.getElem_ofFn i.isLt

theorem Table.ext {s t : Vector α m} (h : ∀ i, s i = t i) : s = t :=
  Vector.ext fun i hi => h ⟨i, hi⟩

end Tables

/-! ## Slots -/

variable {n : Nat}

abbrev Slot (n : Nat) := Fin (4 * n)

@[inline] def vertex (s : Slot n) : Fin n := ⟨s.val / 4, by omega⟩
@[inline] def place (s : Slot n) : Fin 4 := ⟨s.val % 4, by omega⟩
@[inline] def slot (v : Fin n) (i : Fin 4) : Slot n := ⟨4 * v.val + i.val, by omega⟩

@[simp] theorem vertex_slot (v : Fin n) (i : Fin 4) : vertex (slot v i) = v :=
  Fin.ext (by simp only [vertex, slot]; omega)

@[simp] theorem place_slot (v : Fin n) (i : Fin 4) : place (slot v i) = i :=
  Fin.ext (by simp only [place, slot]; omega)

@[simp] theorem slot_eta (s : Slot n) : slot (vertex s) (place s) = s :=
  Fin.ext (by simp only [vertex, place, slot]; omega)

theorem slot_ext {s t : Slot n} (hv : vertex s = vertex t) (hp : place s = place t) : s = t := by
  rw [← slot_eta s, ← slot_eta t, hv, hp]

/-! ## Moves -/

/-- A permutation of the slots that respects the blocks, with its inverse. -/
structure Move (n : Nat) where
  push : Vector (Slot n) (4 * n)
  pull : Vector (Slot n) (4 * n)
  pull_push : ∀ s, pull (push s) = s
  push_pull : ∀ s, push (pull s) = s
  push_block : ∀ s, vertex (push s) = vertex (push (slot (vertex s) 0))
  pull_block : ∀ s, vertex (pull s) = vertex (pull (slot (vertex s) 0))

namespace Move

instance : CoeFun (Move n) (fun _ => Slot n → Slot n) := ⟨fun g => Table.get g.push⟩

theorem inj (g : Move n) {s t : Slot n} (h : g s = g t) : s = t := by
  rw [← g.pull_push s, h, g.pull_push]

@[ext] theorem ext {g h : Move n} (e : ∀ s, g s = h s) : g = h := by
  have p : g.push = h.push := Table.ext e
  have q : g.pull = h.pull := Table.ext fun s => g.inj (by
    rw [g.push_pull, e, h.push_pull])
  cases g; cases h; cases p; cases q; rfl

/-- The induced permutation of the vertices. -/
@[inline] def on (g : Move n) (v : Fin n) : Fin n := vertex (g (slot v 0))

@[simp] theorem vertex_apply (g : Move n) (s : Slot n) : vertex (g s) = g.on (vertex s) :=
  g.push_block s

def one (n : Nat) : Move n where
  push := tab id
  pull := tab id
  pull_push := by simp
  push_pull := by simp
  push_block := by simp
  pull_block := by simp

def inv (g : Move n) : Move n := ⟨g.pull, g.push, g.push_pull, g.pull_push, g.pull_block, g.push_block⟩

/-- Apply `h` first. -/
def mul (g h : Move n) : Move n where
  push := tab fun s => g (h s)
  pull := tab fun s => h.inv (g.inv s)
  pull_push s := by
    simp only [tab_apply]
    change h.pull (g.pull (g.push (h.push s))) = s
    rw [g.pull_push, h.pull_push]
  push_pull s := by
    simp only [tab_apply]
    change g.push (h.push (h.pull (g.pull s))) = s
    rw [h.push_pull, g.push_pull]
  push_block s := by simp only [tab_apply, vertex_apply, vertex_slot]
  pull_block s := by simp only [tab_apply, vertex_apply, vertex_slot]

@[simp] theorem one_apply (s : Slot n) : one n s = s := tab_apply id s
@[simp] theorem mul_apply (g h : Move n) (s : Slot n) : g.mul h s = g (h s) := tab_apply _ s
@[simp] theorem inv_apply_apply (g : Move n) (s : Slot n) : g.inv (g s) = s := g.pull_push s
@[simp] theorem apply_inv_apply (g : Move n) (s : Slot n) : g (g.inv s) = s := g.push_pull s

@[simp] theorem on_one (v : Fin n) : (one n).on v = v := by simp [on]
@[simp] theorem on_mul (g h : Move n) (v : Fin n) : (g.mul h).on v = g.on (h.on v) := by
  rw [on, mul_apply, vertex_apply, vertex_apply, vertex_slot]
@[simp] theorem on_inv_on (g : Move n) (v : Fin n) : g.inv.on (g.on v) = v := by
  rw [← on_mul, show g.inv.mul g = one n from ext fun s => by simp, on_one]
@[simp] theorem on_on_inv (g : Move n) (v : Fin n) : g.on (g.inv.on v) = v := by
  rw [← on_mul, show g.mul g.inv = one n from ext fun s => by simp, on_one]

theorem on_inj (g : Move n) {v w : Fin n} (h : g.on v = g.on w) : v = w := by
  rw [← g.on_inv_on v, h, g.on_inv_on]

/-- The four slots of `v` arrive in these places at `g.on v`. -/
@[inline] def inside (g : Move n) (v : Fin n) (i : Fin 4) : Fin 4 := place (g (slot v i))

theorem apply_slot (g : Move n) (v : Fin n) (i : Fin 4) :
    g (slot v i) = slot (g.on v) (g.inside v i) :=
  slot_ext (by simp) (by simp [inside])

theorem inside_inj (g : Move n) (v : Fin n) : Function.Injective (g.inside v) := by
  intro i j h
  have := g.inj (s := slot v i) (t := slot v j) (by rw [apply_slot, apply_slot, h])
  simpa using congrArg place this

/-- Specify the vertex permutation and the four places at each vertex separately. -/
def bij (n : Nat) : Bij (Move n) (Bij (Fin n) (Fin n) × (Fin n → Bij (Fin 4) (Fin 4))) where
  toFun g := (⟨g.on, g.inv.on, g.on_inv_on, g.on_on_inv⟩, fun v =>
    ⟨g.inside v, g.inv.inside (g.on v),
      fun i => by rw [inside, ← apply_slot, inv_apply_apply, place_slot],
      fun i => by
        rw [inside]
        have e := apply_slot g.inv (g.on v) i
        rw [on_inv_on] at e
        rw [← e, apply_inv_apply, place_slot]⟩)
  inv p :=
    { push := tab fun s => slot (p.1 (vertex s)) (p.2 (vertex s) (place s))
      pull := tab fun s => slot (p.1.inv (vertex s)) ((p.2 (p.1.inv (vertex s))).inv (place s))
      pull_push s := by simp [p.1.left, (p.2 _).left]
      push_pull s := by simp [p.1.right, (p.2 _).right]
      push_block s := by simp
      pull_block s := by simp }
  left g := ext fun s => by
    change (tab _) s = _
    rw [tab_apply]
    change slot (g.on (vertex s)) (g.inside (vertex s) (place s)) = _
    rw [← apply_slot, slot_eta]
  right p := by
    obtain ⟨p, q⟩ := p
    refine Prod.ext (Bij.ext fun v => ?_) (funext fun v => Bij.ext fun i => ?_)
    · change vertex ((tab _) (slot v 0)) = _
      simp
    · change place ((tab _) (slot v i)) = _
      simp

end Move

/-- The acting group has `24 ^ n * n!` elements. -/
def moveCount (n : Nat) : Nat := 24 ^ n * CycleSymmetry.factorial n

theorem move_size (n : Nat) : Size (Move n) (moveCount n) := by
  refine CycleSymmetry.Size.via (Move.bij n) ?_
  rw [moveCount, Nat.mul_comm]
  exact CycleSymmetry.Size.prod (CycleSymmetry.permutation_order n)
    (CycleSymmetry.Size.power (CycleSymmetry.permutation_order 4) n)

/-! ## Matchings -/

/-- A fixed-point-free involution, sending each slot to its partner. -/
structure Matching (n : Nat) where
  mate : Vector (Slot n) (4 * n)
  invol : ∀ s, mate (mate s) = s
  ne : ∀ s, mate s ≠ s

namespace Matching

instance : CoeFun (Matching n) (fun _ => Slot n → Slot n) := ⟨fun M => Table.get M.mate⟩

@[ext] theorem ext {M N : Matching n} (h : ∀ s, M s = N s) : M = N := by
  have : M.mate = N.mate := Table.ext h
  cases M; cases N; cases this; rfl

/-- `g` carries the edges of `M` to the edges of `N`. -/
def Maps (g : Move n) (M N : Matching n) : Prop := ∀ s, N (g s) = g (M s)

theorem Maps.one (M : Matching n) : Maps (.one n) M M := fun s => by simp

theorem Maps.mul {g h : Move n} {M N K : Matching n} (hg : Maps g N K) (hh : Maps h M N) :
    Maps (g.mul h) M K := fun s => by
  rw [Move.mul_apply, Move.mul_apply, hg, hh]

theorem Maps.inv {g : Move n} {M N : Matching n} (h : Maps g M N) : Maps g.inv N M := fun s =>
  g.inj (by rw [← h, Move.apply_inv_apply, Move.apply_inv_apply])

/-- Relabel the slots. -/
def act (g : Move n) (M : Matching n) : Matching n where
  mate := tab fun s => g (M (g.inv s))
  invol s := by simp [M.invol]
  ne s h := by
    rw [tab_apply] at h
    exact M.ne (g.inv s) (g.inj (by rw [h, Move.apply_inv_apply]))

theorem maps_act (g : Move n) (M : Matching n) : Maps g M (act g M) := fun s => by
  change (tab _) _ = _
  rw [tab_apply, Move.inv_apply_apply]

theorem maps_iff {g : Move n} {M N : Matching n} : Maps g M N ↔ act g M = N := by
  constructor
  · intro h
    ext s : 1
    rw [← g.apply_inv_apply s, maps_act, h]
  · rintro rfl
    exact maps_act g M

/-- The same diagram up to renaming. -/
def Same (M N : Matching n) : Prop := ∃ g, Maps g M N

theorem Same.refl (M : Matching n) : Same M M := ⟨_, Maps.one M⟩
theorem Same.symm {M N : Matching n} : Same M N → Same N M := fun ⟨g, h⟩ => ⟨g.inv, h.inv⟩
theorem Same.trans {M N K : Matching n} : Same M N → Same N K → Same M K :=
  fun ⟨g, h⟩ ⟨g', h'⟩ => ⟨g'.mul g, h'.mul h⟩

end Matching

open Matching

/-- Symmetries of a labelled diagram, including slot permutations fixing all vertices. -/
abbrev Aut (M : Matching n) := { g : Move n // Maps g M M }

/-! ## The number of matchings -/

/-- The product of the first `k` odd numbers. -/
def oddProduct : Nat → Nat
  | 0 => 1
  | k + 1 => (2 * k + 1) * oddProduct k

private theorem factorial_eq (m : Nat) : Partitions.factorial m = CycleSymmetry.factorial m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Partitions.factorial, CycleSymmetry.factorial, ih]

theorem oddProduct_spec (m : Nat) :
    oddProduct m * Partitions.boundaryOrder m = Partitions.factorial (2 * m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Partitions.factorial, Partitions.factorial, ← ih,
      oddProduct, Partitions.boundaryOrder, Partitions.boundaryOrder, Partitions.factorial,
      Nat.pow_succ]
    grind

private theorem slotPort (n : Nat) : Nonempty (Bij (Slot n) (Port (2 * n))) := by
  obtain ⟨e⟩ := CycleSymmetry.Size.prod (CycleSymmetry.Size.fin (2 * n)) CycleSymmetry.Size.bool
  rw [show 2 * n * 2 = 4 * n by omega] at e
  exact ⟨e.symm⟩

private def pullback (e : Bij (Slot n) (Port (2 * n))) : Matching n where
  mate := tab fun s => e.inv (left (e s))
  invol s := by
    simp only [tab_apply, e.right]
    rw [(show left (left (e s)) = e s by simp [left]), e.left]
  ne s h := by
    rw [tab_apply] at h
    have := congrArg e.toFun h
    rw [e.right] at this
    simp [left, Prod.ext_iff] at this

/-- There are `(4 * n - 1)!!` labelled diagrams with `n` vertices. -/
theorem matching_size (n : Nat) : Size (Matching n) (oddProduct (2 * n)) := by
  obtain ⟨e0⟩ := slotPort n
  have source : Size (Bij (Slot n) (Port (2 * n))) (Partitions.factorial (2 * (2 * n))) :=
    CycleSymmetry.Size.via
      ⟨fun e => e0.symm.trans e, fun w => e0.trans w,
        fun e => Bij.ext fun s => congrArg e.toFun (e0.left s),
        fun w => Bij.ext fun s => congrArg w.toFun (e0.right s)⟩ (Wiring.raw_order (2 * n))
  have fibre (e : Bij (Slot n) (Port (2 * n))) :
      Size { f // pullback f = pullback e } (Partitions.boundaryOrder (2 * n)) := by
    refine CycleSymmetry.Size.via ?_ (Wiring.boundary_order (2 * n))
    refine
      { toFun f :=
          let a := e.symm.trans f.val
          have h (x : Port (2 * n)) : f.val (e.inv (left x)) = left (f.val (e.inv x)) := by
            have := congrArg (fun M : Matching n => M (e.inv x)) f.property
            change (tab _) _ = (tab _) _ at this
            rw [tab_apply, tab_apply, e.right] at this
            rw [← this, f.val.right]
          ⟨a, h, h⟩
        inv a := ⟨e.trans a.toBij, Matching.ext fun s => by
          change (tab _) _ = (tab _) _
          rw [tab_apply, tab_apply]
          change e.inv (a.inv (left (a (e s)))) = _
          rw [← a.mapL, a.left]⟩
        left f := Subtype.ext (Bij.ext fun s => congrArg f.val.toFun (e.left s))
        right a := CycleSymmetry.Auto.ext fun x => congrArg a.toFun (e.right x) }
  obtain ⟨r, hr, count⟩ := Size.image pullback source fibre
  have pos : 0 < Partitions.boundaryOrder (2 * n) := by
    obtain ⟨e⟩ := Wiring.boundary_order (2 * n)
    exact (e (.one _ _)).pos
  have : r = oddProduct (2 * n) := Nat.eq_of_mul_eq_mul_right pos (count.trans (oddProduct_spec _).symm)
  subst this
  have onto (M : Matching n) : ∃ e, pullback e = M := by
    obtain ⟨a, ha⟩ := Wiring.label_pairs (n := 2 * n) (fun s => M s) M.invol M.ne
      (List.nodup_finRange (4 * n)) List.mem_finRange (by simp; omega)
    exact ⟨a, Matching.ext fun s => by
      change (tab _) _ = _
      rw [tab_apply, ← ha, a.left]⟩
  exact CycleSymmetry.Size.via ⟨fun M => ⟨M, onto M⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩ hr

/-! ## Orbits and stabilisers -/

/-- Diagrams equivalent to `M`. Their number times the symmetry order is the
order of the acting group. -/
theorem orbit_size (M : Matching n) {k : Nat} (h : Size (Aut M) k) :
    ∃ r, Size { N // Same M N } r ∧ r * k = moveCount n := by
  have fibre (g : Move n) : Size { h // act h M = act g M } k := by
    refine CycleSymmetry.Size.via ?_ h
    exact
      { toFun h := ⟨g.inv.mul h.val, (Maps.inv (maps_act g M)).mul (maps_iff.mpr h.property)⟩
        inv a := ⟨g.mul a.val, maps_iff.mp ((maps_act g M).mul a.property)⟩
        left h := Subtype.ext (Move.ext fun s => by simp)
        right a := Subtype.ext (Move.ext fun s => by simp) }
  obtain ⟨r, hr, count⟩ := Size.image (fun g => act g M) (move_size n) fibre
  refine ⟨r, CycleSymmetry.Size.via ?_ hr, count⟩
  exact ⟨fun N => ⟨N.val, let ⟨g, h⟩ := N.property; ⟨g, maps_iff.mp h⟩⟩,
    fun N => ⟨N.val, let ⟨g, h⟩ := N.property; ⟨g, maps_iff.mpr h⟩⟩, fun _ => rfl, fun _ => rfl⟩

end Canon.QuarticCheck
