import Canon.Verify

/-!
# Typed tensor data and validation

The order of the declaration lists supplies the identifiers. Pair ends
are consecutive labels after the fixed and free names, in type order.
The types of the two ends agree. Absence of a metric distinguishes them.
-/

namespace Canon.Tensor

structure Space where
  metric : Option Bool
  pairs : Nat
  deriving Repr, DecidableEq

structure SlotMove where
  negative : Bool
  pull : List Nat
  deriving Repr, DecidableEq

structure Kind where
  ordered : Bool
  odd : Bool
  slots : List Nat
  moves : List SlotMove
  deriving Repr, DecidableEq, Inhabited

structure Name where
  fixed : Bool
  typeId : Nat
  deriving Repr, DecidableEq

structure Context where
  spaces : List Space
  kinds : List Kind
  names : List Name
  deriving Repr, DecidableEq

structure Factor where
  kind : Nat
  labels : Word
  deriving Repr, DecidableEq

structure Term where
  ctx : Context
  factors : List Factor
  deriving Repr, DecidableEq

def Context.kind (d : Context) (i : Nat) : Kind := d.kinds[i]?.getD default

def Context.pairCount (d : Context) := (d.spaces.map Space.pairs).sum

def Context.pairs (d : Context) : List (Nat × Option Bool) :=
  d.spaces.zipIdx.flatMap fun (s,t) => List.replicate s.pairs (t,s.metric)

def Context.types (d : Context) : List Nat :=
  d.names.map Name.typeId ++ d.pairs.flatMap fun p => [p.1,p.1]

def Context.bound (d : Context) : Nat := d.names.length + 2 * d.pairCount

def Context.required (d : Context) (j : Nat) : Bool :=
  match d.names[j]? with
  | some name => !name.fixed
  | none => true

/-- Only free names and dummy ends are required. Fixed components may
appear arbitrarily often, including zero times. -/
def Context.once (d : Context) : List Nat := (List.range d.bound).filter d.required

def Term.labels (x : Term) : Word := x.factors.flatMap Factor.labels

def SlotMove.Valid (slots : List Nat) (s : SlotMove) : Prop :=
  s.pull.Perm (List.range slots.length) ∧ s.pull.map (slots[·]?) = slots.map some

def Kind.Valid (count : Nat) (k : Kind) : Prop :=
  (∀ t ∈ k.slots, t < count) ∧ ∀ g ∈ k.moves, g.Valid k.slots

def Factor.Valid (d : Context) (f : Factor) : Prop :=
  f.kind < d.kinds.length ∧ f.labels.map (d.types[·]?) = (d.kind f.kind).slots.map some

structure Valid (x : Term) : Prop where
  kinds : ∀ k ∈ x.ctx.kinds, k.Valid x.ctx.spaces.length
  names : ∀ q ∈ x.ctx.names, q.typeId < x.ctx.spaces.length
  factors : ∀ f ∈ x.factors, f.Valid x.ctx
  usage : (x.labels.filter x.ctx.required).Perm x.ctx.once

private def checkSlot (slots : List Nat) (g : SlotMove) : Bool :=
  checkPerm slots.length g.pull && decide (g.pull.map (slots[·]?) = slots.map some)

private def checkKind (count : Nat) (k : Kind) : Bool :=
  k.slots.all (fun t => decide (t < count)) && k.moves.all (checkSlot k.slots)

-- Materialise the common type lookup once, after the size guard. Each
-- sparse product can have thousands of factors sharing this alphabet.
private def checkFactor (d : Context) (types : Array Nat) (f : Factor) : Bool :=
  decide (f.kind < d.kinds.length) &&
    decide (f.labels.map (types[·]?) = (d.kind f.kind).slots.map some)

private theorem sort_perm {u v : Word} : u.mergeSort = v.mergeSort ↔ u.Perm v := by
  have p := List.mergeSort_perm u (fun a b => decide (a ≤ b))
  have q := List.mergeSort_perm v (fun a b => decide (a ≤ b))
  have sorted (w : Word) : w.mergeSort.Pairwise (· ≤ ·) := by
    simpa using List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by simp; exact fun _ _ _ => Nat.le_trans) (by simp; exact Nat.le_total) w
  exact ⟨fun h => p.symm.trans ((List.Perm.of_eq h).trans q), fun h =>
    List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm)
      (sorted u) (sorted v) (p.trans (h.trans q.symm))⟩

/-- Refuse impossible dimensions before constructing the dummy alphabet. -/
def validate (x : Term) : Bool :=
  decide (2 * x.ctx.pairCount ≤ x.labels.length) &&
  x.ctx.kinds.all (checkKind x.ctx.spaces.length) &&
  x.ctx.names.all (fun q => decide (q.typeId < x.ctx.spaces.length)) &&
  x.factors.all (checkFactor x.ctx x.ctx.types.toArray) &&
  decide ((x.labels.filter x.ctx.required).mergeSort = x.ctx.once.mergeSort)

theorem required_ends (d : Context) : 2 * d.pairCount ≤ d.once.length := by
  have h : ((List.range (2 * d.pairCount)).map (fun i => d.names.length + i)).filter d.required =
      (List.range (2 * d.pairCount)).map (fun i => d.names.length + i) := by
    apply List.filter_eq_self.mpr
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    simp [Context.required]
  rw [Context.once, Context.bound, List.range_add, List.filter_append, h, List.length_append,
    List.length_map, List.length_range]
  omega

theorem validate_iff {x : Term} : validate x = true ↔ Valid x := by
  simp only [validate, Bool.and_eq_true, List.all_eq_true, checkKind, checkSlot, checkFactor,
    checkPerm_iff, decide_eq_true_eq, sort_perm, List.getElem?_toArray]
  constructor
  · rintro ⟨⟨⟨⟨_,hk⟩,hn⟩,hf⟩,hu⟩
    exact ⟨hk,hn,hf,hu⟩
  · intro h
    have size := required_ends x.ctx
    rw [← h.usage.length_eq] at size
    exact ⟨⟨⟨⟨Nat.le_trans size (List.length_filter_le _ _),h.kinds⟩,h.names⟩,h.factors⟩,h.usage⟩

theorem Valid.once {x : Term} (v : Valid x) {j : Nat}
    (bounds : j < x.ctx.bound) (required : x.ctx.required j = true) : x.labels.count j = 1 := by
  have hit : j ∈ x.ctx.once := List.mem_filter.mpr ⟨List.mem_range.mpr bounds,required⟩
  have nd : x.ctx.once.Nodup := List.Pairwise.filter _ List.nodup_range
  have eq := v.usage.count_eq j
  rw [List.count_filter required, List.nodup_iff_count_of_mem.mp nd _ hit] at eq
  exact eq

theorem Factor.Valid.rank {d : Context} {f : Factor} (v : f.Valid d) :
    f.labels.length = (d.kind f.kind).slots.length := by
  simpa only [List.length_map] using congrArg List.length v.2

end Canon.Tensor
