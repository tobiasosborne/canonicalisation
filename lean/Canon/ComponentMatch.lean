import Canon.ComponentAction

/-!
# Relating the flat network to its representatives

A placement gives the global occurrence and a local slot move for
every occurrence of a representative. Read ports in representative
order. Internal mates must be identical under this map. Free legs
may be renamed, while pinned legs keep their names in increasing
rank order. Marks are checked at their actual values.
-/

namespace Canon.Component

def Network.owners (x : Network) := x.ctx.owners x.kinds.toList

structure Layout (x : Network) where
  starts : Array Nat
  exact : starts = x.ctx.starts x.kinds.toList
  owners : Array Nat
  owns : owners = x.owners

def Network.layout (x : Network) : Layout x := ⟨_,rfl,_,rfl⟩

structure Local (d : Context) where
  kind : Nat
  move : Move
  declared : kind < d.kinds.size
  derived : Derives (d.kind kind) move
  valid : move.valid (d.kind kind).slots = true

structure Placement (x : Network) where
  source : Nat
  slot : Local x.ctx
  matchesKind : x.kinds[source]? = some slot.kind

namespace Placement
variable {x : Network}

def ports (l : Layout x) (p : Placement x) :=
  let a := l.starts[p.source]?.getD 0
  (inverse p.slot.move.push).map (a + ·)

/-- Keeping the identity of a distinct occurrence prevents *any*
exchange with another such occurrence, even between components. -/
def name (p : Placement x) : Word :=
  let distinct := (x.ctx.kind p.slot.kind).exchange.isNone
  [p.slot.kind, if distinct then p.source+1 else 0, x.marks[p.source]?.getD 0]

end Placement

variable {x : Network}

def compatible (c : Form) (ps : List (Placement x)) : Bool :=
  let rows := c.frames.zip (ps.map Placement.name)
  ps.map (fun p => p.slot.kind) == c.kinds &&
  (rows.zip rows.tail).all fun ((a,f),(b,g)) =>
    if a = b then f == g else decide (f < g)

def ports (l : Layout x) (ps : List (Placement x)) := (ps.flatMap (Placement.ports l)).toArray

/-- Names pulled from the input by the candidate placement. Sorting them
gives the only possible correspondence to the prescribed local ranks. -/
def legNames (x : Network) (qs : Array Nat) : Word :=
  if x.ctx.free then [] else
    (external x.word.size (qs.toList.map fun i => x.word[i]?.getD 0)).mergeSort

def endNames (x : Network) (qs : Array Nat) : Word :=
  let marks := qs.toList.map fun i => x.ends[i]?.getD 0
  if marks.all (· == 0) then [] else marks.mergeSort.eraseDups

def mate (x : Network) (n : Nat) (qs : Array Nat) (legs : Array Nat) (i j : Nat) : Bool :=
  match qs[i]?.bind (x.word[·]?) with
  | none => false
  | some t =>
    if j < n then qs[j]? == some t
    else decide (x.word.size ≤ t) && (x.ctx.free || legs[j-n]? == some (t-x.word.size))

def wires (x : Network) (c : Form) (qs : Array Nat) : Bool :=
  let legs := (legNames x qs).toArray
  qs.size == c.word.length && qs.all (fun i => decide (i < x.word.size)) &&
    c.word.zipIdx.all fun (j,i) => mate x c.word.length qs legs i j

def marks (x : Network) (c : Form) (qs : Array Nat) : Bool :=
  let ends := (endNames x qs).toArray
  c.rankCount == ends.size &&
    c.ends.zipIdx.all fun (r,i) => (qs[i]?.bind (x.ends[·]?)) == ends[r]?

/-- A component is recognised by the intrinsic class, identities and
actual marks of each frame, pinned names and actual end marks. -/
def names (l : Layout x) (ps : List (Placement x)) : Word :=
  let qs := ports l ps
  ps.flatMap Placement.name ++ legNames x qs ++ endNames x qs

/-- Check each ownership square directly. Both the global and local
owner arrays are derived from kind ranks in their stated order. -/
def ownership (l : Layout x) (c : Form) (ps : List (Placement x)) : Bool :=
  let qs := ports l ps
  let os := x.ctx.owners c.kinds
  let ids := (ps.map Placement.source).toArray
  os.size == qs.size && os.toList.zipIdx.all fun (v,i) =>
    decide (v < ids.size) && (qs[i]?.bind (l.owners[·]?)) == ids[v]?

structure Member (l : Layout x) (cs : Array (Class x.ctx)) where
  id : Nat
  rep : Class x.ctx
  found : cs[id]? = some rep
  rows : List (Placement x)
  framesOK : compatible rep.form rows = true
  owns : ownership l rep.form rows = true
  wiresOK : wires x rep.form (ports l rows) = true
  marksOK : marks x rep.form (ports l rows) = true

namespace Member
variable {l : Layout x} {cs : Array (Class x.ctx)}

def factors (u : Member l cs) := u.rows.map Placement.source
def globals (u : Member l cs) := (ports l u.rows).toList
def key (u : Member l cs) : Word := u.id :: names l u.rows

/-- No internal edge of a class may be detached from its specified
endpoints, including by a port permutation within a factor. -/
theorem linked (u : Member l cs) {i j : Nat} (h : u.rep.form.word[i]? = some j)
    (bound : j < u.rep.form.word.length) :
    ∃ a b, (ports l u.rows)[i]? = some a ∧ (ports l u.rows)[j]? = some b ∧
      x.word[a]? = some b := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp h
  have mem : (u.rep.form.word[i],i) ∈ u.rep.form.word.zipIdx := by
    exact List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp u.wiresOK).2 _ mem
  simp only [mate, bound, ↓reduceIte] at ok
  split at ok
  · contradiction
  · rename_i b eq
    obtain ⟨a,ha,hb⟩ := Option.bind_eq_some_iff.mp eq
    exact ⟨a,b,ha,beq_iff_eq.mp ok,hb⟩

theorem open_port (u : Member l cs) {i j : Nat} (h : u.rep.form.word[i]? = some j)
    (bound : u.rep.form.word.length ≤ j) :
    ∃ a b, (ports l u.rows)[i]? = some a ∧ x.word[a]? = some b ∧ x.word.size ≤ b := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp h
  have mem : (u.rep.form.word[i],i) ∈ u.rep.form.word.zipIdx := by
    exact List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp u.wiresOK).2 _ mem
  simp only [mate, Nat.not_lt_of_ge bound, ↓reduceIte] at ok
  split at ok
  · contradiction
  · rename_i b eq
    obtain ⟨a,ha,hb⟩ := Option.bind_eq_some_iff.mp eq
    exact ⟨a,b,ha,hb,of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1⟩

end Member
end Canon.Component
