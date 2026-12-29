import Canon.ComponentPartition
import Canon.Tokens

/-!
# Flat network and representative data

Ports are consecutive by factor. The port type involution constrains
internal wires. A class has local frames, local port numbers, ranks
of marks and a compressed alphabet for open legs.
-/

namespace Canon.Component

structure Move where
  push : Word
  neg : Bool
  deriving Repr, DecidableEq

structure Kind where
  exchange : Option Bool
  slots : Word
  moves : List Move
  deriving Repr, DecidableEq, Inhabited

structure Context where
  dual : Array Nat
  kinds : Array Kind
  free : Bool
  deriving Repr, DecidableEq

structure Network where
  ctx : Context
  kinds : Array Nat
  marks : Array Nat
  ends : Array Nat
  legs : Nat
  word : Array Nat
  deriving Repr, DecidableEq

structure Form where
  kinds : Word
  frames : Word
  word : Word
  ends : Word
  deriving Repr, DecidableEq

def Context.kind (d : Context) (i : Nat) : Kind := d.kinds[i]?.getD default

def Context.width (d : Context) (ks : Word) : Nat :=
  (ks.map fun k => (d.kind k).slots.length).sum

def Context.types (d : Context) (ks : Word) : Array Nat :=
  (ks.flatMap fun k => (d.kind k).slots).toArray

def Context.starts (d : Context) (ks : Word) : Array Nat := Id.run do
  let mut out := #[]
  let mut a := 0
  for k in ks do
    out := out.push a
    a := a + (d.kind k).slots.length
  return out

def Move.valid (slots : Word) (u : Move) : Bool :=
  checkPerm slots.length u.push && u.push.map (slots[·]?) == slots.map some

def Context.valid (d : Context) : Bool :=
  d.dual.toList.zipIdx.all (fun (t,i) => d.dual[t]? == some i) &&
    d.kinds.all fun k =>
      k.slots.all (fun t => decide (t < d.dual.size)) && k.moves.all (Move.valid k.slots)

def internal (d : Context) (types xs : Array Nat) : Bool :=
  types.size == xs.size &&
  xs.toList.zipIdx.all fun (j,i) =>
    decide (j ≥ xs.size) ||
      (i != j && xs[j]? == some i && (types[i]?.bind (d.dual[·]?)) == types[j]?)

def external (n : Nat) (xs : Word) := (xs.filter fun j => decide (n ≤ j)).map (· - n)

def Network.valid (x : Network) : Bool :=
  x.ctx.valid && x.kinds.all (fun i => decide (i < x.ctx.kinds.size)) &&
    x.marks.size == x.kinds.size && x.ends.size == x.word.size &&
    internal x.ctx (x.ctx.types x.kinds.toList) x.word &&
    checkPerm x.legs (external x.word.size x.word.toList)

def inverse (p : Word) : Word := (List.range p.length).map p.idxOf

def Move.symm (g : Move) : Move := ⟨inverse g.push,g.neg⟩

def Move.thenMove (g h : Move) : Move :=
  ⟨g.push.map (fun i => h.push[i]?.getD 0),g.neg ^^ h.neg⟩

def Kind.atom (k : Kind) (i : Nat) : Option Move :=
  if i < k.moves.length then k.moves[i]?
  else k.moves[i-k.moves.length]?.map Move.symm

def Kind.eval (k : Kind) (is : Word) : Option Move :=
  is.foldlM (fun g i => (k.atom i).map g.thenMove) ⟨List.range k.slots.length,false⟩

/-- Slot membership is witnessed by an actual word in signed generators
and their inverses. A bare sign remains a possible result. -/
inductive Derives (k : Kind) : Move → Prop
  | one : Derives k ⟨List.range k.slots.length,false⟩
  | step {g h : Move} {i : Nat} :
      Derives k g → k.atom i = some h → Derives k (g.thenMove h)

theorem eval_derives {k : Kind} {is : Word} {g : Move} (ok : k.eval is = some g) :
    Derives k g := by
  suffices ∀ u, Derives k u →
      is.foldlM (fun x i => (k.atom i).map x.thenMove) u = some g → Derives k g from
    this _ .one ok
  clear ok
  induction is with
  | nil => exact fun u hu e => (Option.some.inj e) ▸ hu
  | cons i is ih =>
    intro u hu eq
    rw [List.foldlM_cons] at eq
    obtain ⟨v,hv,eq⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨h,hh,rfl⟩ := Option.map_eq_some_iff.mp hv
    exact ih _ (.step hu hh) eq

def consecutive (xs : Word) : Bool :=
  xs.head? == some 0 &&
    (xs.zip xs.tail).all fun (i,j) => i == j || i+1 == j

def Context.owners (d : Context) (kinds : Word) : Array Nat :=
  (kinds.zipIdx.flatMap fun (k,i) => List.replicate (d.kind k).slots.length i).toArray

def Form.edges (d : Context) (c : Form) : Edges :=
  let owners := d.owners c.kinds
  c.word.zipIdx.filterMap fun (j,i) => do return (← owners[i]?, ← owners[j]?)

def Form.legs (c : Form) := external c.word.length c.word

def Form.valid (d : Context) (c : Form) : Bool :=
  let entries := c.kinds.zip c.frames
  let legs := c.legs
  let marks := c.ends.mergeSort.eraseDups
  c.kinds.all (fun i => decide (i < d.kinds.size)) &&
    c.frames.length == c.kinds.length && consecutive c.frames &&
    (entries.zip entries.tail).all (fun ((i,f),(j,g)) =>
      decide (i < j) && f != g || i == j && (f != g || (d.kind i).exchange.isSome)) &&
    internal d (d.types c.kinds) c.word.toArray &&
    (if d.free then legs.all (· == 0) else checkPerm legs.length legs) &&
    (c.ends.isEmpty || c.ends.length == c.word.length && marks == List.range marks.length) &&
    connected c.kinds.length (c.edges d)

theorem valid_connected {c : Form} {d : Context} (ok : c.valid d = true) :
    0 < c.kinds.length ∧ ∀ i < c.kinds.length, Path (c.edges d) 0 i :=
  connected_paths (Bool.and_eq_true_iff.mp ok).2

end Canon.Component
