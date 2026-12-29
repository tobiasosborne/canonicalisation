import Canon.ComponentData
import Canon.ComponentReplay

/-!
# Rebuilding the two actions of a component class

The first action uses one shared label for free legs, with types
already preserved by the moves. The kernel action gives each leg
a distinct label. A second position block carries the end marks.
-/
namespace Canon.Component

def pinLegs (xs : Word) : Word := Id.run do
  let mut out := #[]
  let mut j := xs.length
  for i in xs do
    if i < xs.length then
      out := out.push i
    else
      out := out.push j
      j := j+1
  return out.toList

def Form.isOpen (c : Form) := !c.legs.isEmpty
def Form.marked (c : Form) := !c.ends.isEmpty
def Form.legCount (c : Form) := c.legs.eraseDups.length
def Form.rankCount (c : Form) := c.ends.eraseDups.length
def Form.sign (c : Form) (d : Context) :=
  c.kinds.foldl (fun b i => b ^^ (d.kind i).exchange.getD false) false

/-- All input-independent data determining the action of a class. -/
structure Frame where
  kinds : Word
  frames : Word
  ports : Nat
  legs : Nat
  ranks : Nat
  marked : Bool
  deriving Repr, DecidableEq

def Form.frame (c : Form) (pin : Bool) : Frame :=
  ⟨c.kinds,c.frames,c.word.length,if pin then c.legs.length else c.legCount,c.rankCount,c.marked⟩

namespace Frame

def hidden (f : Frame) := f.ports + f.legs
def base (f : Frame) := f.hidden + f.kinds.length
def labels (f : Frame) := f.base + f.ranks
def size (f : Frame) := if f.marked then 2*f.ports else f.ports

private def generator (f : Frame) (push : Word) (occ : Word) (neg : Bool) : Generator :=
  let pull := inverse push
  let positions := if f.marked then pull ++ pull.map (f.ports + ·) else pull
  let letters := push ++ List.range' f.ports f.legs ++ occ.map (f.hidden + ·) ++
    List.range' f.base f.ranks
  ⟨neg,positions,letters⟩

private def slots (d : Context) (f : Frame) (starts : Array Nat)
    (k i : Nat) : List Generator :=
  let a := starts[i]?.getD 0
  let z := a + (d.kind k).slots.length
  (d.kind k).moves.map fun g =>
    f.generator (List.range a ++ g.push.map (a + ·) ++ List.range' z (f.ports-z))
      (List.range f.kinds.length) g.neg

private def exchanges (d : Context) (f : Frame) (starts : Array Nat) : List Generator :=
  (f.frames.zip f.frames.tail).zipIdx.filterMap fun ((left,right),i) =>
    if left = right then
      let k := d.kind (f.kinds[i]?.getD 0)
      let a := starts[i]?.getD 0
      let w := k.slots.length
      let z := a+2*w
      let push := List.range a ++ List.range' (a+w) w ++ List.range' a w ++ List.range' z (f.ports-z)
      let occ := List.range i ++ [i+1,i] ++ List.range' (i+2) (f.kinds.length-(i+2))
      some (f.generator push occ (k.exchange.getD false))
    else none

def generators (d : Context) (f : Frame) : List Generator :=
  let starts := d.starts f.kinds
  (f.kinds.zipIdx.flatMap fun (k,i) => f.slots d starts k i) ++ f.exchanges d starts

def entries (d : Context) (f : Frame) : Nat :=
  (f.size + f.labels) * (f.kinds.map fun i => (d.kind i).moves.length + 1).sum

end Frame

def Form.action (c : Form) (d : Context) (pin : Bool) : Problem :=
  let f := c.frame pin
  let xs := if pin then pinLegs c.word else c.word
  ⟨f.size,f.labels,xs ++ c.ends.map (f.base + ·),f.generators d⟩

/-- When no second proof is necessary, reuse the first one. -/
structure Class (d : Context) where
  form : Form
  valid : form.valid d = true
  full : Checked (form.action d false)
  kernel : Checked (form.action d (d.free && form.isOpen))
  sameBare : full.bare = kernel.bare

namespace Class
variable {d : Context}

def key (a : Class d) := (a.form.frame false,a.full.image)

theorem key_iff (a b : Class d) :
    a.key = b.key ↔ b.form.frame false = a.form.frame false ∧
      ∃ s, Reach (a.form.action d false).steps (a.form.action d false).root
        ((b.form.action d false).input,s) := by
  rw [key,key,Prod.mk.injEq,eq_comm (a := a.form.frame false)]
  exact and_congr_right (fun same =>
    a.full.same_image_iff b.full (congrArg (Frame.generators d) same))

def block (a : Class d) (copies : Nat) (kernel : Bool) : Block :=
  let e := some (a.form.sign d)
  if kernel then
    ⟨_,a.kernel,copies,if a.form.isOpen then none else e⟩
  else ⟨_,a.full,copies,e⟩

end Class

end Canon.Component
