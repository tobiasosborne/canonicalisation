import Canon.ComponentProtocol

/-!
# Replay the component decomposition

Each group in the answer is indexed by the class and its actual names.
Exactness below is for the product of those recovered class actions.
The identification of this product with the flat symmetry group uses
the decomposition argument in the accompanying proof.
-/

namespace Canon.Component
open Chain

variable {x : Network}

structure Use (cs : Array (Class x.ctx)) where
  run : Run
  id : Nat
  rep : Class x.ctx
  first : run.key.head? = some id
  found : cs[id]? = some rep

namespace Evidence

def keys (e : Evidence x) := e.members.map Member.key
def parts (e : Evidence x) := e.members.map Member.factors
def ids (e : Evidence x) := (e.members.map Member.id).eraseDups

def select (e : Evidence x) (r : Run) : Option (Use (x := x) e.classes) :=
  match h : r.key.head? with
  | none => none
  | some i =>
    match a : e.classes[i]? with
    | none => none
    | some c => some ⟨r,i,c,h,a⟩

end Evidence

structure Solution (e : Evidence x) where
  valid : x.valid = true
  distinct : (e.classes.toList.map Class.key).Nodup
  partitioned : e.parts.flatten.Perm (List.range x.kinds.size)
  ported : (e.members.flatMap Member.globals).Perm (List.range x.word.size)
  covered : e.ids.Perm (List.range e.classes.size)
  uses : List (Use (x := x) e.classes)
  grouped : Grouping e.keys (uses.map Use.run)

def check (x : Network) (e : Evidence x) : Option (Solution e) := do
  if hv : x.valid then
    if hd : (e.classes.toList.map Class.key).Nodup then
      if hp : partition x.kinds.size e.parts then
        if hc : checkPerm e.classes.size e.ids then
          let us ← (runs e.keys).mapM e.select
          if hg : checkRuns e.keys (us.map Use.run) then
            if hq : checkPerm x.word.size (e.members.flatMap Member.globals) then
              return ⟨hv,hd,partition_iff.mp hp,checkPerm_iff.mp hq,checkPerm_iff.mp hc,
                us,checkRuns_sound hg⟩
            else none
          else none
        else none
      else none
    else none
  else none

namespace Solution
variable {e : Evidence x} (s : Solution e)

def blocks (kernel : Bool) : List Block :=
  s.uses.map fun u => u.rep.block u.run.copies kernel

def total (kernel : Bool) := combine (s.blocks kernel)

def status : String :=
  if (s.total true).odd then "vanishing"
  else if (s.total false).odd then "alternating"
  else "trivial"

def orderText (kernel : Bool) : String :=
  let blocks := s.blocks kernel
  let factors := blocks.flatMap fun b =>
    let base := b.cert.counts.stabiliserOrder / SignedImage.factor b.cert.bare
    [s!"{base}^{b.copies}"] ++ if b.exchange.isSome then [s!"{b.copies}!"] else []
  String.intercalate " * " (toString (SignedImage.factor (s.total kernel).bare) :: factors)

theorem exact (s : Solution e) (kernel : Bool) :
    HasOrder (groups (s.blocks kernel)).moves (s.total kernel).order.value ∧
    ((∃ g, (groups (s.blocks kernel)).moves (g,true)) ↔ (s.total kernel).odd = true) :=
  combine_verified _

theorem once (s : Solution e) {i : Nat} (h : i < x.kinds.size) :
    e.parts.flatten.count i = 1 :=
  partition_once (partition_iff.mpr s.partitioned) h

theorem count (s : Solution e) {u : Use (x := x) e.classes} (mem : u ∈ s.uses) :
    e.keys.count u.run.key = u.run.copies :=
  s.grouped.count (List.mem_map.mpr ⟨u,mem,rfl⟩)

theorem separate (s : Solution e) : e.classes.toList.Pairwise (fun a b =>
    b.form.frame false = a.form.frame false →
    ¬∃ z, Reach (a.form.action x.ctx false).steps (a.form.action x.ctx false).root
      ((b.form.action x.ctx false).input,z)) := by
  apply (List.pairwise_map.mp s.distinct).imp
  exact fun {a b} ne h r => ne ((Class.key_iff a b).mpr ⟨h,r⟩)

theorem vanishes (s : Solution e) : s.status = "vanishing" ↔
    ∃ g, (groups (s.blocks true)).moves (g,true) := by
  rw [(s.exact true).2,status]
  cases (s.total true).odd <;> cases (s.total false).odd <;> decide

theorem alternating (s : Solution e) : s.status = "alternating" ↔
    (∃ g, (groups (s.blocks false)).moves (g,true)) ∧
    ¬(∃ g, (groups (s.blocks true)).moves (g,true)) := by
  rw [(s.exact false).2,(s.exact true).2,status]
  cases (s.total true).odd <;> cases (s.total false).odd <;> decide

end Solution
end Canon.Component
