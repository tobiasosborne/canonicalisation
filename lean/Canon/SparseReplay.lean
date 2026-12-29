import Canon.SparseRows
import Canon.TensorProtocol

/-!
# Replay signed graph witnesses against the written tensor input

A certificate contains one representative word and signed vertex maps.
Reconstruct proposed dummy permutations from the two incidences of each
edge. Only actual written paths justify acceptance. A negative loop proves
cancellation. Positive generators alone cannot certify nonvanishing.
-/

namespace Canon.Sparse
open Tensor

structure Map where
  negative : Bool
  image : List Nat

structure Witness where
  sign : Sign
  word : Word
  transport : Map
  generators : List Map

def product (x : Term) (q : Witness) : List Factor :=
  splitWord x.ctx (x.ordered.map Factor.kind) q.word

private def owners (m : Nat) (xs : List Factor) : Array Nat := Id.run do
  let mut owner := Array.replicate (2*m) xs.length
  for x in xs, i in [0:xs.length] do
    for v in x.labels do owner := owner.setIfInBounds v i
  return owner

/-- Propose one pair image for each source pair. The owner tables and
this reconstruction need no correctness hypothesis in the soundness proof. -/
private def propose (m : Nat) (xs ys : List Factor) (g : Map) : List Pair := Id.run do
  let f := g.image.toArray
  let a := owners m xs
  let b := owners m ys
  let target := ys.toArray
  let sourceSize := xs.length
  let targetSize := target.size
  let mut ps := #[]
  for i in [0:m] do
    let u := f[a[2*i]?.getD sourceSize]?.getD targetSize
    let v := f[a[2*i+1]?.getD sourceSize]?.getD targetSize
    let some row := target[u]? | return []
    let some y := row.labels.find? (fun y => b[y ^^^ 1]? == some v) | return []
    ps := ps.push (y/2, decide (y%2 = 1))
  return ps.toList

def route (d : Context) (xs ys : List Factor) (g : Map) : Bool :=
  accepts d d.pairCount xs ys g.image (propose d.pairCount xs ys g) g.negative

private def summary (q : Witness) :=
  if q.generators.any Map.negative then Sign.zero
  else if q.transport.negative then Sign.negative else Sign.positive

/-- Keep the validation guard before any allocation proportional to a
claimed pair count. The dense action bound plays no role here. -/
def check (x : Term) (q : Witness) : Bool :=
  validate x && commuting x.ctx && x.ctx.names.isEmpty &&
  decide (x.ctx.pairs = List.replicate x.ctx.pairCount (0,some false)) &&
  decide (flat (product x q) = q.word) &&
  route x.ctx x.ordered (product x q) q.transport &&
  q.generators.all (route x.ctx x.ordered x.ordered) &&
  decide (q.sign = summary q)

structure Verified (x : Term) (q : Witness) : Prop where
  input : Valid x
  output : Valid ⟨x.ctx, product x q⟩
  word : flat (product x q) = q.word
  transport : Written x.ctx x.factors (product x q) q.transport.negative
  symmetries : ∀ g ∈ q.generators, Written x.ctx x.factors x.factors g.negative
  zero : q.sign = .zero → Written x.ctx x.factors x.factors true
  positive : q.sign = .positive → Written x.ctx x.factors (product x q) false
  negative : q.sign = .negative → Written x.ctx x.factors (product x q) true

theorem sound {x : Term} {q : Witness} (ok : check x q) : Verified x q := by
  simp only [check, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq,
    List.all_eq_true, validate_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨valid,comm⟩,names⟩,pairs⟩,word⟩,transport⟩,loops⟩,answer⟩ := ok
  have plain : Plain x.ctx x.ctx.pairCount := ⟨names,pairs⟩
  have p : x.ordered.Perm x.factors := (layout_path _ _).perm
  have forward : Written x.ctx x.factors x.ordered false := reorder comm p.symm []
  have back : Written x.ctx x.ordered x.factors false := reorder comm p []
  have path : Written x.ctx x.factors (product x q) q.transport.negative := by
    simpa using forward.trans (accepts_written plain comm transport)
  have autos (g : Map) (mem : g ∈ q.generators) :
      Written x.ctx x.factors x.factors g.negative := by
    simpa using (forward.trans (accepts_written plain comm (loops g mem))).trans back
  refine ⟨valid,path.valid valid,word,path,autos,?_,?_,?_⟩
  · intro h
    have nz : q.generators.any Map.negative = true := by
      rw [answer,summary] at h
      split at h
      · assumption
      · split at h <;> contradiction
    obtain ⟨g,mem,neg⟩ := List.any_eq_true.mp nz
    simpa [neg] using autos g mem
  · intro h
    have pos : q.transport.negative = false := by
      rw [answer,summary] at h
      split at h
      · contradiction
      · split at h <;> simp_all
    simpa [pos] using path
  · intro h
    have neg : q.transport.negative = true := by
      rw [answer,summary] at h
      split at h
      · contradiction
      · split at h
        · assumption
        · contradiction
    simpa [neg] using path

/-- At zero we actually have both signed paths to the displayed product. -/
theorem Verified.both {x : Term} {q : Witness} (h : Verified x q)
    (zero : q.sign = .zero) (b : Bool) : Written x.ctx x.factors (product x q) b := by
  have first := h.transport
  have second := (h.zero zero).trans first
  cases b <;> cases ht : q.transport.negative <;>
    simp only [ht, Bool.true_xor, Bool.not_false, Bool.not_true] at first second <;> assumption

open Tokens

private def readBit : Parser Bool := do
  match (← nextToken "map sign").toString with
    | "+" => pure false
    | "-" => pure true
    | _ => throw "expected a signed vertex map"

private def readMap (n : Nat) : Parser Map := do
  return ⟨← readBit, ← readMany (natural "vertex") n⟩

private def generatorMap (n : Nat) : Parser Map := do
  match (← nextToken "generator tag").toString with
  | "gen" => readMap n
  | "move" =>
    let negative ← readBit
    let k ← natural "support size"
    if k > n then throw "excess support"
    let mut image := Array.range n
    let mut lo := 0
    for _ in [0:k] do
      let x ← natural "source vertex"
      let y ← natural "image vertex"
      if x < lo || x >= n || y >= n || x == y then throw "invalid support"
      image := image.setIfInBounds x y
      lo := x+1
    return ⟨negative,image.toList⟩
  | _ => throw "expected gen or move"

def parse (text : String) : Except String Witness :=
  parseAll (do
    expect "sparse-tensor-v1"
    expect "sign"
    let sign ← resultSign
    expect "word"
    let word ← readMany (natural "label") (← natural "width")
    expect "image"
    let n ← natural "degree"
    let transport ← readMap n
    expect "generators"
    let gs ← readMany (generatorMap n) (← natural "generator count")
    return ⟨sign,word,transport,gs⟩) text

end Canon.Sparse
