import Canon.SparseTensorCover.Lifts

/-!
The frame determines a graph before the word is attached. Owners are
hidden occurrence labels. Sorting the covered graph reads off the proposed
word independently of the transport, which must also reach it.
-/

namespace Canon.Sparse.TensorCover
open Embedding Coverage

/-- Static edges join slots to owners and the two ends of each dummy.
Private colours protect names and ordered factors. -/
def shape (f : Tensor.Frame) : Graph := Id.run do
  let d := f.ctx
  let n := f.n
  let base := n + d.names.length
  let owners := n + d.bound
  let mut colours := Array.replicate n 0
  let mut rows := Array.replicate (n + f.m) []
  for i in [:d.names.length] do colours := colours.push (1+i)
  for pair in d.pairs, i in [:d.pairCount] do
    let colour := 1 + d.names.length + 2 * pair.1
    colours := (colours.push colour).push (colour + if pair.2.isNone then 1 else 0)
    let v := base + 2*i
    rows := (rows.setIfInBounds v [v+1]).setIfInBounds (v+1) [v]
  let mut slot := 0
  for k in f.kinds, i in [:f.kinds.length] do
    let kind := d.kind k
    let colour := if kind.ordered then i else f.kinds.idxOf k
    colours := colours.push (1 + d.names.length + 2 * d.spaces.length + colour)
    let v := owners + i
    for _ in kind.slots do
      rows := (rows.setIfInBounds slot [v]).modify v (slot :: ·)
      slot := slot + 1
  return ⟨colours, rows⟩

/-- In the canonical graph all slots precede all visible labels, which
precede owners. Read each pair by its smaller vertex, in increasing order. -/
def read (f : Tensor.Frame) (g : Graph) : Word :=
  let names := f.ctx.names.length
  let base := f.n + names
  let mate := fun v => (g.row v).getLast?.getD 0
  let first := ((List.range (2*f.ctx.pairCount)).map (base + ·)).filter fun v => v < mate v
  let slots := (List.range f.kinds.length).flatMap fun i => g.row (f.n + f.ctx.bound + i)
  slots.map fun s =>
    let v := (g.row s).head?.getD 0
    if v < base then v - f.n
    else names + 2 * first.idxOf (min v (mate v)) + if v < mate v then 0 else 1

structure Bundle (n m : Nat) where
  cover : Coverage.Certificate
  word : CosetBound.Words n m
  transport : SignedPerm n m
  fixers : List (SignedPerm n m)
  order : Nat
  sign : Sign

variable {n m : Nat} {g : Graph} {w : CosetBound.Words n m}
  {gs : List (SignedPerm n m)} {q : Bundle n m}

-- Avoid chains of nested permutation functions in Schreier generators.
private def denseGroup (n m : Nat) : Composition.Group (SignedPerm n m) where
  one := (group n m).one
  inv := (group n m).inv
  mul a b := CompactCoset.materialize ((group n m).mul a b)
  mul_assoc := by intros; simp only [CompactCoset.materialize_eq, Composition.Group.mul_assoc]
  one_mul := by intros; simp only [CompactCoset.materialize_eq, Composition.Group.one_mul]
  mul_one := by intros; simp only [CompactCoset.materialize_eq, Composition.Group.mul_one]
  inv_mul := by intros; simp only [CompactCoset.materialize_eq, Composition.Group.inv_mul]
  mul_inv := by intros; simp only [CompactCoset.materialize_eq, Composition.Group.mul_inv]

private theorem denseGroup_eq (n m : Nat) : denseGroup n m = group n m := by
  have eq : (fun a b => CompactCoset.materialize ((group n m).mul a b)) = (group n m).mul :=
    funext fun _ => funext fun _ => CompactCoset.materialize_eq _
  unfold denseGroup
  congr

def chain (gs : List (SignedPerm n m)) :=
  let B : Composition.RightAction (denseGroup n m) (Point n m) :=
    (denseGroup_eq n m).symm ▸ pointAction n m
  BuildChain.build B (n+m+2) (points n m) (gs.map CompactCoset.materialize)

theorem chain_eq (gs : List (SignedPerm n m)) :
    chain gs = BuildChain.build (pointAction n m) (n+m+2) (points n m) gs := by
  have maps : gs.map CompactCoset.materialize = gs :=
    (List.map_congr_left (fun _ _ => CompactCoset.materialize_eq _)).trans (List.map_id _)
  unfold chain
  rw [maps]
  suffices ∀ K, ∀ e : K = group n m,
      BuildChain.build (e.symm ▸ pointAction n m : Composition.RightAction K (Point n m))
        (n+m+2) (points n m) gs =
      BuildChain.build (pointAction n m) (n+m+2) (points n m) gs from this _ (denseGroup_eq n m)
  rintro K rfl
  rfl

def verify (g : Graph) (w : CosetBound.Words n m) (gs : List (SignedPerm n m))
    (q : Bundle n m) : Bool :=
  g.n == n+m && closed g && gs.all (fun a => checkIso g g (project a)) &&
  Coverage.check (incidence g w) q.cover &&
  q.cover.generators.all (fun t => q.fixers.any fun a => project a == t) &&
  match chain gs with
  | some ls =>
    let member := Chain.sift (pointAction n m) ls
    let act := (validWordAction n m).act w
    let pureSign := member (negativeId n m)
    q.order == (if pureSign then q.cover.order + q.cover.order else q.cover.order) &&
    member q.transport && decide (act q.transport = q.word) &&
    q.fixers.all (fun a => member a && decide (act a = w)) &&
    (!pureSign || decide (negativeId n m ∈ q.fixers))
  | none => false

structure Verified (g : Graph) (w : CosetBound.Words n m)
    (gs : List (SignedPerm n m)) (q : Bundle n m) : Prop where
  size : g.n = n+m
  closed : g.Closed
  good : ∀ a ∈ gs, Iso g g (push a)
  covered : Coverage.Verified (incidence g w) q.cover
  lifts : Lifts q.cover q.fixers
  permitted : Schreier.Generated (group n m) gs q.transport
  hit : (validWordAction n m).act w q.transport = q.word
  stabiliser : Schreier.Generated (group n m) q.fixers = Fix gs w
  count : ∃ pureSign : Bool, (pureSign = true ↔ Schreier.Generated (group n m) gs (negativeId n m)) ∧
    q.order = if pureSign then q.cover.order + q.cover.order else q.cover.order

theorem verify_sound (ok : verify g w gs q) : Verified g w gs q := by
  unfold verify at ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, closed_iff,
    checkIso_iff, List.any_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨size, cg⟩, checks⟩, cov⟩, lifts⟩, rest⟩ := ok
  have good (a) (ha : a ∈ gs) : Iso g g (push a) :=
    (checks a ha).2.congr cg (fun _ hi => act_table (size ▸ hi))
  have v := Coverage.sound cov
  split at rest
  · rename_i ls hl
    rw [chain_eq] at hl
    have mem := (BuildChain.build_exact hl).1
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, mem] at rest
    obtain ⟨⟨⟨⟨ord, perm⟩, hit⟩, legal⟩, sign⟩ := rest
    have exactGroup := full v size cg good legal lifts
      (fun h => sign.resolve_left (not_not_intro ((mem _).mpr h)))
    exact ⟨size, cg, good, v, lifts, perm, hit, exactGroup, _, mem (negativeId n m), ord⟩
  · contradiction

theorem Verified.transports (v : Verified g w gs q) (a : SignedPerm n m) :
    Schreier.Generated (group n m) gs a ∧ (validWordAction n m).act w a = q.word ↔
      ∃ b, Schreier.Generated (group n m) q.fixers b ∧ a = (group n m).mul b q.transport :=
  TensorCover.transports v.stabiliser v.permitted v.hit a

theorem Verified.automorphisms (v : Verified g w gs q) (p : Nat → Nat) :
    Iso (incidence g w) (incidence g w) p ↔
      ∃ a, Fix gs w a ∧ ∀ i, i < n+m → p i = push a i := by
  constructor
  · intro f
    rw [← v.stabiliser]
    exact v.lifts.onto v.covered v.size f
  · rintro ⟨a, ⟨ha, same⟩, eq⟩
    have h := incidence_map v.closed (preserve v.closed v.good ha) w
    unfold Composition.RightAction.Fixes at same
    rw [same] at h
    exact h.congr v.covered.graph (fun i hi => (eq i (v.size ▸ (show i < g.n from hi))).symm)

end Canon.Sparse.TensorCover
