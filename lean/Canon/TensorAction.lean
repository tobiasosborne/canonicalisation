import Canon.Signed
import Canon.TensorLayout

/-!
# From a tensor frame to a signed action

A rule acts directly on positions and names by interval arithmetic.
Its dense pair of permutation tables is derived, never supplied as
evidence. The two transition systems agree on every reachable state.
-/

namespace Canon.Tensor

structure Frame where
  ctx : Context
  kinds : List Nat
  deriving Repr, DecidableEq

def Term.ordered (x : Term) := layout x.ctx x.factors
def Term.frame (x : Term) : Frame := ⟨x.ctx, x.ordered.map Factor.kind⟩
def Term.word (x : Term) := x.ordered.flatMap Factor.labels
def Term.parity (x : Term) := orientation x.ctx x.factors

def Frame.n (f : Frame) : Nat := (f.kinds.map fun i => (f.ctx.kind i).slots.length).sum
def Frame.m (f : Frame) : Nat := f.ctx.bound + f.kinds.length

/-- All offsets are absolute. The occurrence label of the left factor
is recorded even for an exchange of two empty intervals. -/
inductive Rule where
  | slot (start : Nat) (move : SlotMove)
  | exchange (start width occurrence : Nat) (odd : Bool)
  | metric (label : Nat) (negative : Bool)
  | rename (label : Nat)
  deriving Repr, DecidableEq

namespace Rule

def negative : Rule → Bool
  | .slot _ move => move.negative
  | .exchange _ _ _ odd => odd
  | .metric _ neg => neg
  | .rename _ => false

def swapBlocks (a w i : Nat) : Nat :=
  if i < a then i else if i < a+w then i+w else if i < a+w+w then i-w else i

def source (r : Rule) (i : Nat) : Nat :=
  match r with
  | .slot a g =>
    if a ≤ i ∧ i < a + g.pull.length then a + g.pull[i-a]?.getD 0 else i
  | .exchange a w _ _ => swapBlocks a w i
  | _ => i

def target (r : Rule) (j : Nat) : Nat :=
  match r with
  | .slot .. => j
  | .exchange _ _ u _ => swapBlocks u 1 j
  | .metric a _ => swapBlocks a 1 j
  | .rename a => swapBlocks a 2 j

def step (n : Nat) (r : Rule) (s : State) : State :=
  ((List.range n).map (fun i => r.target (s.1[r.source i]?.getD 0)), s.2 ^^ r.negative)

def compile (n m : Nat) (r : Rule) : Generator :=
  ⟨r.negative, (List.range n).map r.source, (List.range m).map r.target⟩

theorem compile_step {n m : Nat} {s : State} {r : Rule} (hg : (r.compile n m).Valid n m)
    (hs : ValidWord n m s.1) : (r.compile n m).step s = r.step n s := by
  refine Prod.ext ?_ rfl
  simp only [Generator.step, compile, step, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro i hi
  have pos := List.mem_range.mp (hg.1.subset (List.mem_map.mpr ⟨i,hi,rfl⟩))
  have src : r.source i < s.1.length := hs.1.symm ▸ pos
  have tgt : s.1[r.source i] < m := hs.2 _ (List.getElem_mem src)
  simp [List.getElem?_eq_getElem src, tgt]

end Rule

private def slots (d : Context) (a : Nat) : List Nat → List Rule
  | [] => []
  | i::is =>
    let k := d.kind i
    k.moves.map (.slot a) ++ slots d (a + k.slots.length) is

private def exchanges (d : Context) (a u : Nat) : List Nat → List Rule
  | i::j::is =>
    let k := d.kind i
    let tail := exchanges d (a + k.slots.length) (u+1) (j::is)
    if i == j && !k.ordered then .exchange a k.slots.length u k.odd :: tail else tail
  | _ => []

private def metrics (a : Nat) : List (Nat × Option Bool) → List Rule
  | [] => []
  | (_,s)::ps =>
    let tail := metrics (a+2) ps
    match s with
    | none => tail
    | some b => .metric a b :: tail

private def renames (a : Nat) : List (Nat × Option Bool) → List Rule
  | p::q::ps =>
    let tail := renames (a+2) (q::ps)
    if p.1 == q.1 then .rename a :: tail else tail
  | _ => []

def Frame.rules (f : Frame) : List Rule :=
  let ps := f.ctx.pairs
  let a := f.ctx.names.length
  slots f.ctx 0 f.kinds ++ exchanges f.ctx 0 f.ctx.bound f.kinds ++
    metrics a ps ++ renames a ps

def Frame.steps (f : Frame) := f.rules.map (Rule.step f.n)
def Frame.generators (f : Frame) := f.rules.map (Rule.compile f.n f.m)
def Term.action (x : Term) : Problem :=
  ⟨x.frame.n, x.frame.m, x.word, x.frame.generators⟩

/-- Reachability from the *written* monomial, counting graded sorting
in the sign of each route to a laid-out state. -/
def Term.start (x : Term) : State := (x.word, x.parity)
def Term.reaches (x : Term) (s : State) := Reach x.frame.steps x.start s

variable {x : Term} {s : State}

theorem action_iff (hp : x.action.Valid) :
    Reach x.action.steps x.action.root s ↔ Reach x.frame.steps x.action.root s := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | @step u g path mem ih =>
      obtain ⟨gen,hm,rfl⟩ := List.mem_map.mp mem
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
      rw [Rule.compile_step (n := x.frame.n) (m := x.frame.m) (hp.2 _ hm) (hp.reachable path)]
      exact .step ih (List.mem_map.mpr ⟨r,hr,rfl⟩)
  · intro h
    induction h with
    | refl => exact .refl
    | @step u g path mem ih =>
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
      have gm : r.compile x.frame.n x.frame.m ∈ x.action.generators :=
        List.mem_map.mpr ⟨r,hr,rfl⟩
      rw [← Rule.compile_step (n := x.frame.n) (m := x.frame.m) (hp.2 _ gm) (hp.reachable ih)]
      exact .step ih (List.mem_map.mpr ⟨_,gm,rfl⟩)

theorem reaches_iff (hp : x.action.Valid) :
    x.reaches s ↔ Reach x.action.steps x.action.root (twist x.parity s) := by
  have eq : twist x.parity x.action.root = x.start := by simp [twist, Problem.root, Term.start, Term.action]
  have commute (b : Bool) {u v : State} (h : Reach x.frame.steps u v) :
      Reach x.frame.steps (twist b u) (twist b v) := by
    induction h with
    | refl => exact .refl
    | @step y g _ mem ih =>
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
      have e : twist b (r.step x.frame.n y) = r.step x.frame.n (twist b y) := by
        refine Prod.ext rfl ?_
        simp only [Rule.step, twist, Bool.xor_assoc]
        rw [Bool.xor_comm b]
      rw [e]
      exact .step ih (List.mem_map.mpr ⟨r,hr,rfl⟩)
  rw [Term.reaches, ← eq, action_iff hp]
  constructor
  · intro h
    simpa [twist] using commute x.parity h
  · intro h
    simpa [twist] using commute x.parity h

end Canon.Tensor
