import Canon.Quartic.Forest
import Canon.Quartic.Graph
import Canon.Quartic.Transversal

/-!
Independent reconstruction of the Fourier action and checking of the
compact rational basis. A row is for one specific matrix, with no claim
that it is the only representative of its isomorphism class.
-/
namespace Canon.Quartic

abbrev Flags := Array Nat

def fourRegular (n : Nat) (m : Matrix) : Bool :=
  (List.range n).all fun i =>
    m i i + ((List.range n).map (m i)).sum == 4 &&
    (List.range n).all fun j => m i j == m j i

theorem fourRegular_iff {n : Nat} {m : Matrix} :
    fourRegular n m ↔ ∀ i < n, m i i + ((List.range n).map (m i)).sum = 4 ∧
        ∀ j < n, m i j = m j i := by
  simp [fourRegular, List.all_eq_true]

private def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

def kernelOrder (n : Nat) (m : Matrix) : Nat :=
  ((List.range n).map fun i =>
    2 ^ m i i * ((List.range (i+1)).map fun j => fact (m i j)).prod).prod

-- Build canonical edges with the prescribed ordering at each endpoint.
def representative (n : Nat) (m : Matrix) : Flags := Id.run do
  let mut next := ((List.range n).map (4 * ·)).toArray
  let mut mates := Array.replicate (4*n) 0
  for i in [0:n] do
    for j in [i:n] do
      for _ in [0:m i j] do
        let a := next[i]!
        next := next.set! i (a+1)
        let b := next[j]!
        next := next.set! j (b+1)
        mates := (mates.set! a b).set! b a
  return mates

private def swap (p : Flags) (i j : Nat) : Flags :=
  (p.set! i p[j]!).set! j p[i]!

-- All swaps in each parallel family, with loop flips and loop exchanges.
def kernel (mates : Flags) : List Flags := Id.run do
  let id := (List.range mates.size).toArray
  let mut output := []
  for i in [0:mates.size] do
    for j in [i+1:4*(i/4+1)] do
      if mates[i]! / 4 == mates[j]! / 4 then
        let s := swap id i j
        if mates[i]! == j then
          output := s :: output
        else
          output := swap s mates[i]! mates[j]! :: output
  return output

-- Preserve the ordinal number of a flag among all flags with that neighbour.
def lift (mates : Flags) (p : Array Nat) : Flags := Id.run do
  let mut target := #[]
  for i in [0:mates.size] do
    let a := p[i/4]!
    let b := p[mates[i]!/4]!
    for j in [4*a:4*a+4] do
      if mates[j]!/4 == b && !target.contains j then
        target := target.push j
        break
  return target

def fixes (mates p : Flags) : Bool :=
  p.toList.mergeSort == List.range mates.size &&
  (List.range mates.size).all fun i =>
    p[i]! / 4 == p[i/4*4]! / 4 && mates[p[i]!]! == p[mates[i]!]!

-- Compute the affine map on the local pairings by inspecting where
-- each possible partner of zero moves under the slot permutation.
private def pairing (slots : Flags) (k : Nat) : Nat :=
  let j := slots.toList.idxOf 0
  let z := if j == 0 then k else if j == k then 0 else 6 - k - j
  slots[z]! - 1

abbrev LocalData := List (Nat × Phase)

def compile (p : Flags) : LocalData :=
  (List.range (p.size/4)).map fun i =>
    let slots := (p.extract (4*i) (4*i+4)).map (· % 4)
    let a := pairing slots 1
    let b := pairing slots 2
    (p[4*i]! / 4, (decide ((a+1)%3 ≠ b), (⟨a%3, by omega⟩ : Fin 3)))

def step (data : LocalData) : Move :=
  fun x => Id.run do
    let mut y := 0
    let mut phase : Phase := (false, 0)
    for (j,p) in data, i in [0:data.length] do
      let (bit, localPhase) := localStep p (x.testBit i)
      if bit then y := y + 2^j
      phase := compose phase localPhase
    return (y, phase)

-- Check parent edges, closure and phase consistency with the same
-- precomputed transitions. Retain the original move outside the table.
private def cacheEntry (n : Nat) (g : Move) : Move × Array (Nat × Phase) :=
  (g, Array.ofFn fun i : Fin n => g i.val)

private def cached (pair : Move × Array (Nat × Phase)) : Move := fun x =>
  match pair.2[x]? with
  | some value => value
  | none => pair.1 x

def transitions (n : Nat) (gs : List Move) : List Move :=
  (gs.map (cacheEntry n)).map cached

theorem transitions_eq (n : Nat) (gs : List Move) : transitions n gs = gs := by
  rw [transitions, List.map_map]
  apply Eq.trans _ (List.map_id gs)
  apply List.map_congr_left
  intro g _
  funext x
  simp [cached, cacheEntry, Array.getElem?_ofFn]
  by_cases h : x < n <;> simp [h]

/-- Traversal is merely a producer. Its output must pass `check`. -/
def discover (gs : List Move) (size : Nat) : Array Node := Id.run do
  let mut tags := Array.replicate size (Node.mk size (false,0) 0 0)
  for root in [0:size] do
    if tags[root]!.root != size then continue
    tags := tags.set! root ⟨root,(false,0),root,0⟩
    let mut queue := #[root]
    for k in [0:size] do
      if k >= queue.size then break
      let x := queue[k]!
      let parent := tags[x]!
      for g in gs do
        let (y,p) := g x
        if y < size && tags[y]!.root == size then
          let label := compose (inverse p) parent.weight
          tags := tags.set! y ⟨root,label,x,parent.height+1⟩
          queue := queue.push y
  return tags

structure Descriptor where
  root : Nat
  scalar : K
  half : Bool
  deriving DecidableEq, Repr, Inhabited

def block (t : Table) (size r : Nat) : List Descriptor :=
  let partner := t (size - 1 - r)
  if partner.root < r then []
  else if partner.root = r then [⟨r, multiplier partner.weight, true⟩]
  else [⟨r, 1, false⟩, ⟨r, K.w, false⟩]

def descriptors (gs : List Move) (size : Nat) (t : Table) : List Descriptor :=
  (List.range size).flatMap fun r =>
    if (t r).root == r && live gs size t r then block t size r else []

theorem descriptor_iff {gs : List Move} {size : Nat} {t : Table} {d : Descriptor} :
    d ∈ descriptors gs size t ↔ ∃ r < size, (t r).root = r ∧ Free gs size t r ∧
        d ∈ block t size r := by
  simp [descriptors, live_iff, and_assoc]

/-- A typed basis certificate for a matrix. The caller supplies only the
claimed flag order and the list of descriptors. The verifier reconstructs
the slot moves and independently produces a table. -/
def verifyBasis (n : Nat) (m : Matrix) (order : Nat) (claim : List Descriptor) : Bool :=
  if !fourRegular n m then false else
  let ps := extensions n m n
  let mates := representative n m
  let flags := kernel mates ++ (representatives ps).map (fun p => lift mates p.toArray)
  let size := 2^n
  let gs := transitions size ((flags.map compile).map step)
  let tags := discover gs size
  let t := fun i => tags[i]?.getD default
  order == ps.length * kernelOrder n m && flags.all (fixes mates) &&
    check gs size t && claim == descriptors gs size t

def action (n : Nat) (m : Matrix) : List Flags :=
  let mates := representative n m
  kernel mates ++ (representatives (extensions n m n)).map (fun p => lift mates p.toArray)

theorem verifyBasis_iff {n order : Nat} {m : Matrix} {claim : List Descriptor} :
    verifyBasis n m order claim ↔
      let gs := ((action n m).map compile).map step
      let t := fun i => (discover gs (2^n))[i]?.getD default
      fourRegular n m ∧ order = (extensions n m n).length * kernelOrder n m ∧
      (∀ p ∈ action n m, fixes (representative n m) p) ∧
      Valid gs (2^n) t ∧ claim = descriptors gs (2^n) t := by
  by_cases h : fourRegular n m
  · simp only [verifyBasis, action, transitions_eq, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, beq_iff_eq, List.all_eq_true, check_iff, and_assoc, true_and]
  · simp [verifyBasis, h]

end Canon.Quartic
