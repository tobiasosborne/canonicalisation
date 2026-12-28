import Canon.Existence
import Canon.Schreier
import Canon.Signed

/-!
# Signed position and label permutations

Both permutation components store *pushforwards*. A generator supplies the
inverse position table and the forward label table. Products apply the left
factor first. The auxiliary point action remembers the entire group element,
even when the word action has a kernel.
-/

namespace Canon.Embedding

open Composition

variable {n m : Nat} {xs : List Nat} {x : Word} {s : State} {g : Generator}

/-! ## Finite words and bijections -/

def readWord (hx : ValidWord n m x) (i : Fin n) : Fin m :=
  let hi := Nat.lt_of_lt_of_eq i.isLt hx.1.symm
  ⟨x[i.val]'hi, hx.2 _ (List.getElem_mem hi)⟩

def tabulate (w : Fin n → Fin m) : Word :=
  List.ofFn fun i => (w i).val

theorem tabulate_valid (w : Fin n → Fin m) : ValidWord n m (tabulate w) := by
  refine ⟨List.length_ofFn, ?_⟩
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact (w i).isLt

theorem read_tabulate (w : Fin n → Fin m) : readWord (tabulate_valid w) = w := by
  funext i
  apply Fin.ext
  exact List.getElem_ofFn _

theorem tabulate_read (hx : ValidWord n m x) : tabulate (readWord hx) = x := by
  apply List.ext_getElem ((tabulate_valid _).1.trans hx.1.symm)
  intro i _ _
  exact List.getElem_ofFn _

/-- A finite bijection with both directions available for computation. -/
structure Perm (n : Nat) where
  push : Fin n → Fin n
  pull : Fin n → Fin n
  pull_push : ∀ i, pull (push i) = i
  push_pull : ∀ i, push (pull i) = i

namespace Perm

theorem injective (p : Perm n) : Function.Injective p.push :=
  Function.LeftInverse.injective p.pull_push

theorem ext {p q : Perm n} (hp : ∀ i, p.push i = q.push i) : p = q := by
  have inv : p.pull = q.pull := by
    funext j
    apply q.injective
    rw [← hp, p.push_pull, q.push_pull]
  have fwd := funext hp
  cases p
  cases q
  congr

instance : DecidableEq (Perm n) := fun p q =>
  decidable_of_iff (∀ i, p.push i = q.push i) ⟨ext, fun h _ => h ▸ rfl⟩

def one (n : Nat) : Perm n := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def inv (p : Perm n) : Perm n :=
  ⟨p.pull, p.push, p.push_pull, p.pull_push⟩

def mul (p q : Perm n) : Perm n where
  push i := q.push (p.push i)
  pull i := p.pull (q.pull i)
  pull_push i := by rw [q.pull_push, p.pull_push]
  push_pull i := by rw [p.push_pull, q.push_pull]

private theorem table_valid (h : xs.Perm (List.range n)) : ValidWord n n xs :=
  ⟨h.length_eq.trans List.length_range, fun _ ha => List.mem_range.mp (h.subset ha)⟩

/-- Read a forward table. Every target occurs exactly once, so `idxOf` is its inverse. -/
def ofTable (h : xs.Perm (List.range n)) : Perm n where
  push := readWord (table_valid h)
  pull i := ⟨xs.idxOf i.val, Nat.lt_of_lt_of_eq
    (List.idxOf_lt_length_of_mem (h.mem_iff.mpr (List.mem_range.mpr i.isLt))) (table_valid h).1⟩
  pull_push i := Fin.ext ((h.nodup_iff.mpr List.nodup_range).idxOf_getElem i.val _)
  push_pull _ := Fin.ext (List.getElem_idxOf _)

def table (p : Perm n) : List Nat := tabulate p.push

theorem table_perm (p : Perm n) : p.table.Perm (List.range n) := by
  have nd : p.table.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    simp only [table, tabulate, List.getElem_ofFn] at eq
    exact (Nat.ne_of_lt lt) (congrArg Fin.val (p.injective (Fin.ext eq)))
  apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
  intro a
  refine ⟨fun ha => List.mem_range.mpr ((tabulate_valid p.push).2 _ ha), fun ha => ?_⟩
  let i : Fin n := ⟨a, List.mem_range.mp ha⟩
  exact List.mem_ofFn.mpr ⟨p.pull i, congrArg Fin.val (p.push_pull i)⟩

theorem table_ofTable (h : xs.Perm (List.range n)) : (ofTable h).table = xs :=
  tabulate_read (table_valid h)

theorem ofTable_table (p : Perm n) : ofTable p.table_perm = p :=
  ext (congrFun (read_tabulate p.push))

theorem get_table (p : Perm n) (i : Fin n) : p.table[i.val]? = some (p.push i).val := by
  rw [table, tabulate, List.getElem?_ofFn, dite_eq_left i.isLt]

end Perm

/-! ## The group and its actions -/

structure SignedPerm (n m : Nat) where
  position : Perm n
  label : Perm m
  negative : Bool

-- Comparing all three fields without transporting proofs keeps equality reducible.
instance : DecidableEq (SignedPerm n m)
  | ⟨p, q, e⟩, ⟨r, s, f⟩ =>
    decidable_of_iff (p = r ∧ q = s ∧ e = f) (iff_of_eq (SignedPerm.mk.injEq p q e r s f).symm)

theorem SignedPerm.ext {a b : SignedPerm n m}
    (hp : ∀ i, a.position.push i = b.position.push i)
    (hq : ∀ j, a.label.push j = b.label.push j)
    (he : a.negative = b.negative) : a = b := by
  have pos := Perm.ext hp
  have lab := Perm.ext hq
  cases a
  cases b
  congr

def group (n m : Nat) : Group (SignedPerm n m) where
  one := ⟨Perm.one n, Perm.one m, false⟩
  mul a b := ⟨a.position.mul b.position, a.label.mul b.label, a.negative ^^ b.negative⟩
  inv a := ⟨a.position.inv, a.label.inv, a.negative⟩
  mul_assoc _ _ _ := SignedPerm.ext (fun _ => rfl) (fun _ => rfl) (Bool.xor_assoc _ _ _)
  one_mul _ := SignedPerm.ext (fun _ => rfl) (fun _ => rfl) (Bool.false_xor _)
  mul_one _ := SignedPerm.ext (fun _ => rfl) (fun _ => rfl) (Bool.xor_false _)
  inv_mul a := SignedPerm.ext a.position.push_pull a.label.push_pull (Bool.xor_self _)
  mul_inv a := SignedPerm.ext a.position.pull_push a.label.pull_push (Bool.xor_self _)

theorem negative_one (n m : Nat) : (group n m).one.negative = false := rfl

theorem negative_mul (a b : SignedPerm n m) :
    ((group n m).mul a b).negative = (a.negative ^^ b.negative) := rfl

theorem negative_inv (a : SignedPerm n m) :
    ((group n m).inv a).negative = a.negative := rfl

def signAction (n m : Nat) : RightAction (group n m) Bool where
  act s a := s ^^ a.negative
  act_one := Bool.xor_false
  act_mul s a b := Bool.xor_assoc s a.negative b.negative

/-- The inverse of the position pushforward selects the source at each output. -/
def wordAction (n m : Nat) : RightAction (group n m) (Fin n → Fin m) where
  act w a j := a.label.push (w (a.position.pull j))
  act_one _ := rfl
  act_mul _ _ _ := rfl

def stateAction (n m : Nat) : RightAction (group n m) ((Fin n → Fin m) × Bool) :=
  (wordAction n m).diagonal (signAction n m)

inductive Point (n m : Nat) where
  | position (i : Fin n)
  | label (j : Fin m)
  | sign (b : Bool)
  deriving DecidableEq, Repr

def pointAction (n m : Nat) : RightAction (group n m) (Point n m) where
  act v a := match v with
    | .position i => .position (a.position.push i)
    | .label j => .label (a.label.push j)
    | .sign s => .sign (s ^^ a.negative)
  act_one v := by
    cases v with
    | position | label => rfl
    | sign s => exact congrArg Point.sign (Bool.xor_false s)
  act_mul v a b := by
    cases v with
    | position | label => rfl
    | sign s => exact congrArg Point.sign (Bool.xor_assoc s a.negative b.negative)

/-- Point images recover the whole element, including unused labels and the sign. -/
theorem faithful {a b : SignedPerm n m}
    (h : ∀ v, (pointAction n m).act v a = (pointAction n m).act v b) : a = b := by
  apply SignedPerm.ext
  · exact fun i => Point.position.inj (h (.position i))
  · exact fun j => Point.label.inj (h (.label j))
  · exact Bool.xor_right_inj.mp (Point.sign.inj (h (.sign false)))

/-! ## Dense numbering used by the group backend -/

def Point.index : Point n m → Fin (n + m + 2)
  | .position i => ⟨i.val, by omega⟩
  | .label j => ⟨n + j.val, by omega⟩
  | .sign b => ⟨n + m + b.toNat, by have := b.toNat_lt; omega⟩

def Point.ofIndex (i : Fin (n + m + 2)) : Point n m :=
  if hp : i.val < n then .position ⟨i.val, hp⟩
  else if hl : i.val < n + m then .label ⟨i.val - n, by omega⟩
  else .sign (decide (i.val ≠ n + m))

theorem Point.index_ofIndex (i : Fin (n + m + 2)) : (ofIndex i).index = i := by
  apply Fin.ext
  unfold ofIndex
  split
  · rfl
  · split
    · simp only [index]; omega
    · by_cases eq : i.val = n + m
      · simp [eq, index]
      · simp only [index, decide_eq_true eq, Bool.toNat_true]; omega

theorem Point.ofIndex_index (v : Point n m) : ofIndex v.index = v := by
  cases v with
  | position i => simp [index, ofIndex, i.isLt]
  | label j => simp [index, ofIndex, j.isLt]
  | sign b =>
    cases b <;> simp [index, ofIndex, show ¬ n + m + 1 < n by omega,
      show ¬ n + m + 1 < n + m by omega]

/-- A complete base, in position, label, sign order. -/
def points (n m : Nat) : List (Point n m) := List.ofFn Point.ofIndex

theorem points_length (n m : Nat) : (points n m).length = n + m + 2 := List.length_ofFn

theorem mem_points (v : Point n m) : v ∈ points n m :=
  List.mem_ofFn.mpr ⟨v.index, v.ofIndex_index⟩

theorem fixes_points {a : SignedPerm n m}
    (h : ∀ v ∈ points n m, (pointAction n m).Fixes v a) : a = (group n m).one :=
  faithful fun v => (h v (mem_points v)).trans ((pointAction n m).act_one v).symm

/-- Write the tagged action as a bijection of a single initial segment. -/
def dense (a : SignedPerm n m) : Perm (n + m + 2) where
  push i := ((pointAction n m).act (Point.ofIndex i) a).index
  pull i := ((pointAction n m).act (Point.ofIndex i) ((group n m).inv a)).index
  pull_push i := by
    rw [Point.ofIndex_index, RightAction.act_mul, Group.mul_inv, RightAction.act_one,
      Point.index_ofIndex]
  push_pull i := by
    rw [Point.ofIndex_index, RightAction.act_mul, Group.inv_mul, RightAction.act_one,
      Point.index_ofIndex]

theorem dense_index (a : SignedPerm n m) (v : Point n m) :
    (dense a).push v.index = ((pointAction n m).act v a).index := by
  simp only [dense, Point.ofIndex_index]

theorem dense_one (n m : Nat) : dense (group n m).one = Perm.one (n + m + 2) := by
  apply Perm.ext
  intro i
  simp only [dense, RightAction.act_one, Point.index_ofIndex, Perm.one, id]

theorem dense_mul (a b : SignedPerm n m) :
    dense ((group n m).mul a b) = (dense a).mul (dense b) := by
  apply Perm.ext
  intro i
  simp only [Perm.mul, dense, Point.ofIndex_index, RightAction.act_mul]

theorem dense_inv (a : SignedPerm n m) : dense ((group n m).inv a) = (dense a).inv :=
  Perm.ext fun _ => rfl

def images (a : SignedPerm n m) : List Nat := (dense a).table

theorem images_perm (a : SignedPerm n m) : (images a).Perm (List.range (n + m + 2)) :=
  (dense a).table_perm

theorem images_index (a : SignedPerm n m) (v : Point n m) :
    (images a)[v.index.val]? = some ((pointAction n m).act v a).index.val := by
  rw [images, Perm.get_table, dense_index]

theorem images_one (n m : Nat) : images (group n m).one = List.range (n + m + 2) := by
  apply List.ext_getElem (images_perm _).length_eq
  intro i hi hj
  simp only [images, dense_one, Perm.table, tabulate, List.getElem_ofFn, Perm.one, id,
    List.getElem_range]

/-- The `then` convention looks up the image under `a`, then under `b`. -/
theorem images_mul (a b : SignedPerm n m) (i : Fin (n + m + 2)) :
    (images ((group n m).mul a b))[i.val]? =
      (images a)[i.val]?.bind (fun j => (images b)[j]?) := by
  rw [images, dense_mul, Perm.get_table, images, Perm.get_table, Option.bind_some,
    images, Perm.get_table]
  rfl

theorem images_inv (a : SignedPerm n m) (i : Fin (n + m + 2)) :
    (images a)[i.val]?.bind (fun j => (images ((group n m).inv a))[j]?) = some i.val := by
  rw [← images_mul, Group.mul_inv, images_one, List.getElem?_range i.isLt]

theorem images_injective (n m : Nat) : Function.Injective (images (n := n) (m := m)) := by
  intro a b eq
  apply faithful
  intro v
  have ha := images_index a v
  rw [eq, images_index] at ha
  exact Function.LeftInverse.injective Point.ofIndex_index (Fin.ext (Option.some.inj ha.symm))

/-! ## Validated generators and their dense images -/

/-- Position entries are sources indexed by output. Only this table needs inversion. -/
def encode (hg : g.Valid n m) : SignedPerm n m :=
  ⟨(Perm.ofTable hg.1).inv, Perm.ofTable hg.2, g.negative⟩

def decode (a : SignedPerm n m) : Generator :=
  ⟨a.negative, a.position.inv.table, a.label.table⟩

theorem decode_valid (a : SignedPerm n m) : (decode a).Valid n m :=
  ⟨a.position.inv.table_perm, a.label.table_perm⟩

theorem decode_encode (hg : g.Valid n m) : decode (encode hg) = g := by
  change Generator.mk g.negative (Perm.ofTable hg.1).table (Perm.ofTable hg.2).table = g
  rw [Perm.table_ofTable, Perm.table_ofTable]

theorem encode_decode (a : SignedPerm n m) : encode (decode_valid a) = a := by
  change SignedPerm.mk (Perm.ofTable a.position.inv.table_perm).inv
    (Perm.ofTable a.label.table_perm) a.negative = a
  rw [Perm.ofTable_table, Perm.ofTable_table]
  rfl

theorem encode_injective {h : Generator} (hg : g.Valid n m) (hh : h.Valid n m)
    (eq : encode hg = encode hh) : g = h :=
  (decode_encode hg).symm.trans ((congrArg decode eq).trans (decode_encode hh))

/-- Keep the original order and multiplicities of generator indices. -/
def encodeAll {gs : List Generator} (valid : ∀ g ∈ gs, g.Valid n m) : List (SignedPerm n m) :=
  gs.pmap (fun _ hg => encode hg) valid

theorem decode_encodeAll {gs : List Generator} (valid : ∀ g ∈ gs, g.Valid n m) :
    (encodeAll valid).map decode = gs := by
  simp only [encodeAll, List.map_pmap, decode_encode, List.pmap_eq_map]
  exact List.map_id gs

/-- Every assignment `images[input] = output` in the position loop. -/
theorem encode_position (hg : g.Valid n m) (j : Fin n) :
    (images (encode hg))[g.positions[j.val]'(Nat.lt_of_lt_of_eq j.isLt hg.positions_length.symm)]? =
      some j.val := by
  have hit := images_index (encode hg) (.position ((encode hg).position.pull j))
  change (images (encode hg))[((encode hg).position.pull j).val]? =
    some ((encode hg).position.push ((encode hg).position.pull j)).val at hit
  rw [Perm.push_pull] at hit
  exact hit

theorem encode_label (hg : g.Valid n m) (j : Fin m) :
    (images (encode hg))[n + j.val]? =
      some (n + g.labels[j.val]'(Nat.lt_of_lt_of_eq j.isLt hg.labels_length.symm)) :=
  images_index (encode hg) (.label j)

theorem encode_sign (hg : g.Valid n m) :
    (images (encode hg))[n + m]? = some (n + m + g.negative.toNat) ∧
    (images (encode hg))[n + m + 1]? = some (n + m + (1 - g.negative.toNat)) := by
  have lo := images_index (encode hg) (.sign false)
  have hi := images_index (encode hg) (.sign true)
  change (images (encode hg))[n + m]? = some (n + m + (false ^^ g.negative).toNat) at lo
  change (images (encode hg))[n + m + 1]? = some (n + m + (true ^^ g.negative).toNat) at hi
  rw [Bool.false_xor] at lo
  rw [show (true ^^ g.negative).toNat = 1 - g.negative.toNat by cases g.negative <;> rfl] at hi
  exact ⟨lo, hi⟩

/-- On the embedded subgroup the inverse table, offset subtraction and sign
comparison implement the three parts of decoding. -/
theorem decode_images (a : SignedPerm n m) :
    (∀ i : Fin n, (images a)[i.val]?.bind (fun j => (decode a).positions[j]?) = some i.val) ∧
    (∀ j : Fin m, (images a)[n + j.val]?.map (· - n) = (decode a).labels[j.val]?) ∧
    decide ((images a)[n + m]? ≠ some (n + m)) = (decode a).negative := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hi : (images a)[i.val]? = some (a.position.push i).val :=
      images_index a (.position i)
    rw [hi, Option.bind_some, decode, Perm.get_table]
    exact congrArg (fun k : Fin n => some k.val) (a.position.pull_push i)
  · intro j
    have hj : (images a)[n + j.val]? = some (n + (a.label.push j).val) :=
      images_index a (.label j)
    rw [hj, Option.map_some, Nat.add_sub_cancel_left, decode, Perm.get_table]
  · have hs : (images a)[n + m]? = some (n + m + (false ^^ a.negative).toNat) :=
      images_index a (.sign false)
    rw [hs, Bool.false_xor]
    change decide (some (n + m + a.negative.toNat) ≠ some (n + m)) = a.negative
    cases a.negative <;> simp

/-! ## Agreement with the list action -/

def readState (hs : ValidWord n m s.1) : (Fin n → Fin m) × Bool := (readWord hs, s.2)

def writeState (z : (Fin n → Fin m) × Bool) : State := (tabulate z.1, z.2)

theorem write_read (hs : ValidWord n m s.1) : writeState (readState hs) = s :=
  Prod.ext (tabulate_read hs) rfl

/-- At each output index the typed action selects exactly the two validated lookups. -/
theorem step_getElem (hg : g.Valid n m) (hs : ValidWord n m s.1) (j : Fin n) :
    (g.step s).1[j.val]'(Nat.lt_of_lt_of_eq j.isLt (hg.step_length s).symm) =
      ((wordAction n m).act (readWord hs) (encode hg) j).val :=
  hg.step_getElem hs j.isLt

theorem read_step (hg : g.Valid n m) (hs : ValidWord n m s.1) :
    readState (hg.step_valid hs) = (stateAction n m).act (readState hs) (encode hg) :=
  Prod.ext (funext fun j => Fin.ext (step_getElem hg hs j)) (g.step_sign s)

theorem step_eq (hg : g.Valid n m) (hs : ValidWord n m s.1) :
    g.step s = writeState ((stateAction n m).act (readState hs) (encode hg)) :=
  (write_read (hg.step_valid hs)).symm.trans (congrArg writeState (read_step hg hs))

theorem decode_step (a : SignedPerm n m) (hs : ValidWord n m s.1) :
    (decode a).step s = writeState ((stateAction n m).act (readState hs) a) := by
  rw [step_eq (decode_valid a) hs, encode_decode]

theorem step_one (hs : ValidWord n m s.1) : (decode (group n m).one).step s = s := by
  rw [decode_step _ hs, RightAction.act_one, write_read]

theorem step_mul (a b : SignedPerm n m) (hs : ValidWord n m s.1) :
    (decode ((group n m).mul a b)).step s = (decode b).step ((decode a).step s) := by
  rw [decode_step _ hs, decode_step b ((decode_valid a).step_valid hs),
    read_step (decode_valid a) hs, encode_decode, RightAction.act_mul]

/-- Word equality for executable orbit searches is ordinary list equality. -/
def validWordAction (n m : Nat) :
    RightAction (group n m) {x : Word // ValidWord n m x} where
  act x a := ⟨tabulate ((wordAction n m).act (readWord x.property) a), tabulate_valid _⟩
  act_one x := Subtype.ext (tabulate_read x.property)
  act_mul x a b := by
    apply Subtype.ext
    simp only [read_tabulate, RightAction.act_mul]

theorem act_encode (hg : g.Valid n m) (hs : ValidWord n m s.1) :
    ((validWordAction n m).act ⟨s.1, hs⟩ (encode hg)).val = (g.step s).1 :=
  congrArg Prod.fst (step_eq hg hs).symm

theorem fixes_iff (a : SignedPerm n m) (hs : ValidWord n m s.1) :
    (validWordAction n m).Fixes ⟨s.1, hs⟩ a ↔ ((decode a).step s).1 = s.1 := by
  rw [RightAction.Fixes, decode_step a hs]
  constructor
  · exact fun h => congrArg Subtype.val h
  · intro h
    apply Subtype.ext
    exact h

/-! ## Original generator indices and generated subgroups -/

open Schreier

/-- A valid list state carries an executable action with decidable equality. -/
def validStateAction (n m : Nat) :
    RightAction (group n m) {s : State // ValidWord n m s.1} where
  act s a := ⟨(decode a).step s.val, (decode_valid a).step_valid s.property⟩
  act_one s := Subtype.ext (step_one s.property)
  act_mul s a b := Subtype.ext (step_mul a b s.property).symm

private theorem walk_decode (S : List (SignedPerm n m)) (hs : ValidWord n m s.1)
    (path : List Nat) :
    walk ((S.map decode).map Generator.step) s path =
      (evalWord (group n m) S path).map (fun a => (decode a).step s) := by
  induction path generalizing s with
  | nil => exact congrArg some (step_one hs).symm
  | cons i path ih =>
    rw [walk, List.getElem?_map, List.getElem?_map, evalWord]
    cases S[i]? with
    | none => rfl
    | some a =>
      simp only [Option.map_some, Option.bind_some, ih ((decode_valid a).step_valid hs)]
      cases evalWord (group n m) S path with
      | none => rfl
      | some b => exact congrArg some (step_mul a b hs).symm

/-- The same index path produces the same signed state, or fails on both sides. -/
theorem walk_encodeAll {gs : List Generator} (valid : ∀ g ∈ gs, g.Valid n m)
    (hs : ValidWord n m s.1) (path : List Nat) :
    walk (gs.map Generator.step) s path =
      (evalWord (group n m) (encodeAll valid) path).map (fun a => (decode a).step s) := by
  simpa only [decode_encodeAll] using walk_decode (encodeAll valid) hs path

variable {p : Problem} {c : Certificate}

/-- A forward orbit of signed list states equals the entire generated subgroup orbit.
No generator list needs to contain inverses. -/
theorem signed_orbit_iff (hp : p.Valid) (t : State) :
    Reach p.steps p.root t ↔ ∃ a, Generated (group p.n p.m) (encodeAll hp.2) a ∧
      (decode a).step p.root = t := by
  constructor
  · intro ht
    obtain ⟨path, follows⟩ := Existence.follows_of_reach ht
    have eq := walk_iff.mpr follows
    rw [Problem.steps, walk_encodeAll hp.2 (s := p.root) hp.1, Option.map_eq_some_iff] at eq
    obtain ⟨a, ha, hit⟩ := eq
    exact ⟨a, evalWord_generated ha, hit⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨_, _, cover⟩ := Existence.reach_cover hp
    obtain ⟨_, xs, tree, closed⟩ := Existence.closed_tree cover
    have ex := (checkOrbit_exact (checkOrbit_complete tree closed)).2
    have valid (s : State) (hs : s ∈ xs) := hp.reachable ((ex s).mp hs)
    let ys := xs.attachWith (fun s => ValidWord p.n p.m s.1) valid
    have nd : ys.Nodup := by
      apply (List.pairwise_pmap valid).mpr
      exact tree.nodup.imp fun ne _ _ h => ne (congrArg Subtype.val h)
    have into : ∀ v ∈ ys, ∀ b ∈ encodeAll hp.2, (validStateAction p.n p.m).act v b ∈ ys := by
      intro v hv b hb
      have mem : decode b ∈ p.generators := decode_encodeAll hp.2 ▸ List.mem_map_of_mem hb
      exact (List.mem_attachWith valid _).mpr
        (closed _ ((List.mem_attachWith valid _).mp hv) _ (List.mem_map_of_mem mem))
    have root : ⟨p.root, hp.1⟩ ∈ ys :=
      (List.mem_attachWith valid _).mpr (List.mem_of_getElem? tree.first)
    exact (ex _).mp ((List.mem_attachWith valid _).mp (closed_act nd into ha _ root))

/-- Forgetting the sign projects precisely to the unsigned orbit used for stabilisers. -/
theorem unsigned_orbit_iff (hp : p.Valid) (y : {w : Word // ValidWord p.n p.m w}) :
    (∃ b, Reach p.steps p.root (y.val, b)) ↔
      InOrbit (validWordAction p.n p.m) ⟨p.input, hp.1⟩ (encodeAll hp.2) y := by
  have act (a : SignedPerm p.n p.m) :
      ((validWordAction p.n p.m).act ⟨p.input, hp.1⟩ a).val = ((decode a).step p.root).1 :=
    congrArg Prod.fst (decode_step a (s := p.root) hp.1).symm
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨a, ha, hit⟩ := (signed_orbit_iff hp _).mp hb
    exact ⟨a, ha, Subtype.ext ((act a).trans (congrArg Prod.fst hit))⟩
  · rintro ⟨a, ha, hit⟩
    exact ⟨_, (signed_orbit_iff hp _).mpr
      ⟨a, ha, Prod.ext ((act a).symm.trans (congrArg Subtype.val hit)) rfl⟩⟩

/-- A certified zero is equivalent to a negative element in the generated
stabiliser of the input word. The full ambient group would give a vacuous test. -/
theorem zero_iff (v : Verified p c) :
    c.claim.sign = .zero ↔ ∃ a, Generated (group p.n p.m) (encodeAll v.valid.2) a ∧
      (validWordAction p.n p.m).Fixes ⟨p.input, v.valid.1⟩ a ∧ a.negative = true := by
  rw [v.zero_iff, signed_orbit_iff v.valid]
  apply exists_congr
  intro a
  have fix : (validWordAction p.n p.m).Fixes ⟨p.input, v.valid.1⟩ a ↔
      ((decode a).step p.root).1 = p.input := fixes_iff a (s := p.root) v.valid.1
  rw [fix]
  have sign : ((decode a).step p.root).2 = a.negative := Bool.false_xor _
  exact and_congr_right' ⟨fun h => ⟨congrArg Prod.fst h, sign.symm.trans (congrArg Prod.snd h)⟩,
    fun h => Prod.ext h.1 (sign.trans h.2)⟩

/-- Scanning the decoded generators suffices for any exact stabiliser generating list.
For example, `Schreier.fromTree_exact` supplies the premise for a checked unsigned tree. -/
theorem odd_stabiliser_iff (v : Verified p c) {U : List (SignedPerm p.n p.m)}
    (exactU : ∀ a, Generated (group p.n p.m) U a ↔
      Generated (group p.n p.m) (encodeAll v.valid.2) a ∧
      (validWordAction p.n p.m).Fixes ⟨p.input, v.valid.1⟩ a) :
    ((U.map decode).find? Generator.negative).isSome = true ↔ c.claim.sign = .zero := by
  rw [List.find?_isSome, zero_iff v]
  constructor
  · rintro ⟨g, hg, neg⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
    obtain ⟨gen, fix⟩ := (exactU a).mp (.gen ha)
    exact ⟨a, gen, fix, neg⟩
  · rintro ⟨a, gen, fix, neg⟩
    apply Decidable.byContradiction
    intro absent
    have pos : ∀ b, Generated (group p.n p.m) U b → b.negative = false := by
      intro b hb
      induction hb with
      | one => rfl
      | @gen b hb =>
        exact Bool.eq_false_iff.mpr fun h => absent ⟨decode b, List.mem_map_of_mem hb, h⟩
      | mul _ _ ih ik => rw [negative_mul, ih, ik, Bool.xor_false]
      | inv _ ih => exact ih
    exact Bool.false_ne_true ((pos a ((exactU a).mpr ⟨gen, fix⟩)).symm.trans neg)

/-! ## Kernel-checked examples -/

namespace Examples

private def cycle : Generator := ⟨true, [1, 2, 0], [1, 2, 3, 0]⟩
private def swap : Generator := ⟨true, [0, 2, 1], [1, 0, 2, 3]⟩

/-- Neither cycle is self-inverse. The two generators do not commute. -/
private theorem directions :
    let a := encode (by unfold Generator.Valid; decide +kernel : cycle.Valid 3 4)
    let b := encode (by unfold Generator.Valid; decide +kernel : swap.Valid 3 4)
    images a = [2, 0, 1, 4, 5, 6, 3, 8, 7] ∧
    decode ((group 3 4).mul a b) = ⟨false, [1, 0, 2], [0, 2, 3, 1]⟩ ∧
    (group 3 4).mul a b ≠ (group 3 4).mul b a ∧
    (decode ((group 3 4).mul a b)).step ([0, 0, 2], false) = ([0, 0, 3], false) := by
  decide +kernel

/-- Every label is unused here. Their cycle still moves three auxiliary points. -/
private theorem unused :
    let g : Generator := ⟨false, [], [1, 2, 0]⟩
    let a := encode (by unfold Generator.Valid; decide +kernel : g.Valid 0 3)
    (decode a).step ([], true) = ([], true) ∧ a ≠ (group 0 3).one ∧
    images a = [1, 2, 0, 3, 4] := by
  decide +kernel

/-- With both ordinary blocks empty there are still two distinct sign points. -/
private theorem empty :
    let a : SignedPerm 0 0 := ⟨Perm.one 0, Perm.one 0, true⟩
    images a = [1, 0] ∧ (decode a).step ([], false) = ([], true) := by
  decide +kernel

end Examples

end Canon.Embedding
