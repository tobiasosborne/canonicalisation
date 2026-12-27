import Canon.Existence
import Canon.Schreier
import Canon.Signed

/-!
# Signed port permutations on mate words

Port numbers are local to a fixed layout. A word records both ends of each
internal pair and the attachment of each individually named external leg.
The caller supplies the allowed moves in order, including their sign bits.
-/

namespace Canon.Network

/-- Every internal entry has a distinct reciprocal mate. External name
`j < f` occurs at exactly one port, encoded by the label `n + j`. -/
structure WellFormed (n f : Nat) (x : Word) : Prop where
  valid : ValidWord n (n + f) x
  paired : ∀ i j : Nat, j < n → x[i]? = some j → i ≠ j ∧ x[j]? = some i
  external : ∀ j, j < f → ∃ i : Nat, x[i]? = some (n + j) ∧
    ∀ k : Nat, x[k]? = some (n + j) → k = i

/-- A signed pushforward on the first `n` naturals, extended by the identity. -/
structure Move (n : Nat) where
  push : Nat → Nat
  pull : Nat → Nat
  negative : Bool
  pull_push : ∀ i, pull (push i) = i
  push_pull : ∀ i, push (pull i) = i
  fixed : ∀ i, n ≤ i → push i = i

variable {n f : Nat} {s t u : State} {x y : Word} {g h : Move n}

/-- Bounding the number of names before iterating avoids scanning a huge
declared alphabet on a short input. -/
theorem WellFormed.external_bound (hx : WellFormed n f x) : f ≤ n := by
  have sub : List.range' n f ⊆ x := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp ha
    obtain ⟨_, hit, _⟩ := hx.external j hj
    simpa using List.mem_of_getElem? hit
  simpa [hx.valid.1] using (List.nodup_range' 1).length_le_of_subset sub

/-- The generic word validator alone does not test the matching constraints. -/
def checkWellFormed (n f : Nat) (x : Word) : Bool :=
  validInput n (n + f) x [] && decide (f ≤ n) &&
  decide (∀ i : Nat, ∀ hi : i < x.length, x[i] < n → i ≠ x[i] ∧ x[x[i]]? = some i) &&
  decide (∀ j : Nat, j < f → ∃ i : Nat, i < x.length ∧ x[i]? = some (n + j) ∧
    ∀ k : Nat, k < x.length → x[k]? = some (n + j) → k = i)

theorem checkWellFormed_iff : checkWellFormed n f x = true ↔ WellFormed n f x := by
  simp only [checkWellFormed, Bool.and_eq_true, validInput_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨valid, _⟩, _⟩, pairs⟩, ext⟩
    refine ⟨valid, ?_, ?_⟩
    · intro i j hj hit
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hit
      exact pairs i hi hj
    · intro j hj
      obtain ⟨i, _, hit, uniq⟩ := ext j hj
      exact ⟨i, hit, fun k hk => uniq k (List.getElem?_eq_some_iff.mp hk).choose hk⟩
  · intro hx
    refine ⟨⟨⟨⟨hx.valid, by simp⟩, hx.external_bound⟩, ?_⟩, ?_⟩
    · exact fun i hi hj => hx.paired i _ hj (List.getElem?_eq_getElem hi)
    · intro j hj
      obtain ⟨i, hit, uniq⟩ := hx.external j hj
      exact ⟨i, (List.getElem?_eq_some_iff.mp hit).choose, hit, fun k _ => uniq k⟩

/-- Incidence of an unordered internal wire at its two endpoints. -/
def Linked (x : Word) (i j : Nat) : Prop := x[i]? = some j ∧ x[j]? = some i

theorem WellFormed.linked_iff (hx : WellFormed n f x) {i j : Nat} (hj : j < n) :
    Linked x i j ↔ x[i]? = some j :=
  ⟨And.left, fun hit => ⟨hit, (hx.paired _ _ hj hit).2⟩⟩

namespace Move

/-- Construct the inverse from a forward table. The proof checks the entire
table, including its length, range and absence of duplicate entries. -/
def ofTable (xs : List Nat) (perm : xs.Perm (List.range n)) (negative : Bool) : Move n where
  push i := xs[i]?.getD i
  pull i := if i < n then xs.idxOf i else i
  negative := negative
  pull_push i := by
    have len := perm.length_eq.trans List.length_range
    by_cases hi : i < n
    · have lt := Nat.lt_of_lt_of_eq hi len.symm
      have bound := List.mem_range.mp (perm.subset (List.getElem_mem lt))
      simp only [List.getElem?_eq_getElem lt, Option.getD_some, ite_eq_left bound]
      exact (perm.nodup_iff.mpr List.nodup_range).idxOf_getElem i lt
    · simp [List.getElem?_eq_none (show xs.length ≤ i by omega), hi]
  push_pull i := by
    by_cases hi : i < n
    · have mem := perm.mem_iff.mpr (List.mem_range.mpr hi)
      have lt := List.idxOf_lt_length_of_mem mem
      simp only [ite_eq_left hi, List.getElem?_eq_getElem lt, Option.getD_some,
        List.getElem_idxOf lt]
    · have len := perm.length_eq.trans List.length_range
      simp [hi, List.getElem?_eq_none (show xs.length ≤ i by omega)]
  fixed i hi := by
    have len := perm.length_eq.trans List.length_range
    simp [List.getElem?_eq_none (show xs.length ≤ i by omega)]

theorem injective (g : Move n) : Function.Injective g.push :=
  Function.LeftInverse.injective g.pull_push

theorem pull_fixed (g : Move n) (i : Nat) (hi : n ≤ i) : g.pull i = i :=
  g.injective ((g.push_pull i).trans (g.fixed i hi).symm)

theorem push_lt (g : Move n) {i k : Nat} (hk : n ≤ k) : g.push i < k ↔ i < k := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro hi
    rw [g.fixed i (by omega)] at h
    omega
  · intro h
    apply Decidable.byContradiction
    intro hi
    have eq := g.pull_fixed (g.push i) (by omega)
    rw [g.pull_push] at eq
    omega

theorem ext (he : g.negative = h.negative) (hp : ∀ i, g.push i = h.push i) : g = h := by
  have hq : g.pull = h.pull := by
    funext i
    apply h.injective
    rw [← hp, g.push_pull, h.push_pull]
  have eq := funext hp
  cases g
  cases h
  congr

def one (n : Nat) : Move n :=
  ⟨id, id, false, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- Products act in written order. -/
def mul (g h : Move n) : Move n where
  push i := h.push (g.push i)
  pull i := g.pull (h.pull i)
  negative := g.negative ^^ h.negative
  pull_push i := by rw [h.pull_push, g.pull_push]
  push_pull i := by rw [g.push_pull, h.push_pull]
  fixed i hi := by rw [g.fixed i hi, h.fixed i hi]

def inv (g : Move n) : Move n :=
  ⟨g.pull, g.push, g.negative, g.push_pull, g.pull_push, g.pull_fixed⟩

def group (n : Nat) : Composition.Group (Move n) where
  one := one n
  mul := mul
  inv := inv
  mul_assoc _ _ _ := ext (Bool.xor_assoc _ _ _) (fun _ => rfl)
  one_mul _ := ext (Bool.false_xor _) (fun _ => rfl)
  mul_one _ := ext (Bool.xor_false _) (fun _ => rfl)
  inv_mul g := ext (Bool.xor_self _) g.push_pull
  mul_inv g := ext (Bool.xor_self _) g.pull_push

theorem table_perm (g : Move n) {k : Nat} (hk : n ≤ k) :
    ((List.range k).map g.push).Perm (List.range k) := by
  have distinct : ((List.range k).map g.push).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun ne eq => ne (g.injective eq)) List.nodup_range
  apply (List.perm_ext_iff_of_nodup distinct List.nodup_range).mpr
  intro i
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact (g.push_lt hk).mpr hj
  · exact fun hi => ⟨g.pull i, (g.inv.push_lt hk).mpr hi, g.push_pull i⟩

def compile (f : Nat) (g : Move n) : Generator where
  negative := g.negative
  positions := (List.range n).map g.pull
  labels := (List.range (n + f)).map g.push

theorem compile_valid (g : Move n) (f : Nat) : (g.compile f).Valid n (n + f) :=
  ⟨g.inv.table_perm (Nat.le_refl n), g.table_perm (Nat.le_add_right n f)⟩

theorem compile_injective (n f : Nat) : Function.Injective (compile (n := n) f) := by
  intro g h eq
  apply ext (congrArg Generator.negative eq)
  intro i
  by_cases hi : i < n
  · exact List.map_inj_left.mp (congrArg Generator.labels eq) i
      (List.mem_range.mpr (Nat.lt_add_right f hi))
  · rw [g.fixed i (by omega), h.fixed i (by omega)]

theorem position (g : Move n) (f : Nat) {i : Nat} (hi : i < n) :
    (g.compile f).positions[g.push i]? = some i := by
  simp only [compile, List.getElem?_map, List.getElem?_range
    ((g.push_lt (Nat.le_refl n)).mpr hi), Option.map_some, g.pull_push]

theorem label (g : Move n) {i : Nat} (hi : i < n + f) :
    (g.compile f).labels[i]? = some (g.push i) := by
  simp only [compile, List.getElem?_map, List.getElem?_range hi, Option.map_some]

theorem external_label (g : Move n) {j : Nat} (hj : j < f) :
    (g.compile f).labels[n + j]? = some (n + j) := by
  rw [g.label (by omega), g.fixed _ (Nat.le_add_right n j)]

theorem ofTable_labels (xs : List Nat) (perm : xs.Perm (List.range n))
    (negative : Bool) (f : Nat) :
    ((ofTable xs perm negative).compile f).labels = xs ++ (List.range f).map (n + ·) := by
  simp only [compile, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.ext_getElem (by simp [perm.length_eq])
    intro i hi hx
    rw [List.getElem_map, List.getElem_range]
    exact congrArg (fun z => Option.getD z i) (List.getElem?_eq_getElem hx)
  · exact List.map_inj_left.mpr fun i _ =>
      (ofTable xs perm negative).fixed _ (Nat.le_add_right n i)

/-- Incidence specification independent of the word checker. -/
def Maps (g : Move n) (x y : Word) : Prop :=
  ∀ i j, y[g.push i]? = some (g.push j) ↔ x[i]? = some j

/-- Equivalently, preserve and reflect unordered wires and each named attachment. -/
theorem maps_iff_wires (hx : WellFormed n f x) (hy : WellFormed n f y) :
    g.Maps x y ↔
      (∀ i j, Linked y (g.push i) (g.push j) ↔ Linked x i j) ∧
      (∀ i j, y[g.push i]? = some (n + j) ↔ x[i]? = some (n + j)) := by
  constructor
  · intro h
    refine ⟨fun i j => and_congr (h i j) (h j i), ?_⟩
    intro i j
    simpa only [g.fixed _ (Nat.le_add_right n j)] using h i (n + j)
  · rintro ⟨pairs, names⟩ i j
    by_cases hj : j < n
    · rw [← hx.linked_iff hj, ← hy.linked_iff ((g.push_lt (Nat.le_refl n)).mpr hj)]
      exact pairs i j
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hj)
      rw [g.fixed _ (Nat.le_add_right n k)]
      exact names i k

/-- The sign and all incidences must be witnessed by the same move. -/
structure Transports (g : Move n) (s t : State) : Prop where
  sign : t.2 = (s.2 ^^ g.negative)
  incidence : g.Maps s.1 t.1

theorem transports_iff {b : Bool} :
    g.Transports (x, false) (y, b) ↔ g.Maps x y ∧ g.negative = b :=
  ⟨fun a => ⟨a.incidence, (Bool.false_xor _).symm.trans a.sign.symm⟩,
   fun a => ⟨a.2.symm.trans (Bool.false_xor _).symm, a.1⟩⟩

theorem Transports.external_iff (a : g.Transports s t) (i j : Nat) :
    t.1[g.push i]? = some (n + j) ↔ s.1[i]? = some (n + j) := by
  have hit := a.incidence i (n + j)
  rw [g.fixed _ (Nat.le_add_right n j)] at hit
  exact hit

theorem Transports.unique (a : g.Transports s t) (b : g.Transports s u) : t = u := by
  refine Prod.ext (List.ext_getElem? fun i => Option.ext fun j => ?_) (a.sign.trans b.sign.symm)
  have same := (a.incidence (g.pull i) (g.pull j)).trans
    (b.incidence (g.pull i) (g.pull j)).symm
  rwa [g.push_pull, g.push_pull] at same

theorem Transports.refl (n : Nat) (s : State) : (one n).Transports s s :=
  ⟨(Bool.xor_false _).symm, fun _ _ => Iff.rfl⟩

theorem Transports.mul (a : g.Transports s t) (b : h.Transports t u) :
    (g.mul h).Transports s u := by
  refine ⟨?_, fun i j => (b.incidence (g.push i) (g.push j)).trans (a.incidence i j)⟩
  rw [b.sign, a.sign, Bool.xor_assoc]
  rfl

/-- Every lookup at a moved port sees the pushed label. The equality also
holds out of bounds, where both sides are absent. -/
theorem step_lookup (g : Move n) (hs : ValidWord n (n + f) s.1) (i : Nat) :
    ((g.compile f).step s).1[g.push i]? = s.1[i]?.map g.push := by
  by_cases hi : i < n
  · have lt := Nat.lt_of_lt_of_eq hi hs.1.symm
    have bound := hs.2 _ (List.getElem_mem lt)
    simp only [Generator.step, List.getElem?_map, g.position f hi,
      List.getElem?_eq_getElem lt, Option.map_some, Option.getD_some, g.label bound]
  · have hlt : n ≤ g.push i := Nat.not_lt.mp (mt (g.push_lt (Nat.le_refl n)).mp hi)
    rw [List.getElem?_eq_none (Nat.le_trans (Nat.le_of_eq ((g.compile_valid f).step_length s)) hlt),
      List.getElem?_eq_none (show s.1.length ≤ i by have := hs.1; omega)]
    rfl

theorem step_getElem (g : Move n) (hs : ValidWord n (n + f) s.1) {i : Nat} (hi : i < n) :
    ((g.compile f).step s).1[g.push i]'(Nat.lt_of_lt_of_eq
      ((g.push_lt (Nat.le_refl n)).mpr hi) ((g.compile_valid f).step_length s).symm) =
    g.push (s.1[i]'(Nat.lt_of_lt_of_eq hi hs.1.symm)) := by
  have lookup := g.step_lookup hs i
  rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_eq hi hs.1.symm), Option.map_some] at lookup
  exact (List.getElem?_eq_some_iff.mp lookup).choose_spec

theorem step_transports (g : Move n) (hs : ValidWord n (n + f) s.1) :
    g.Transports s ((g.compile f).step s) := by
  refine ⟨rfl, ?_⟩
  intro i j
  rw [g.step_lookup hs, Option.map_eq_some_iff]
  constructor
  · rintro ⟨a, ha, eq⟩
    exact g.injective eq ▸ ha
  · exact fun hit => ⟨j, hit, rfl⟩

theorem step_iff (g : Move n) (hs : ValidWord n (n + f) s.1) :
    (g.compile f).step s = t ↔ g.Transports s t :=
  ⟨fun eq => eq ▸ g.step_transports hs, fun a => (g.step_transports hs).unique a⟩

theorem Transports.wellFormed (a : g.Transports s t) (hs : WellFormed n f s.1) :
    WellFormed n f t.1 := by
  constructor
  · rw [← (g.step_iff hs.valid).mpr a]
    exact (g.compile_valid f).step_valid hs.valid
  · intro i j hj hit
    have src := a.incidence (g.pull i) (g.pull j)
    rw [g.push_pull, g.push_pull] at src
    have lt : g.pull j < n := (g.inv.push_lt (Nat.le_refl n)).mpr hj
    obtain ⟨ne, back⟩ := hs.paired (g.pull i) (g.pull j) lt (src.mp hit)
    have dst := (a.incidence _ _).mpr back
    rw [g.push_pull, g.push_pull] at dst
    exact ⟨fun eq => ne (congrArg g.pull eq), dst⟩
  · intro j hj
    obtain ⟨i, hit, uniq⟩ := hs.external j hj
    refine ⟨g.push i, (a.external_iff i j).mpr hit, ?_⟩
    intro k hk
    have src := a.external_iff (g.pull k) j
    rw [g.push_pull] at src
    rw [← uniq _ (src.mp hk), g.push_pull]

theorem step_wellFormed (g : Move n) (hs : WellFormed n f s.1) :
    WellFormed n f ((g.compile f).step s).1 :=
  (g.step_transports hs.valid).wellFormed hs

theorem step_one (hs : ValidWord n (n + f) s.1) : ((one n).compile f).step s = s :=
  ((one n).step_iff hs).mpr (.refl n s)

theorem step_mul (g h : Move n) (hs : ValidWord n (n + f) s.1) :
    (h.compile f).step ((g.compile f).step s) = ((g.mul h).compile f).step s :=
  ((g.step_transports hs).mul (h.step_transports ((g.compile_valid f).step_valid hs))).unique
    ((g.mul h).step_transports hs)

/-- The unsigned action retains the signed group elements, including odd fixers. -/
def action (n f : Nat) : Composition.RightAction (group n) {x : Word // WellFormed n f x} where
  act x g := ⟨((g.compile f).step (x.val, false)).1,
    g.step_wellFormed (s := (x.val, false)) x.property⟩
  act_one x := Subtype.ext (congrArg Prod.fst (step_one (s := (x.val, false)) x.property.valid))
  act_mul x g h := by
    have eq := congrArg Prod.fst (step_mul g h (s := (x.val, false)) x.property.valid)
    exact Subtype.ext eq

theorem act_iff {a b : {x : Word // WellFormed n f x}} :
    (action n f).act a g = b ↔ g.Maps a.val b.val := by
  constructor
  · rintro rfl
    exact (g.step_transports (s := (a.val, false)) a.property.valid).incidence
  · intro hm
    have eq := (g.step_iff (s := (a.val, false)) a.property.valid).mpr
      (transports_iff.mpr ⟨hm, rfl⟩)
    exact Subtype.ext (congrArg Prod.fst eq)

theorem fixes_iff {a : {x : Word // WellFormed n f x}} :
    (action n f).Fixes a g ↔ g.Maps a.val a.val := act_iff

end Move

/-- The incidence data determine the word, even with no internal wires or no names. -/
theorem WellFormed.ext (hx : WellFormed n f x) (hy : WellFormed n f y)
    (pairs : ∀ i j, Linked y i j ↔ Linked x i j)
    (names : ∀ i j : Nat, y[i]? = some (n + j) ↔ x[i]? = some (n + j)) : x = y := by
  have hm := (Move.maps_iff_wires (g := Move.one n) hx hy).mpr ⟨pairs, names⟩
  have ht := (Move.transports_iff (b := false)).mpr ⟨hm, rfl⟩
  exact congrArg Prod.fst ((Move.Transports.refl n (x, false)).unique ht)

open Schreier

variable {gs : List (Move n)} {path : List Nat} {b : Bool} {c d : Certificate}

def problem (f : Nat) (x : Word) (gs : List (Move n)) : Problem :=
  ⟨n, n + f, x, gs.map (Move.compile f)⟩

theorem problem_valid (hx : ValidWord n (n + f) x) (gs : List (Move n)) :
    (problem f x gs).Valid := by
  refine ⟨hx, ?_⟩
  intro a ha
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp ha
  exact g.compile_valid f

theorem validInput_compile (hx : WellFormed n f x) (gs : List (Move n)) :
    validInput n (n + f) x (gs.map (Move.compile f)) = true :=
  validInput_iff.mpr (problem_valid hx.valid gs)

/-- The unmodified checker follows exactly the supplied indices, including
failure on an out-of-range index. Product evaluation uses port moves only. -/
theorem walk_eq (hs : ValidWord n (n + f) s.1) (gs : List (Move n)) (path : List Nat) :
    walk (problem f x gs).steps s path =
      (evalWord (Move.group n) gs path).map fun g => (g.compile f).step s := by
  induction path generalizing s with
  | nil => exact congrArg some (Move.step_one hs).symm
  | cons i path ih =>
    rw [walk, evalWord]
    have lookup : (problem f x gs).steps[i]? =
        (gs[i]?.map (Move.compile f)).map Generator.step := by
      simp only [Problem.steps, problem, List.getElem?_map]
    rw [lookup]
    cases gs[i]? with
    | none => rfl
    | some g =>
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
      rw [ih ((g.compile_valid f).step_valid hs)]
      cases evalWord (Move.group n) gs path with
      | none => rfl
      | some h => exact congrArg some (g.step_mul h hs)

theorem follows_iff (hs : ValidWord n (n + f) s.1) :
    Follows (problem f x gs).steps s path t ↔
      ∃ g, evalWord (Move.group n) gs path = some g ∧ g.Transports s t := by
  rw [← walk_iff, walk_eq hs, Option.map_eq_some_iff]
  exact exists_congr fun g => and_congr_right' (g.step_iff hs)

theorem reach_iff_path (hs : ValidWord n (n + f) s.1) :
    Reach (problem f x gs).steps s t ↔
      ∃ path g, evalWord (Move.group n) gs path = some g ∧ g.Transports s t :=
  ⟨fun h => (Existence.follows_of_reach h).imp fun _ hp => (follows_iff hs).mp hp,
   fun ⟨_, hp⟩ => ((follows_iff hs).mpr hp).reachable⟩

/-- Rebase at the current word and reset its bit to use the finite-orbit
return theorem. No reverse generator is added to the list. -/
private theorem reverse_reach (hs : ValidWord n (n + f) s.1)
    (ha : Reach (problem f x gs).steps s t) : Reach (problem f x gs).steps t s := by
  obtain ⟨c, ok⟩ := verify_exists (problem f s.1 gs) (problem_valid hs gs)
  have reset : twist s.2 s = (problem f s.1 gs).root := Prod.ext rfl (Bool.xor_self _)
  have ht := Reach.twisted s.2 ha
  rw [reset] at ht
  have back := (verify_iff.mp ok).returnPath ht
  rw [← reset] at back
  have rev := Reach.twisted s.2 back
  have undo (u : State) : twist s.2 (twist s.2 u) = u :=
    Prod.ext rfl (by simp [twist])
  rwa [undo, undo] at rev

theorem generated_reachable (hs : ValidWord n (n + f) s.1)
    (hg : Generated (Move.group n) gs g) :
    Reach (problem f x gs).steps s ((g.compile f).step s) := by
  induction hg generalizing s with
  | one =>
    change Reach _ s (((Move.one n).compile f).step s)
    rw [Move.step_one hs]
    exact .refl
  | gen hm =>
    exact .step .refl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  | @mul g h _ _ ih ik =>
    have path := (ih hs).chain (ik ((g.compile_valid f).step_valid hs))
    rwa [g.step_mul h hs] at path
  | @inv g _ ih =>
    have ht := (g.inv.compile_valid f).step_valid hs
    have path := ih ht
    have undo : g.inv.mul g = Move.one n := (Move.group n).inv_mul g
    rw [g.inv.step_mul g hs, undo, Move.step_one hs] at path
    exact reverse_reach ht path

/-- Signed orbit equality for the generated subgroup, allowing inverses
in the group expression and only forward indices in the checker. -/
theorem reach_iff (hs : ValidWord n (n + f) s.1) :
    Reach (problem f x gs).steps s t ↔
      ∃ g, Generated (Move.group n) gs g ∧ g.Transports s t := by
  constructor
  · intro h
    obtain ⟨_, g, he, ht⟩ := (reach_iff_path hs).mp h
    exact ⟨g, evalWord_generated he, ht⟩
  · rintro ⟨g, hg, ht⟩
    rw [← (g.step_iff hs).mpr ht]
    exact generated_reachable hs hg

theorem orbit_iff (hx : WellFormed n f x) :
    Reach (problem f x gs).steps (problem f x gs).root (y, b) ↔
      ∃ g, Generated (Move.group n) gs g ∧ g.Maps x y ∧ g.negative = b := by
  rw [reach_iff (s := (problem f x gs).root) hx.valid]
  exact exists_congr fun _ => and_congr_right' Move.transports_iff

theorem reachable_wellFormed (hx : WellFormed n f x)
    (hr : Reach (problem f x gs).steps (problem f x gs).root t) :
    WellFormed n f t.1 := by
  obtain ⟨_, _, ht⟩ := (reach_iff (s := (x, false)) hx.valid).mp hr
  exact ht.wellFormed hx

/-- Give each port its own external name to distinguish all signed moves.
Applying the orbit result here recovers a forward word for the element
itself, even when it acts invisibly on the network of interest. -/
theorem generated_iff_path :
    Generated (Move.group n) gs g ↔ ∃ path, evalWord (Move.group n) gs path = some g := by
  refine ⟨?_, fun ⟨_, he⟩ => evalWord_generated he⟩
  intro hg
  let pins : State := ((List.range n).map (n + ·), false)
  have hv : ValidWord n (n + n) pins.1 := by
    refine ⟨by simp [pins], ?_⟩
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    exact Nat.add_lt_add_left (List.mem_range.mp hi) n
  have nd : pins.1.Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun ne eq => ne (Nat.add_left_cancel eq)) List.nodup_range
  have reached := generated_reachable (x := pins.1) hv hg
  obtain ⟨path, h, he, ht⟩ := (reach_iff_path hv).mp reached
  have gt := g.step_transports hv
  suffices h = g from ⟨path, this ▸ he⟩
  apply Move.ext (Bool.xor_right_inj.mp (ht.sign.symm.trans gt.sign))
  intro i
  by_cases hi : i < n
  · have hit : pins.1[i]? = some (n + i) := by
      simp only [pins, List.getElem?_map, List.getElem?_range hi, Option.map_some]
    have moved := (ht.external_iff i i).mpr hit
    have atPort := gt.external_iff (g.pull (h.push i)) i
    rw [g.push_pull] at atPort
    have eq := (nd.getElem?_inj (Nat.lt_of_lt_of_eq hi hv.1.symm)).mp
      (hit.trans (atPort.mp moved).symm)
    exact (g.push_pull _).symm.trans (congrArg g.push eq.symm)
  · rw [g.fixed i (by omega), h.fixed i (by omega)]

/-- Per-element correspondence. Setting `y = x` retains *each* signed
automorphism, even if distinct moves have the same effect on `x`. -/
theorem transport_iff (hx : WellFormed n f x) :
    (∃ path, evalWord (Move.group n) gs path = some g ∧
      Follows (problem f x gs).steps (problem f x gs).root path (y, b)) ↔
    Generated (Move.group n) gs g ∧ g.Maps x y ∧ g.negative = b := by
  constructor
  · rintro ⟨path, he, hp⟩
    obtain ⟨h, hh, ht⟩ := (follows_iff (s := (x, false)) hx.valid).mp hp
    obtain rfl := Option.some.inj (hh.symm.trans he)
    exact ⟨evalWord_generated he, Move.transports_iff.mp ht⟩
  · rintro ⟨hg, ht⟩
    obtain ⟨path, he⟩ := generated_iff_path.mp hg
    exact ⟨path, he, (follows_iff (s := (x, false)) hx.valid).mpr
      ⟨g, he, Move.transports_iff.mpr ht⟩⟩

/-- An accepted image is a well-formed least mate word. All and only the
bits realised by allowed transports to it are reported. -/
theorem answer_exact (hx : WellFormed n f x) (ok : verify (problem f x gs) c = true) :
    WellFormed n f c.claim.image ∧
    (∀ g, Generated (Move.group n) gs g → ∀ y, g.Maps x y → c.claim.image ≤ y) ∧
    (∀ b, c.claim.sign.allows b = true ↔
      ∃ g, Generated (Move.group n) gs g ∧ g.Maps x c.claim.image ∧ g.negative = b) := by
  have answer := (verify_iff.mp ok).answer
  obtain ⟨_, ht⟩ := answer.attained
  exact ⟨reachable_wellFormed hx ht,
    fun g hg y hy => answer.1 (y, g.negative) ((orbit_iff hx).mpr ⟨g, hg, hy, rfl⟩),
    fun b => (answer.2 b).symm.trans (orbit_iff hx)⟩

/-- The two inputs share the layout, the pinned names and the prescribed list. -/
theorem same_image_iff (hx : WellFormed n f x)
    (ok : verify (problem f x gs) c = true) (ok' : verify (problem f y gs) d = true) :
    c.claim.image = d.claim.image ↔ ∃ g, Generated (Move.group n) gs g ∧ g.Maps x y := by
  rw [(verify_iff.mp ok).same_image_iff (verify_iff.mp ok') rfl]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨g, hg, hm, _⟩ := (orbit_iff (y := y) hx).mp hb
    exact ⟨g, hg, hm⟩
  · rintro ⟨g, hg, hm⟩
    exact ⟨g.negative, (orbit_iff hx).mpr ⟨g, hg, hm, rfl⟩⟩

theorem zero_iff (hx : WellFormed n f x) (ok : verify (problem f x gs) c = true) :
    c.claim.sign = .zero ↔
      ∃ g, Generated (Move.group n) gs g ∧ g.Maps x x ∧ g.negative = true :=
  (verify_iff.mp ok).zero_iff.trans (orbit_iff hx)

/-- This tree is for the unsigned mate words. The resulting group elements
keep their signs, including those of moves fixing the entire word. -/
theorem automorphisms_exact {a : {x : Word // WellFormed n f x}}
    {edges : List (Nat × Nat)} {out : List (Move n)}
    (ok : fromTree (Move.action n f) a gs edges = some out) (g : Move n) :
    Generated (Move.group n) out g ↔ Generated (Move.group n) gs g ∧ g.Maps a.val a.val :=
  (fromTree_exact ok g).trans (and_congr_right' Move.fixes_iff)

namespace Examples

theorem matching_checks :
    checkWellFormed 0 0 [] = true ∧ checkWellFormed 0 1 [] = false ∧
    checkWellFormed 1 0 [0] = false ∧ checkWellFormed 3 1 [1, 3, 0] = false ∧
    checkWellFormed 2 2 [2, 2] = false ∧ checkWellFormed 2 1 [1, 0] = false ∧
    checkWellFormed 3 1 [1, 0, 3] = true := by decide +kernel

def rotation : Move 4 := Move.ofTable [1, 2, 0, 3] (by decide +kernel) false
def cyclic : Problem := problem 2 [5, 4, 3, 2] [rotation]
def certificate : Certificate :=
  ⟨[(0, 0), (1, 0)], ⟨[3, 5, 4, 0], .positive, [0], none⟩⟩

theorem cycle_checked :
    rotation.compile 2 = ⟨false, [2, 0, 1, 3], [1, 2, 0, 3, 4, 5]⟩ ∧
    verify cyclic certificate = true ∧
    verify cyclic {certificate with edges := [(0, 0)]} = false ∧
    walk cyclic.steps cyclic.root [1] = none := by
  have valid : validInput cyclic.n cyclic.m cyclic.input cyclic.generators = true :=
    validInput_compile (checkWellFormed_iff.mp (by decide +kernel)) [rotation]
  simp only [verify, valid, Bool.true_and]
  decide +kernel

/-- Exchanging the two pinned attachments is not a rotation. -/
theorem rotations_only :
    ¬ ∃ g, Generated (Move.group 4) [rotation] g ∧ g.Maps [5, 4, 3, 2] [4, 5, 3, 2] := by
  have hx : WellFormed 4 2 [5, 4, 3, 2] := checkWellFormed_iff.mp (by decide +kernel)
  have orbit : checkOrbit cyclic.steps cyclic.root certificate.edges =
      some [([5, 4, 3, 2], false), ([3, 5, 4, 0], false), ([4, 3, 5, 1], false)] := by
    decide +kernel
  rintro ⟨g, hg, hm⟩
  have mem := ((checkOrbit_exact orbit).2 ([4, 5, 3, 2], g.negative)).mpr
    ((orbit_iff hx).mpr ⟨g, hg, hm, rfl⟩)
  simp at mem

theorem odd_empty :
    verify (problem 0 [] [Move.ofTable (n := 0) [] (by decide +kernel) true])
      ⟨[(0, 0)], ⟨[], .zero, [], some [0]⟩⟩ = true := by
  rw [verify, Bool.and_eq_true]
  exact ⟨validInput_compile (checkWellFormed_iff.mp (by decide +kernel)) _, by decide +kernel⟩

def leftSwap : Move 4 := Move.ofTable [1, 0, 2, 3] (by decide +kernel) true
def rightSwap (odd : Bool) : Move 4 := Move.ofTable [0, 1, 3, 2] (by decide +kernel) odd

/-- A negative swap on A, positive exchange of the two vector copies. -/
theorem identical_vectors :
    verify (problem 0 [2, 3, 0, 1] [leftSwap, rightSwap false])
      ⟨[(0, 0), (0, 1), (1, 1)], ⟨[2, 3, 0, 1], .zero, [], some [0, 1]⟩⟩ = true := by
  rw [verify, Bool.and_eq_true]
  exact ⟨validInput_compile (checkWellFormed_iff.mp (by decide +kernel)) _, by decide +kernel⟩

/-- A crossed input with two distinct antisymmetric factors. -/
theorem distinct_factors :
    verify (problem 0 [3, 2, 1, 0] [leftSwap, rightSwap true])
      ⟨[(0, 0)], ⟨[2, 3, 0, 1], .negative, [0], none⟩⟩ = true := by
  rw [verify, Bool.and_eq_true]
  exact ⟨validInput_compile (checkWellFormed_iff.mp (by decide +kernel)) _, by decide +kernel⟩

local instance : DecidableEq (Move n) := fun g h =>
  decidable_of_iff (g.compile 0 = h.compile 0)
    ⟨fun eq => Move.compile_injective n 0 eq, congrArg (Move.compile 0)⟩

def parallel : {x : Word // WellFormed 6 2 x} :=
  ⟨[3, 4, 6, 0, 1, 7], checkWellFormed_iff.mp (by decide +kernel)⟩

def swapLeft : Move 6 := Move.ofTable [1, 0, 2, 3, 4, 5] (by decide +kernel) false
def swapRight : Move 6 := Move.ofTable [0, 1, 2, 4, 3, 5] (by decide +kernel) false
def exchange : Move 6 := swapLeft.mul swapRight

theorem parallel_tree :
    fromTree (Move.action 6 2) parallel [swapLeft, swapRight] [(0, 0)] =
      some [Move.one 6, exchange, Move.one 6, exchange] ∧
    Move.one 6 ≠ exchange := by decide +kernel

/-- Two distinguished vertices with a pinned external leg each. Only
the identity and the simultaneous exchange of both lines are fixers. -/
theorem parallel_exact (g : Move 6) :
    Generated (Move.group 6) [swapLeft, swapRight] g ∧ g.Maps parallel.val parallel.val ↔
      g = Move.one 6 ∨ g = exchange := by
  rw [← automorphisms_exact parallel_tree.1]
  constructor
  · intro hg
    induction hg with
    | one => exact .inl rfl
    | gen hm =>
      simp at hm
      exact hm.elim Or.inl (fun h => h.elim Or.inr id)
    | mul _ _ ih ik =>
      rcases ih with rfl | rfl <;> rcases ik with rfl | rfl <;> decide +kernel
    | inv _ ih => rcases ih with rfl | rfl <;> decide +kernel
  · rintro (rfl | rfl)
    · exact .one
    · exact .gen (by simp)

end Examples

end Canon.Network
