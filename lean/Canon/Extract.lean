import Canon.Verify

/-!
# Extracting a certificate from a discovery tree

The minimum can be updated at each discovery. Only the final one or two
state indices need paths. Reading edges backwards and prepending generator
indices builds these paths in application order.
-/

namespace Canon.Extract

section Paths

private def chase (edges : List (Nat × Nat)) : Nat → Nat → List Nat → Option (List Nat)
  | _, 0, suffix => some suffix
  | 0, _ + 1, _ => none
  | fuel + 1, i + 1, suffix => do
    let (parent, k) ← edges[i]?
    chase edges fuel parent (k :: suffix)

/-- Every parent has smaller index, so the destination index suffices as fuel. -/
def pathTo (edges : List (Nat × Nat)) (i : Nat) : Option (List Nat) :=
  chase edges i i []

variable {α : Type} {gs : List (α → α)} {root x y : α}
  {edges : List (Nat × Nat)} {xs : List α} {i : Nat}

private theorem chase_spec (tree : OrbitTree gs root edges xs)
    {fuel : Nat} (bound : i ≤ fuel) (hi : xs[i]? = some x)
    {suffix : List Nat} (tail : Follows gs x suffix y) :
    ∃ path, chase edges fuel i suffix = some path ∧ Follows gs root path y := by
  induction fuel generalizing i x suffix with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero bound
    obtain rfl := Option.some.inj (hi.symm.trans tree.first)
    exact ⟨suffix, rfl, tail⟩
  | succ fuel ih =>
    cases i with
    | zero =>
      obtain rfl := Option.some.inj (hi.symm.trans tree.first)
      exact ⟨suffix, rfl, tail⟩
    | succ i =>
      obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hi
      rw [tree.length] at lt
      have he := List.getElem?_eq_getElem (Nat.lt_of_succ_lt_succ lt)
      obtain ⟨hp, z, g, hz, hg, child⟩ := tree.edge i _ _ he
      obtain rfl := Option.some.inj (hi.symm.trans child)
      rw [chase, he]
      exact ih (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hp bound)) hz (.cons hg tail)

/-- Reconstruct a transporter to any listed state, even in an unclosed tree. -/
theorem pathTo_spec (tree : OrbitTree gs root edges xs) (hi : xs[i]? = some x) :
    ∃ path, pathTo edges i = some path ∧ Follows gs root path x :=
  chase_spec tree (Nat.le_refl i) hi (.nil _)

end Paths

/-! ## Streaming minimum -/

/-- Indices into the discovery order, one for each parity of the least word. -/
structure Best where
  word : Word
  positive : Option Nat
  negative : Option Nat
  deriving Repr, DecidableEq

namespace Best

def index (s : Best) (b : Bool) : Option Nat :=
  if b then s.negative else s.positive

private def record (s : Best) (i : Nat) (b : Bool) : Best :=
  if b then {s with negative := some i} else {s with positive := some i}

def start (i : Nat) (x : State) : Best :=
  record ⟨x.1, none, none⟩ i x.2

/-- Process the state discovered at index `i`. A strict improvement clears both
old indices. An equal word updates just the index for the incoming parity. -/
def update (s : Best) (i : Nat) (x : State) : Best :=
  match compare x.1 s.word with
  | .lt => start i x
  | .eq => s.record i x.2
  | .gt => s

private def scan (s : Best) (i : Nat) : List State → Best
  | [] => s
  | x :: xs => scan (s.update i x) (i + 1) xs

/-- A missing index rules out the state. A present one locates it exactly. -/
def Slot (xs : List State) (x : State) : Option Nat → Prop
  | none => x ∉ xs
  | some i => xs[i]? = some x

structure Valid (s : Best) (xs : List State) : Prop where
  least : ∀ t ∈ xs, s.word ≤ t.1
  attained : ∃ b, (s.word, b) ∈ xs
  slot : ∀ b, Slot xs (s.word, b) (s.index b)

variable {s : Best} {xs : List State} {x : State}

private theorem word_record (s : Best) (i : Nat) (b : Bool) :
    (s.record i b).word = s.word := by cases b <;> rfl

private theorem index_record (s : Best) (i : Nat) (b c : Bool) :
    (s.record i b).index c = if c = b then some i else s.index c := by
  cases b <;> cases c <;> rfl

private theorem Slot.append {t : State} {o : Option Nat}
    (h : Slot xs t o) (other : t ≠ x) : Slot (xs ++ [x]) t o := by
  cases o with
  | none => simpa [Slot, other] using h
  | some i =>
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp h
    exact (List.getElem?_append_left lt).trans h

/-- Initialisation and the strict improvement case have the same invariant. -/
theorem start_valid (smaller : ∀ t ∈ xs, x.1 < t.1) :
    (start xs.length x).Valid (xs ++ [x]) := by
  obtain ⟨w, b⟩ := x
  refine ⟨?_, ⟨b, ?_⟩, ?_⟩
  · rw [start, word_record, List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨fun t ht => List.le_of_lt (smaller t ht), List.le_refl w⟩
  · simp [start, word_record]
  · intro c
    rw [start, word_record, index_record]
    by_cases same : c = b
    · subst c
      rw [ite_eq_left rfl]
      exact List.getElem?_concat_length
    · have absent : (w, c) ∉ xs := fun h => List.lt_irrefl w (smaller _ h)
      simp [same, index, Slot, absent]

/-- The two index specifications and the minimum hold after every discovery. -/
theorem Valid.update (h : s.Valid xs) (x : State) :
    (s.update xs.length x).Valid (xs ++ [x]) := by
  obtain ⟨w, b⟩ := x
  obtain ⟨a, ha⟩ := h.attained
  rw [Best.update]
  cases cmp : compare w s.word with
  | lt =>
    exact start_valid fun t ht => Std.lt_of_lt_of_le (Std.compare_eq_lt.mp cmp) (h.least t ht)
  | eq =>
    obtain rfl := Std.compare_eq_eq_iff_eq.mp cmp
    refine ⟨?_, ⟨a, ?_⟩, ?_⟩
    · rw [word_record, List.forall_mem_append, List.forall_mem_singleton]
      exact ⟨h.least, List.le_refl _⟩
    · rw [word_record]
      exact List.mem_append_left _ ha
    · intro c
      rw [word_record, index_record]
      split
      · subst c
        exact List.getElem?_concat_length
      · rename_i other
        exact (h.slot c).append (by simp [other])
  | gt =>
    have greater := Std.compare_eq_gt.mp cmp
    refine ⟨?_, ⟨a, List.mem_append_left _ ha⟩, ?_⟩
    · rw [List.forall_mem_append, List.forall_mem_singleton]
      exact ⟨h.least, List.le_of_lt greater⟩
    · exact fun c => (h.slot c).append (by simp [Std.ne_of_lt greater])

private theorem Valid.scan (h : s.Valid xs) (ys : List State) :
    (s.scan xs.length ys).Valid (xs ++ ys) := by
  induction ys generalizing s xs with
  | nil => simpa [Best.scan]
  | cons y ys ih => simpa [Best.scan] using ih (h.update y)

end Best

/-- Read the first state and then visit each further state exactly once. -/
def minimum : List State → Option Best
  | [] => none
  | x :: xs => some ((Best.start 0 x).scan 1 xs)

theorem minimum_spec {xs : List State} (ne : xs ≠ []) :
    ∃ s, minimum xs = some s ∧ s.Valid xs := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    have init := Best.start_valid (xs := []) (x := x) (by simp)
    exact ⟨_, rfl, init.scan xs⟩

/-! ## Certificate assembly -/

/-- In the two-sign case the primary transporter is always positive. -/
def Best.claim (s : Best) (edges : List (Nat × Nat)) : Option Claim :=
  match s.positive, s.negative with
  | none, none => none
  | some i, none => do return ⟨s.word, .positive, ← pathTo edges i, none⟩
  | none, some j => do return ⟨s.word, .negative, ← pathTo edges j, none⟩
  | some i, some j => do
    let path ← pathTo edges i
    let opposite ← pathTo edges j
    return ⟨s.word, .zero, path, some opposite⟩

variable {edges : List (Nat × Nat)} {xs : List State}

theorem Best.Valid.claim_spec {gs : List (State → State)} {root : State} {s : Best}
    (h : s.Valid xs) (tree : OrbitTree gs root edges xs)
    (exactOrbit : ∀ t, t ∈ xs ↔ Reach gs root t) :
    ∃ c, s.claim edges = some c ∧ Witnesses gs root c ∧ Canonical gs root c.image c.sign := by
  have canonical (sign : Sign) (signs : ∀ b, (s.word, b) ∈ xs ↔ sign.allows b = true) :
      Canonical gs root s.word sign :=
    ⟨fun t ht => h.least t ((exactOrbit t).mpr ht),
     fun b => (exactOrbit _).symm.trans (signs b)⟩
  have pos : Slot xs (s.word, false) s.positive := h.slot false
  have neg : Slot xs (s.word, true) s.negative := h.slot true
  unfold Best.claim
  cases hp : s.positive <;> cases hn : s.negative <;>
    rw [hp, Slot] at pos <;> rw [hn, Slot] at neg
  · obtain ⟨b, hb⟩ := h.attained
    cases b <;> contradiction
  · obtain ⟨path, eq, follows⟩ := pathTo_spec tree neg
    refine ⟨⟨s.word, .negative, path, none⟩, by simp [eq], ⟨follows, trivial⟩,
      canonical .negative ?_⟩
    intro b
    cases b <;> simp [Sign.allows, pos, List.mem_of_getElem? neg]
  · obtain ⟨path, eq, follows⟩ := pathTo_spec tree pos
    refine ⟨⟨s.word, .positive, path, none⟩, by simp [eq], ⟨follows, trivial⟩,
      canonical .positive ?_⟩
    intro b
    cases b <;> simp [Sign.allows, List.mem_of_getElem? pos, neg]
  · obtain ⟨path, eq, follows⟩ := pathTo_spec tree pos
    obtain ⟨opposite, eq', follows'⟩ := pathTo_spec tree neg
    refine ⟨⟨s.word, .zero, path, some opposite⟩, by simp [eq, eq'], ⟨follows, follows'⟩,
      canonical .zero ?_⟩
    intro b
    cases b <;> simp [Sign.allows, List.mem_of_getElem? pos, List.mem_of_getElem? neg]

/-- Consume states in discovery order and retain the original discovery edges.
The independent verifier checks the tree, closure and claim. -/
def extract (edges : List (Nat × Nat)) (xs : List State) : Option Certificate := do
  let s ← minimum xs
  return ⟨edges, ← s.claim edges⟩

/-- Extraction from any closed discovery tree succeeds and passes verification. -/
theorem extract_verified {p : Problem} (hp : p.Valid)
    (tree : OrbitTree p.steps p.root edges xs) (closed : OrbitClosed p.steps xs) :
    ∃ c, extract edges xs = some c ∧ verify p c = true := by
  have exactOrbit := (checkOrbit_exact (checkOrbit_complete tree closed)).2
  obtain ⟨s, hs, valid⟩ := minimum_spec (List.ne_nil_of_mem (List.mem_of_getElem? tree.first))
  obtain ⟨claim, hc, paths, answer⟩ := valid.claim_spec tree exactOrbit
  exact ⟨⟨edges, claim⟩, by simp [extract, hs, hc],
    verify_iff.mpr ⟨hp, ⟨xs, tree, exactOrbit⟩, paths, answer⟩⟩

end Canon.Extract
