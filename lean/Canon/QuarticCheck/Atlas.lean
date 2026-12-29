import Canon.QuarticCheck.Global
import Canon.QuarticCheck.Spins

/-!
# Checking a complete atlas

A row gives a multigraph, the order of its symmetry group and the dimension
of its curvature invariants. The checker recomputes both numbers. Distinct
fingerprints separate the rows. The orbit sizes add up to the number of all
matchings only when no diagram is missing. The dimensions of the rows then add
up to the dimension of all curvature invariants of the given degree.
-/

namespace Canon.QuarticCheck

open CycleSymmetry (Bij Size)
open Matching

variable {n : Nat}

/-! ## Rows -/

/-- The claims made about one diagram. Edges are the upper triangle of the
adjacency matrix in row-major order, with loops counted once. -/
structure Row where
  degree : Nat
  edges : List Nat
  order : Nat
  dim : Nat

/-- Vertex pairs in row-major order. -/
def pairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun v =>
    ((List.finRange n).filter fun w => v.val ≤ w.val).map fun w => (v, w)

@[inline] def count4 (p : Fin 4 → Bool) : Nat :=
  (p 0).toNat + (p 1).toNat + (p 2).toNat + (p 3).toNat

/-- Edges between two vertices. A loop is counted at its smaller slot. -/
def joins (M : Matching n) (v w : Fin n) : Nat :=
  if v = w then count4 fun i => vertex (M (slot v i)) == v && (slot v i).val < (M (slot v i)).val
  else count4 fun i => vertex (M (slot v i)) == w

/-- The matrix entries of a matching, in the order used by a row. -/
def triangle (M : Matching n) : List Nat := (pairs n).map fun p => joins M p.1 p.2

/-- Assign free slots to the edges in order. The result is checked afterwards. -/
def wire (n : Nat) (edges : List Nat) : Vector (Slot n) (4 * n) :=
  let step (q : List Nat × Vector Nat n × Vector (Slot n) (4 * n)) (p : Fin n × Fin n) :=
    match q with
    | ([], used, mate) => ([], used, mate)
    | (k :: rest, used, mate) =>
      let r := (List.range (min k 4)).foldl (fun (q : Vector Nat n × Vector (Slot n) (4 * n)) _ =>
        let a := slot p.1 (Fin.ofNat 4 (q.1 p.1))
        let used := Table.set q.1 p.1 (q.1 p.1 + 1)
        let b := slot p.2 (Fin.ofNat 4 (used p.2))
        (Table.set used p.2 (used p.2 + 1), Table.set (Table.set q.2 a b) b a)) (used, mate)
      (rest, r.1, r.2)
  ((pairs n).foldl step (edges, tab fun _ => 0, tab id)).2.2

/-- A matching with the given matrix. -/
def realise (n : Nat) (edges : List Nat) : Option { M : Matching n // triangle M = edges } :=
  let mate := wire n edges
  if h : allFin (4 * n) (fun s => mate (mate s) == s && mate s != s) then
    have h' (s : Slot n) : mate (mate s) = s ∧ mate s ≠ s := by
      simpa only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] using allFin_iff.mp h s
    let M : Matching n := ⟨mate, fun s => (h' s).1, fun s => (h' s).2⟩
    if t : triangle M = edges then some ⟨M, t⟩ else none
  else none

/-- What is kept from an accepted row. -/
structure Entry where
  print : UInt64
  order : Nat
  dim : Nat

/-- Recompute the claims of one row. -/
def checkRow (n : Nat) (row : Row) : Option Entry :=
  if row.degree = n then
    match realise n row.edges with
    | none => none
    | some M =>
      let d := strong (ends M.val)
      match symmetries M.val d with
      | none => none
      | some (S, k) =>
        if k = row.order ∧ dimension S = some row.dim then
          some { print := total d, order := row.order, dim := row.dim }
        else none
  else none

/-- `M` is the diagram of the row, and the row's numbers are right. -/
structure Row.Describes (row : Row) (M : Matching n) : Prop where
  degree : row.degree = n
  edges : row.edges = triangle M
  order : Size (Aut M) row.order
  dim : HasDim (Curvature (F := Rat) M) row.dim

theorem checkRow_sound {row : Row} {e : Entry} (h : checkRow n row = some e) :
    ∃ M : Matching n, row.Describes M ∧ e = ⟨fingerprint M, row.order, row.dim⟩ := by
  rw [checkRow] at h
  split at h
  · rename_i hn
    split at h
    · cases h
    · rename_i M _
      dsimp only at h
      split at h
      · cases h
      · rename_i S k hs
        split at h
        · rename_i ok
          cases h
          obtain ⟨gen, size⟩ := symmetries_exact hs
          exact ⟨M.val, ⟨hn, M.property.symm, ok.1 ▸ size, dimension_exact gen ok.2⟩, rfl⟩
        · cases h
  · cases h

/-! ## The whole list -/

/-- No value occurs twice. -/
def distinct (l : List UInt64) : Bool :=
  let rec go : UInt64 → List UInt64 → Bool
    | _, [] => true
    | a, b :: l => a < b && go b l
  match l.mergeSort (· ≤ ·) with
  | [] => true
  | a :: l => go a l

private theorem go_sound (l : List UInt64) : ∀ a, distinct.go a l = true →
    (a :: l).Pairwise (· < ·) := by
  induction l with
  | nil => intro a _; simp
  | cons b l ih =>
    intro a h
    rw [distinct.go, Bool.and_eq_true, decide_eq_true_iff] at h
    have t := ih b h.2
    refine List.pairwise_cons.mpr ⟨fun c hc => ?_, t⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact UInt64.lt_trans h.1 ((List.pairwise_cons.mp t).1 c hc)

theorem distinct_sound {l : List UInt64} (h : distinct l = true) : l.Nodup := by
  have p := List.mergeSort_perm l (fun a b => decide (a ≤ b))
  refine p.nodup_iff.mp ?_
  rw [distinct] at h
  split at h
  · rename_i e
    rw [e]
    exact List.nodup_nil
  · rename_i a l' e
    rw [e]
    exact (go_sound _ _ h).imp fun h => UInt64.ne_of_lt h

/-- Add up the orbit sizes. -/
def mass (n : Nat) (es : List Entry) : Nat :=
  let g := moveCount n
  es.foldl (fun k e => k + g / e.order) 0

/-- Pairwise inequivalence and coverage. -/
def complete (n : Nat) (es : List Entry) : Bool :=
  mass n es == oddProduct (2 * n) && distinct (es.map (·.print))

/-- Check rows in order, stopping at the first failure. -/
def checkRows (n : Nat) : List Row → Option (List Entry)
  | [] => some []
  | row :: rows =>
    match checkRow n row with
    | none => none
    | some e =>
      match checkRows n rows with
      | none => none
      | some es => some (e :: es)

def check (n : Nat) (rows : List Row) : Bool :=
  match checkRows n rows with
  | none => false
  | some es => complete n es

/-- `M` assigns a diagram to every row. The rows are correct, and every
matching is equivalent to the diagram of exactly one row. -/
structure Atlas (n : Nat) (rows : List Row) (M : Fin rows.length → Matching n) : Prop where
  row : ∀ i : Fin rows.length, rows[i].Describes (M i)
  unique : ∀ N : Matching n, ∃ i, Same (M i) N ∧ ∀ j, Same (M j) N → j = i

private theorem mass_eq (n : Nat) (es : List Entry) :
    mass n es = (es.map fun e => moveCount n / e.order).sum := by
  have key (l : List Entry) (k : Nat) :
      l.foldl (fun k e => k + moveCount n / e.order) k =
        k + (l.map fun e => moveCount n / e.order).sum := by
    induction l generalizing k with
    | nil => rfl
    | cons e l ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; omega
  rw [mass, key, Nat.zero_add]

/-- Checking can be split into batches. -/
theorem checkRows_append {rows more : List Row} {es fs : List Entry}
    (h : checkRows n rows = some es) (h' : checkRows n more = some fs) :
    checkRows n (rows ++ more) = some (es ++ fs) := by
  induction rows generalizing es with
  | nil => cases h; exact h'
  | cons row rows ih =>
    rw [List.cons_append, checkRows]
    rw [checkRows] at h
    split at h
    · cases h
    · rename_i e he
      split at h
      · cases h
      · rename_i es' hes
        cases h
        rw [ih hes]
        rfl

theorem checkRows_get {rows : List Row} {es : List Entry} (h : checkRows n rows = some es) :
    ∃ len : es.length = rows.length, ∀ i : Fin rows.length,
      checkRow n rows[i] = some (es[i.val]'(Nat.lt_of_lt_of_eq i.isLt len.symm)) := by
  induction rows generalizing es with
  | nil => cases h; exact ⟨rfl, fun i => i.elim0⟩
  | cons row rows ih =>
    rw [checkRows] at h
    split at h
    · cases h
    · rename_i e he
      split at h
      · cases h
      · rename_i es' hes
        cases h
        obtain ⟨len, get⟩ := ih hes
        refine ⟨by rw [List.length_cons, List.length_cons, len], fun i => ?_⟩
        cases i using Fin.cases with
        | zero => exact he
        | succ i => exact get i

theorem checkRows_dims {rows : List Row} {es : List Entry} (h : checkRows n rows = some es) :
    es.map (·.dim) = rows.map (·.dim) := by
  obtain ⟨len, get⟩ := checkRows_get h
  apply List.ext_getElem
  · rw [List.length_map, List.length_map, len]
  · intro i _ h2
    rw [List.length_map] at h2
    obtain ⟨_, _, e⟩ := checkRow_sound (get ⟨i, h2⟩)
    rw [List.getElem_map, List.getElem_map]
    exact congrArg Entry.dim e

/-- Distinct fingerprints and the right total certify a list of checked rows. -/
theorem entries_sound {rows : List Row} {es : List Entry} (h : checkRows n rows = some es)
    (total : mass n es = oddProduct (2 * n)) (nd : (es.map (·.print)).Nodup) :
    ∃ M, Atlas n rows M := by
  obtain ⟨len, get⟩ := checkRows_get h
  have sound (i : Fin rows.length) := checkRow_sound (get i)
  let M (i : Fin rows.length) : Matching n := Classical.choose (sound i)
  have good (i : Fin rows.length) : rows[i].Describes (M i) := (Classical.choose_spec (sound i)).1
  have entry (i : Fin rows.length) : es[i.val]'(Nat.lt_of_lt_of_eq i.isLt len.symm) =
      ⟨fingerprint (M i), rows[i].order, rows[i].dim⟩ := (Classical.choose_spec (sound i)).2
  -- Different rows have different fingerprints.
  have separate (i j : Fin rows.length) (same : Same (M i) (M j)) : i = j := by
    apply Classical.byContradiction
    intro ne
    refine not_same (fun e => ?_) same
    have hi : i.val < (es.map (·.print)).length := by rw [List.length_map, len]; exact i.isLt
    have hj : j.val < (es.map (·.print)).length := by rw [List.length_map, len]; exact j.isLt
    refine ne (Fin.ext ((nd.getElem_inj (hi := hi) (hj := hj)).mp ?_))
    rw [List.getElem_map, List.getElem_map, entry, entry]
    exact e
  -- List each orbit. Its length is the quotient added by the checker.
  have orbit (i : Fin rows.length) : ∃ xs : List (Matching n), xs.Nodup ∧
      (∀ N, N ∈ xs ↔ Same (M i) N) ∧ xs.length = moveCount n / rows[i].order := by
    obtain ⟨xs, nd, mem, size⟩ := Size.sub (matching_size n) (Same (M i))
    obtain ⟨r, hr, count⟩ := orbit_size (M i) (good i).order
    refine ⟨xs, nd, mem, ?_⟩
    have pos : 0 < rows[i].order := by
      obtain ⟨e⟩ := (good i).order
      exact (e (Aut.one (M i))).pos
    rw [Size.unique size hr, ← count, Nat.mul_div_cancel _ pos]
  let O (i : Fin rows.length) := Classical.choose (orbit i)
  have hO (i : Fin rows.length) := Classical.choose_spec (orbit i)
  let all := (List.finRange rows.length).flatMap O
  have nodup : all.Nodup := by
    rw [List.Nodup, List.pairwise_flatMap]
    refine ⟨fun i _ => (hO i).1, (List.nodup_finRange _).imp fun {i j} ne x hx y hy e => ?_⟩
    subst e
    exact ne (separate i j ((((hO i).2.1 x).mp hx).trans ((hO j).2.1 x |>.mp hy).symm))
  have length : all.length = oddProduct (2 * n) := by
    rw [List.length_flatMap, ← total, mass_eq]
    congr 1
    apply List.ext_getElem
    · simp [len]
    · intro i h1 h2
      rw [List.length_map, List.length_finRange] at h1
      rw [List.getElem_map, List.getElem_map, List.getElem_finRange]
      have e := entry ⟨i, h1⟩
      simp only at e
      rw [e]
      exact (hO ⟨i, h1⟩).2.2
  obtain ⟨xs, _, every, hx⟩ := Size.enumerate (matching_size n)
  refine ⟨M, good, fun N => ?_⟩
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp
    (covers nodup every (by rw [hx, length]; exact Nat.le_refl _) N)
  have same := ((hO i).2.1 N).mp hi
  exact ⟨i, same, fun j hj => separate j i (hj.trans same.symm)⟩

/-- The dimensions of the rows add up to the dimension of all invariants. -/
theorem Atlas.dimension {rows : List Row} {M : Fin rows.length → Matching n}
    (h : Atlas n rows M) : HasDim (Invariant (F := Rat) n) (rows.map (·.dim)).sum := by
  have e : (List.finRange rows.length).map (fun i : Fin rows.length => rows[i].dim) =
      rows.map (·.dim) := by apply List.ext_getElem <;> simp
  exact e ▸ invariant_dim h.unique fun i => (h.row i).dim

/-- Any two atlases of the same degree have the same total dimension. -/
theorem Atlas.agree {rows more : List Row} {M : Fin rows.length → Matching n}
    {N : Fin more.length → Matching n} (h : Atlas n rows M) (h' : Atlas n more N) :
    (rows.map (·.dim)).sum = (more.map (·.dim)).sum :=
  HasDim.unique (invariant_subspace n) h.dimension h'.dimension

/-- What the command line program establishes about the rows and its printed total. -/
theorem complete_sound {rows : List Row} {es : List Entry} (h : checkRows n rows = some es)
    (ok : complete n es = true) :
    (∃ M, Atlas n rows M) ∧ HasDim (Invariant (F := Rat) n) (es.map (·.dim)).sum := by
  rw [complete, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨M, a⟩ := entries_sound h ok.1 (distinct_sound ok.2)
  exact ⟨⟨M, a⟩, checkRows_dims h ▸ a.dimension⟩

/-- Acceptance implies that the rows are a complete and irredundant atlas. -/
theorem check_sound {rows : List Row} (h : check n rows = true) : ∃ M, Atlas n rows M := by
  rw [check] at h
  cases e : checkRows n rows with
  | none => rw [e] at h; cases h
  | some es => rw [e] at h; exact (complete_sound e h).1

end Canon.QuarticCheck
