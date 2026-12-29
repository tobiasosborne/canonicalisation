import Canon.Action

/-!
# Coverage, connectedness and multiplicity checks

Expansion of a group of copies uses one small key per actual component.
The grouping algorithm has no part in the proof. A separate multiset
check prevents splitting or merging classes in the product formula.
-/

namespace Canon.Component

abbrev Edges := List (Nat × Nat)

inductive Path (edges : Edges) (i : Nat) : Nat → Prop
  | start : Path edges i i
  | next {x y : Nat} : Path edges i x → (x,y) ∈ edges → Path edges i y

private def spread (edges : Edges) (xs : Word) : Word :=
  (xs ++ edges.filterMap (fun (i,j) => if i ∈ xs then some j else none)).eraseDups

private def flood (edges : Edges) : Nat → Word → Word
  | 0, xs => xs
  | n+1, xs =>
    let ys := spread edges xs
    if xs.length == ys.length then xs else flood edges n ys

def connected (n : Nat) (edges : Edges) :=
  decide (0 < n) && (List.range n).all (flood edges n [0]).contains

private theorem path {es : Edges} {xs : Word} {n : Nat} (h : ∀ i ∈ xs, Path es 0 i) :
    ∀ i ∈ flood es n xs, Path es 0 i := by
  induction n generalizing xs with
  | zero => exact h
  | succ n ih =>
    rw [flood]
    dsimp only
    split
    · exact h
    · apply ih
      intro i hi
      rw [spread,List.mem_eraseDups,List.mem_append] at hi
      rcases hi with mem | hit
      · exact h _ mem
      obtain ⟨⟨j,k⟩,he,e⟩ := List.mem_filterMap.mp hit
      dsimp only at e
      split at e
      · cases Option.some.inj e
        exact .next (h j (by assumption)) he
      · contradiction

theorem connected_paths {n : Nat} {es : Edges} (ok : connected n es = true) :
    0 < n ∧ ∀ i < n, Path es 0 i := by
  simp only [connected,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    List.mem_range] at ok
  exact ⟨ok.1,fun i hi => path (by simp; exact .start) i (ok.2 i hi)⟩

def partition (n : Nat) (parts : List Word) : Bool := checkPerm n parts.flatten

theorem partition_iff {n : Nat} {parts : List Word} :
    partition n parts = true ↔ parts.flatten.Perm (List.range n) := checkPerm_iff

theorem partition_once {n i : Nat} {parts : List Word} (ok : partition n parts = true) (h : i < n) :
    parts.flatten.count i = 1 := by
  rw [(partition_iff.mp ok).count_eq]
  exact List.nodup_iff_count_of_mem.mp List.nodup_range i (List.mem_range.mpr h)

structure Run where
  key : Word
  copies : Nat
  deriving Repr, DecidableEq

def runs (xs : List Word) : List Run := Id.run do
  let mut known : Std.HashMap Word Nat := {}
  let mut out : Array Run := #[]
  for x in xs do
    if let some i := known[x]? then
      out := out.modify i fun r => {r with copies := r.copies + 1}
    else
      known := known.insert x out.size
      out := out.push ⟨x,1⟩
  return out.toList

def expand (rs : List Run) := rs.flatMap fun r => List.replicate r.copies r.key

/-- Test distinct group keys by adjacent comparisons after sorting.
Pinned singleton components may all have the same representative but
different names, making a pairwise duplicate test quadratic. -/
private def increasing : List Word → Bool
  | x::y::xs => if x < y then increasing (y::xs) else false
  | _ => true

private theorem increasing_strict {xs : List Word} (h : increasing xs = true) :
    xs.Pairwise (· < ·) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      rw [increasing] at h
      split at h
      · rename_i xy
        have tail := ih h
        have small := (List.pairwise_cons.mp tail).1
        exact List.pairwise_cons.mpr ⟨List.forall_mem_cons.mpr
          ⟨xy,fun z hz => List.lt_trans xy (small _ hz)⟩,tail⟩
      · contradiction

private theorem unique_keys {xs : List Word} (h : increasing xs.mergeSort = true) : xs.Nodup :=
  (List.mergeSort_perm xs (fun a b => decide (a ≤ b))).nodup_iff.mp
    ((increasing_strict h).imp (fun lt => Std.ne_of_lt lt))

def checkRuns (xs : List Word) (rs : List Run) : Bool :=
  rs.all (fun r => decide (0 < r.copies)) &&
  increasing (rs.map Run.key).mergeSort &&
  decide (xs.mergeSort = (expand rs).mergeSort)

structure Grouping (xs : List Word) (rs : List Run) : Prop where
  positive : ∀ r ∈ rs, 0 < r.copies
  unique : (rs.map Run.key).Nodup
  exact : xs.Perm (expand rs)

theorem checkRuns_sound {xs : List Word} {rs : List Run} (ok : checkRuns xs rs = true) :
    Grouping xs rs := by
  simp only [checkRuns,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨pos,nd⟩,eq⟩ := ok
  refine ⟨pos,unique_keys nd,?_⟩
  exact (List.mergeSort_perm xs (fun a b => decide (a ≤ b))).symm.trans
    ((List.Perm.of_eq eq).trans (List.mergeSort_perm _ _))

theorem Grouping.count {xs : List Word} {rs : List Run} (g : Grouping xs rs)
    {r : Run} (hr : r ∈ rs) : xs.count r.key = r.copies := by
  rw [g.exact.count_eq]
  have nd := g.unique
  clear g
  induction rs with
  | nil => contradiction
  | cons a rs ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rw [expand,List.flatMap_cons,List.count_append]
    rcases List.mem_cons.mp hr with rfl | mem
    · have miss : r.key ∉ expand rs := by
        intro hit
        obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp hit
        exact nd.1 (List.mem_map.mpr ⟨b,hb,(List.mem_replicate.mp h).2.symm⟩)
      unfold expand at miss
      rw [List.count_eq_zero.mpr miss,Nat.add_zero]
      simp
    · have ne : r.key ≠ a.key := fun e => nd.1 (List.mem_map.mpr ⟨r,mem,e⟩)
      rw [List.count_eq_zero.mpr (by simp [ne]),Nat.zero_add]
      exact ih mem nd.2

end Canon.Component
