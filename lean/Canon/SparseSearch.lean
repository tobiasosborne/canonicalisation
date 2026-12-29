import Canon.SparseIncidence

/-!
# Coverage by two distinguished leaves

A mathematical model of a depth-first traversal in which every unvisited
leaf can be explained by a rejected trace prefix or a symmetry with an
earlier subtree. The representative may change during search. The first
leaf is kept fixed for discovering the full automorphism group.
-/

namespace Canon.Sparse.Search
open Count Incidence

structure Leaf where
  trace : List Nat
  code : List Nat
  vertices : List Nat

def Tied (a b : Leaf) := a.trace = b.trace ∧ a.code = b.code

def Below (a b : Leaf) :=
  a.trace ≤ b.trace ∧ (a.trace = b.trace → a.code ≤ b.code)

variable {a b c : Leaf}

theorem Below.trans (h : Below a b) (t : Below b c) : Below a c := by
  refine ⟨List.le_trans h.1 t.1,fun e => ?_⟩
  have ab := List.le_antisymm h.1 (by rw [e]; exact t.1)
  exact List.le_trans (h.2 ab) (t.2 (ab.symm.trans e))

theorem Tied.below (h : Tied a b) : Below a b :=
  ⟨h.1 ▸ List.le_refl _,fun _ => h.2 ▸ List.le_refl _⟩

theorem Tied.symm (h : Tied a b) : Tied b a := ⟨h.1.symm,h.2.symm⟩

/-- An orbit skip or a jump to the first divergence has one earlier
copy per affected leaf. In a finite permutation group inverse edges can
also be represented by positive words. -/
def Copy (gs : List Gen) (a b : Leaf) :=
  ∃ p, Generated gs p ∧ a.vertices.map p = b.vertices

/-- Number the *unpruned* tree's leaves in depth-first order. At a cut
the incumbent need only be an earlier leaf. The test with the first
trace must be a prefix test, independent of the incumbent. -/
inductive Reason (leaves : Nat → Leaf) (first best : Leaf) (gs : List Gen)
    (i : Nat) : Prop where
  | visit : Below best (leaves i) →
      (Tied first (leaves i) → first.vertices = (leaves i).vertices ∨
        ∃ g ∈ gs, first.vertices.map (act g) = (leaves i).vertices) →
      Reason leaves first best gs i
  | cut (j : Nat) (pre : List Nat) : j < i → (leaves j).trace < pre →
      pre <+: (leaves i).trace → ¬pre <+: first.trace →
      Reason leaves first best gs i
  | skip (j : Nat) : j < i → Tied (leaves j) (leaves i) →
      Copy gs (leaves j) (leaves i) → Reason leaves first best gs i

structure Run where
  size : Nat
  leaves : Nat → Leaf
  first : Leaf
  best : Leaf
  generators : List Gen
  attained : ∃ i < size, leaves i = best
  reasons : ∀ i, i < size → Reason leaves first best generators i

theorem Run.cover (r : Run) (i : Nat) (hi : i < r.size) :
    Below r.best (r.leaves i) ∧ (Tied r.first (r.leaves i) →
      Copy r.generators r.first (r.leaves i)) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases r.reasons i hi with
    | visit best seen =>
      refine ⟨best,fun tied => ?_⟩
      rcases seen tied with same | ⟨g,mem,hit⟩
      · exact ⟨id,.one,by simpa using same⟩
      · exact ⟨_,.step .one mem,hit⟩
    | cut j pre early worse extendsLeaf missesFirst =>
      have old := (ih j early (by omega)).1
      have strict := List.lt_of_le_of_lt old.1 worse
      have le := extendsLeaf.le
      refine ⟨⟨List.le_trans (List.le_of_lt strict) le,fun eq => ?_⟩,fun tied => ?_⟩
      · exact False.elim (List.not_lt.mpr (eq.symm ▸ le) strict)
      · exact False.elim (missesFirst (tied.1.symm ▸ extendsLeaf))
    | skip j early tie copied =>
      obtain ⟨smaller,whole⟩ := ih j early (by omega)
      refine ⟨smaller.trans tie.below,fun h => ?_⟩
      obtain ⟨p,hp,send⟩ := whole ⟨h.1.trans tie.1.symm,h.2.trans tie.2.symm⟩
      obtain ⟨q,hq,move⟩ := copied
      exact ⟨_,hp.mul hq,by rw [← List.map_map,send,move]⟩

def Includes (r s : Run) :=
  ∀ i, i < r.size → ∃ j < s.size, Tied (r.leaves i) (s.leaves j)

private theorem compare {r s : Run} (sub : Includes r s) : Below s.best r.best := by
  obtain ⟨i,hi,win⟩ := r.attained
  obtain ⟨j,hj,tie⟩ := sub i hi
  rw [← win]
  exact (s.cover j hj).1.trans tie.symm.below

/-- Independent traversal orders and pruning choices preserve the entire
minimum key whenever the full trees have the same leaf keys. -/
theorem minimum {r s : Run} (forward : Includes r s) (back : Includes s r) :
    Tied r.best s.best := by
  have a := compare back
  have b := compare forward
  have eq := List.le_antisymm a.1 b.1
  exact ⟨eq,List.le_antisymm (a.2 eq) (b.2 eq.symm)⟩

variable {xs : List Tensor.Factor} {r : Run}

/-- Equivariance is needed only for images of the first leaf. Tied
leaves need not be visited explicitly. -/
def Equivariant (xs : List Tensor.Factor) (r : Run) :=
  ∀ p, Iso xs xs p → ∃ i < r.size, Tied r.first (r.leaves i) ∧
    r.first.vertices.map p = (r.leaves i).vertices

/-- Given equivariance and valid recorded generators, the recorded maps
generate exactly the full incidence group on the finite vertex set. -/
theorem full (equiv : Equivariant xs r)
    (all : r.first.vertices.Perm (List.range xs.length))
    (valid : ∀ g ∈ r.generators, Iso xs xs (act g)) (p : Nat → Nat) :
    Iso xs xs p ↔ ∃ q, Generated r.generators q ∧ ∀ i, i < xs.length → p i = q i := by
  constructor
  · intro automorphism
    obtain ⟨i,hi,tie,hit⟩ := equiv p automorphism
    obtain ⟨q,gen,also⟩ := (r.cover i hi).2 tie
    refine ⟨q,gen,fun j hj => ?_⟩
    exact List.map_inj_left.mp (hit.trans also.symm) j (all.symm.subset (List.mem_range.mpr hj))
  · rintro ⟨q,gen,same⟩
    have sound {t} (h : Generated r.generators t) : Iso xs xs t := by
      induction h with
      | one => exact .refl _
      | step _ mem ih => exact ih.trans (valid _ mem)
    have h := sound gen
    refine ⟨?_,fun i hi => ?_,fun i j hi hj => ?_⟩
    · have eq : (List.range xs.length).map p = (List.range xs.length).map q :=
        List.map_inj_left.mpr fun i hi => same i (List.mem_range.mp hi)
      exact eq.symm ▸ h.perm
    · rw [same i hi]
      exact h.kinds i hi
    · rw [same i hi,same j hj]
      exact h.edges i j hi hj

end Canon.Sparse.Search
