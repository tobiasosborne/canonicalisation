import Canon.SparseCoverage.Exact
import Canon.TensorSemantics

/-!
Expose all positions and labels, including the hidden factor labels, as
graph vertices. A generator check on the fixed frame suffices for every
word on that frame. The only possible invisible move is a pure sign.
-/

namespace Canon.Sparse.TensorCover
open Embedding Coverage

variable {n m : Nat} {a b : SignedPerm n m} {i j : Nat}
  {g : Graph} {w : CosetBound.Words n m}

def push (a : SignedPerm n m) (i : Nat) : Nat :=
  if hi : i < n then (a.position.push ⟨i, hi⟩).val
  else if hj : i - n < m then n + (a.label.push ⟨i-n, hj⟩).val
  else i

theorem push_slot (a : SignedPerm n m) (i : Fin n) :
    push a i.val = (a.position.push i).val := by simp [push, i.isLt]

theorem push_label (a : SignedPerm n m) (i : Fin m) :
    push a (n + i.val) = n + (a.label.push i).val := by
  simp [push, i.isLt, show ¬ n + i.val < n by omega]

theorem push_one : push (group n m).one = id := by
  funext i
  unfold push
  split
  · rfl
  · split
    · change n + (i - n) = i
      omega
    · rfl

theorem push_mul (a b : SignedPerm n m) :
    push ((group n m).mul a b) = push b ∘ push a := by
  funext i
  by_cases hi : i < n
  · rw [Function.comp_apply, push_slot _ ⟨i,hi⟩, push_slot a ⟨i,hi⟩, push_slot]
    rfl
  by_cases hj : i - n < m
  · obtain ⟨t, rfl⟩ : ∃ t : Fin m, i = n + t.val := ⟨⟨i-n,hj⟩, by simp; omega⟩
    rw [Function.comp_apply, push_label, push_label, push_label]; rfl
  simp [push, hi, hj]

def negativeId (n m : Nat) : SignedPerm n m := ⟨.one n, .one m, true⟩

theorem kernel (h : ∀ i, i < n+m → push a i = i) :
    a = (group n m).one ∨ a = negativeId n m := by
  have pos (i : Fin n) : a.position.push i = i :=
    Fin.ext ((push_slot a i).symm.trans (h i (by omega)))
  have lab (i : Fin m) : a.label.push i = i :=
    Fin.ext (Nat.add_left_cancel ((push_label a i).symm.trans (h _ (by omega))))
  cases e : a.negative
  · exact .inl (SignedPerm.ext pos lab e)
  · exact .inr (SignedPerm.ext pos lab e)

theorem preserve (cg : g.Closed) {gs : List (SignedPerm n m)}
    (good : ∀ a ∈ gs, Iso g g (push a)) (mem : Schreier.Generated (group n m) gs a) :
    Iso g g (push a) := by
  induction mem with
  | one => rw [push_one]; exact .refl g
  | gen h => exact good _ h
  | mul _ _ h k => rw [push_mul]; exact h.trans k
  | @inv x _ h =>
    apply (h.symm cg).congr cg
    intro i hi
    have e := congrFun (push_mul x ((group n m).inv x)) (back g (push x) i)
    rw [Composition.Group.mul_inv, push_one, Function.comp_apply, h.right hi] at e
    exact e

/-- Add incidence between a slot and its visible label in both directions. -/
def link (w : CosetBound.Words n m) (i j : Nat) : Bool :=
  if h : i < n then j == n + (readWord w.property ⟨i,h⟩).val else false

def incidence (g : Graph) (w : CosetBound.Words n m) : Graph :=
  ⟨g.colours, (List.range g.n |>.map fun i => (List.range g.n).filter fun j =>
    (g.row i).contains j || link w i j || link w j i).toArray⟩

private theorem row_eq (hi : i < g.n) :
    (incidence g w).row i = (List.range g.n).filter fun j =>
      (g.row i).contains j || link w i j || link w j i := by
  simp [Graph.row, incidence, List.getElem?_range hi]

theorem closed_incidence (g : Graph) (w : CosetBound.Words n m) : (incidence g w).Closed := by
  intro i hi j hj
  rw [row_eq (g := g) hi] at hj
  exact List.mem_range.mp (List.mem_filter.mp hj).1

theorem distinct_incidence (g : Graph) (w : CosetBound.Words n m) : (incidence g w).Distinct := by
  intro i hi
  rw [row_eq (g := g) hi]
  exact List.nodup_range.filter _

private theorem edge (hi : i < g.n) (hj : j < g.n) :
    j ∈ (incidence g w).row i ↔ (j ∈ g.row i ∨ link w i j) ∨ link w j i := by
  simp [row_eq hi, hj]

theorem link_map (w : CosetBound.Words n m) (a : SignedPerm n m) (i j : Nat) :
    link w i j = link ((validWordAction n m).act w a) (push a i) (push a j) := by
  by_cases hi : i < n
  · let t : Fin n := ⟨i,hi⟩
    have inj : Function.Injective (push a) := by
      have left : Function.LeftInverse (push ((group n m).inv a)) (push a) := by
        intro x
        exact congrFun ((push_mul a ((group n m).inv a)).symm.trans
          (by rw [Composition.Group.mul_inv, push_one])) x
      exact left.injective
    change link w t.val j = link _ (push a t.val) _
    rw [push_slot]
    simp only [link, t.isLt, (a.position.push t).isLt, dite_true, validWordAction,
      read_tabulate, wordAction]
    rw [← push_label]
    exact Bool.eq_iff_iff.mpr (by simp [inj.eq_iff, a.position.pull_push])
  have out : ¬ push a i < n := by
    unfold push
    split
    · contradiction
    · split <;> omega
  simp [link, hi, out]

theorem incidence_map (cg : g.Closed) (f : Iso g g (push a)) (w : CosetBound.Words n m) :
    Iso (incidence g w) (incidence g ((validWordAction n m).act w a)) (push a) := by
  apply (iso_iff_edges (closed_incidence _ _) (closed_incidence _ _)
    (distinct_incidence _ _) (distinct_incidence _ _)).mpr
  refine ⟨f.perm, f.colours, fun i j hi hj => ?_⟩
  rw [edge (g := g) hi hj, edge (f.inside hi) (f.inside hj), f.edges cg hi hj,
    link_map w a i j, link_map w a j i]

end Canon.Sparse.TensorCover
