import Canon.Linear.Residues

/-!
# Replay the selected rows

Number a certificate's pivot columns in discovery order. Elimination
then touches only the current head of a sparse vector. An explicit test
for a unit diagonal protects the result even for a composite modulus or
a faulty inverse suggestion. Exhausting the fuel never grants acceptance.
-/
namespace Canon.Linear.Residues
open QuarticCheck

abbrev Echelon := Array Vec

def leading (i : Nat) : Vec → Bool
  | [] => false
  | t :: ts => t.1 == i && t.2 == 1 && ts.all (fun u => decide (i < u.1))

def Stored (S : List Row) (o : Order) (m : Int) (a : Echelon) :=
  ∀ i v, a[i]? = some v → Shadow S o m v ∧ leading i v

variable {S D : List Row} {o : Order} {m : Int} {a b : Echelon} {v u : Vec} {i j : Nat}

theorem Stored.empty (S : List Row) (o : Order) (m : Int) : Stored S o m #[] :=
  fun i v h => by simp at h

theorem Stored.weaken (sub : S ⊆ D) (h : Stored S o m a) : Stored D o m a :=
  fun i v e => ⟨(h i v e).1.weaken sub, (h i v e).2⟩

theorem Stored.push (h : Stored S o m a) (hv : Shadow S o m v) (e : leading a.size v) :
    Stored S o m (a.push v) := by
  intro i u eq
  rw [Array.getElem?_push] at eq
  split at eq
  · rename_i hi
    subst i
    obtain rfl := Option.some.inj eq
    exact ⟨hv, e⟩
  · exact h _ _ eq

theorem leading_entry (h : leading i v) (le : j ≤ i) :
    entry v j = if j = i then 1 else 0 := by
  cases v with
  | nil => contradiction
  | cons t ts =>
    simp only [leading, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
    have e : entry ts j = 0 := lsum_eq_zero fun u hu =>
      ite_eq_right (Nat.ne_of_lt (Nat.lt_of_le_of_lt le (h.2 u hu)))
    rw [entry_cons, e, Int.add_zero, h.1.1, h.1.2]

def eliminate (m : Int) (a : Echelon) : Nat → Vec → Vec
  | 0, v => v
  | _ + 1, [] => []
  | k + 1, t :: ts =>
    match a[t.1]? with
    | none => t :: ts
    | some p => eliminate m a k (add m (t :: ts) (mul m (-t.2) p))

theorem eliminated (h : Stored S o m a) (fuel : Nat) (hv : Shadow S o m v) :
    Shadow S o m (eliminate m a fuel v) := by
  induction fuel generalizing v with
  | zero => exact hv
  | succ k ih =>
    cases v with
    | nil => exact hv
    | cons t ts =>
      rw [eliminate]
      split
      · exact hv
      · rename_i p e
        exact ih (hv.add ((h _ _ e).1.mul _))

/-- Euclidean inverse proposal. The checker uses only its verified effect. -/
def inverseAux : Nat → Nat → Int → Int → Int
  | _, 0, x, _ => x
  | a, b+1, x, y => inverseAux (b+1) (a % (b+1)) y (x - (a / (b+1) : Nat) * y)
termination_by _ b _ _ => b
decreasing_by exact Nat.mod_lt _ (by omega)

def insert (o : Order) (m : Int) (a : Echelon) (r : Row) : Option Echelon := do
  let v ← prepare o m r
  let t :: ts := eliminate m a a.size v | none
  let q := inverseAux m.toNat t.2.toNat 0 1
  let w := mul m q (t :: ts)
  if leading a.size w then some (a.push w) else none

theorem inserted {r : Row} (h : Stored S o m a) (mem : r ∈ S) (ok : insert o m a r = some b) :
    Stored S o m b ∧ b.size = a.size + 1 := by
  unfold insert at ok
  obtain ⟨v,hv,step⟩ := Option.bind_eq_some_iff.mp ok
  have res := eliminated h a.size (prepared mem hv)
  cases eq : eliminate m a a.size v with
  | nil => rw [eq] at step; contradiction
  | cons t ts =>
    rw [eq] at step res
    let q := inverseAux m.toNat t.2.toNat 0 1
    let w := mul m q (t :: ts)
    change (if leading a.size w then some (a.push w) else none) = some b at step
    split at step
    · rename_i e
      obtain rfl := Option.some.inj step
      exact ⟨h.push (res.mul q) e, Array.size_push w⟩
    · contradiction

/-- Turn integral residue vectors into independent rational members.
This is the same infinite-descent theorem used for the quartic atlas. -/
theorem Stored.independent (h : Stored S o m a) (hm : 1 < m) {d : Nat} (count : d = a.size) :
    ∃ u : Fin d → Form, (∀ i, Span S (u i)) ∧
      ∀ x, (∀ f, comb x u f = 0) → ∀ i, x i = 0 := by
  subst d
  let v (i : Fin a.size) := a[i]
  have at_i (i : Fin a.size) := h i.val (v i) (Array.getElem?_eq_some_iff.mpr ⟨i.isLt, rfl⟩)
  let u (i : Fin a.size) := Classical.choose (at_i i).1
  have hu (i : Fin a.size) := Classical.choose_spec (at_i i).1
  let z (i j : Fin a.size) := Classical.choose ((hu i).2 j.val)
  have hz (i j : Fin a.size) :
      u i (probe o j.val) = (z i j : Rat) ∧ z i j % m = entry (v i) j.val % m :=
    Classical.choose_spec ((hu i).2 j.val)
  refine ⟨u, fun i => (hu i).1, fun x zero =>
    Quartic.Ordinary.triangular_free (s := fun i : Fin a.size => a.size - i.val)
      (V := z) hm (by intro i j e; apply Fin.ext; omega) ?_ ?_ ?_⟩
  · intro i
    apply Int.dvd_iff_emod_eq_zero.mpr
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
    rw [(hz i i).2, leading_entry (at_i i).2 (Nat.le_refl _), ite_eq_left rfl]
  · intro i j lt
    have ne : j.val ≠ i.val := by omega
    apply Int.dvd_iff_emod_eq_zero.mpr
    rw [(hz i j).2, leading_entry (at_i i).2 (by omega), ite_eq_right ne, Int.zero_emod]
  · intro j
    rw [← zero (probe o j.val), comb]
    exact lsum_congr fun i _ => by rw [(hz i j).1]

theorem Stored.exact {n : Nat} {T : Table} (h : Stored S o m a) (hm : 1 < m)
    (shape : Reduced n T) (bound : ∀ r ∈ S, Bounded n r)
    (models : ∀ f, Models S (lift T f)) (count : (pivots n T).length = a.size) :
    Exact n S T := by
  obtain ⟨u, hu, indep⟩ := h.independent hm count
  exact exact_of_independent shape bound models hu indep

end Canon.Linear.Residues
