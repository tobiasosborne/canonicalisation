import Canon.ScalarLine
import Canon.Wreath
import Canon.QuarticCheck.Count

/-!
# Dimension-dependent contraction identities

An antisymmetriser with more wires than available index values vanishes.
The cancellation works term by term, with no division by two or by a
factorial. Permutation parity is the one used for factor exchanges.
-/

namespace Canon.Antisymmetriser

open Coefficients CycleSymmetry Lean.Grind

variable {d n : Nat}

abbrev Perm (n : Nat) := Bij (Fin n) (Fin n)

theorem collision (small : d < n) (a : Fin n → Fin d) :
    ∃ i j, i ≠ j ∧ a i = a j := by
  apply Classical.byContradiction
  intro distinct
  have nd : ((List.finRange n).map a).Nodup := by
    refine List.pairwise_map.mpr ((List.nodup_finRange n).imp fun {i j} h eq => ?_)
    exact distinct ⟨i, j, h, eq⟩
  have h := nd.length_le_of_subset (l₂ := List.finRange d) (fun {_} _ => List.mem_finRange _)
  simp at h
  omega

private def flip (i j k : Fin n) : Fin n :=
  if k = i then j else if k = j then i else k

private theorem flip_twice (i j k : Fin n) : flip i j (flip i j k) = k := by
  unfold flip
  split <;> split <;> grind

/-- Transposition of any two slots. -/
def swap (i j : Fin n) : Perm n :=
  ⟨flip i j, flip i j, flip_twice i j, flip_twice i j⟩

theorem swap_odd {i j : Fin n} (ne : i ≠ j) : Wreath.parity (swap i j) = true := by
  let tail := (List.finRange n).filter (fun k => decide (k ≠ i ∧ k ≠ j))
  have mem (k) : k ∈ tail ↔ k ≠ i ∧ k ≠ j := by simp [tail, List.mem_finRange]
  have nd : (i :: j :: tail).Nodup :=
    List.nodup_cons.mpr ⟨by simp [mem, ne],
      List.nodup_cons.mpr ⟨by simp [mem], (List.nodup_finRange n).filter _⟩⟩
  have perm : (List.finRange n).Perm (i :: j :: tail) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_finRange _) nd).mpr (fun k => ?_)
    simp only [List.mem_finRange, List.mem_cons, mem, true_iff]
    grind
  have fixes : tail.map (swap i j).toFun = tail := by
    refine (List.map_congr_left (g := id) (fun k hk => ?_)).trans (List.map_id _)
    obtain ⟨ni, nj⟩ := (mem k).mp hk
    simp [swap, flip, ni, nj]
  have fst : swap i j i = j := by simp [swap, flip]
  have snd : swap i j j = i := by simp [swap, flip, Ne.symm ne]
  have inj : Function.Injective (@Fin.val n) := fun _ _ h => Fin.ext h
  rw [Wreath.parity, edgeParity_perm inj perm, edgeParity, List.map_cons, List.map_cons,
    fixes, fst, snd, inv_swap inj ne]
  simp

/-- Postcomposition by a transposition reverses the weight even if the
permutation word is given in an arbitrary order. -/
theorem reverses {i j : Fin n} (ne : i ≠ j) (p : Perm n) :
    Wreath.parity (p.trans (swap i j)) = !Wreath.parity p := by
  have h := edgeParity_mul (r := Fin.val) (fun _ _ => Fin.ext) (List.nodup_finRange n)
    List.mem_finRange p (swap i j)
  change Wreath.parity _ = (Wreath.parity p ^^ Wreath.parity (swap i j)) at h
  simp [h, swap_odd ne]

variable {R : Type} [Field R]

/-- Pair opposite summands using an involution. This version works even
when `2 = 0` in the coefficient field. -/
theorem cancel {I : Type} (ls : List I) (nd : ls.Nodup) (all : ∀ i, i ∈ ls)
    (odd : I → Bool) (t : I → I) (twice : ∀ i, t (t i) = i)
    (toggles : ∀ i, odd (t i) = !odd i)
    (f : I → R) (opp : ∀ i, f (t i) = -f i) : read f ls = 0 := by
  let a := ls.filter odd
  let b := ls.filter (fun i => !odd i)
  have dn : (a.map t).Nodup := by
    refine List.pairwise_map.mpr ((nd.filter odd).imp fun {i j} h eq => h ?_)
    exact (twice i).symm.trans ((congrArg t eq).trans (twice j))
  have pairs : (a.map t).Perm b := by
    refine (List.perm_ext_iff_of_nodup dn (nd.filter _)).mpr fun i => ?_
    constructor
    · intro hi
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      have h := (List.mem_filter.mp hj).2
      simp [all, toggles, h]
    · intro hi
      exact List.mem_map.mpr ⟨t i, List.mem_filter.mpr ⟨all _, by
        rw [toggles]; exact (List.mem_filter.mp hi).2⟩, twice i⟩
  have neg (xs : List I) : read f (xs.map t) = -read f xs := by
    induction xs with
    | nil => simp only [List.map_nil, Coefficients.read]; grind
    | cons i l ih => simp only [List.map_cons, Coefficients.read, opp, ih]; grind
  have split : (a ++ b).Perm ls := List.filter_append_perm odd ls
  rw [← read_perm f split, read_append, ← read_perm f pairs, neg]
  grind

/-- All other indices and tensor entries can be held fixed in `f`. -/
def summand (a : Fin n → Fin d) (f : (Fin n → Fin d) → R) (p : Perm n) : R :=
  if Wreath.parity p then -f (a ∘ p.toFun) else f (a ∘ p.toFun)

/-- A repeated value kills the full alternating sum, even for nonlinear
readouts of the permuted values. -/
theorem repeated {a : Fin n → Fin d} {i j : Fin n} (ne : i ≠ j) (eq : a i = a j)
    (ps : List (Perm n)) (nd : ps.Nodup) (all : ∀ p, p ∈ ps)
    (f : (Fin n → Fin d) → R) : read (summand a f) ps = 0 := by
  refine cancel ps nd all Wreath.parity (fun p => p.trans (swap i j))
    (fun p => Bij.ext fun k => flip_twice i j (p k)) (reverses ne) _ ?_
  intro p
  have same : a ∘ (p.trans (swap i j)).toFun = a ∘ p.toFun := by
    funext k
    change a (flip i j (p k)) = a (p k)
    unfold flip
    split <;> grind
  rw [summand, summand, same, reverses ne]
  cases Wreath.parity p <;> simp <;> grind

/-- The dimension identity. No hypotheses about additional tensor symmetries
or the other slots occur in this statement. -/
theorem vanishes (small : d < n) (ps : List (Perm n)) (nd : ps.Nodup)
    (all : ∀ p, p ∈ ps) (a : Fin n → Fin d) (f : (Fin n → Fin d) → R) :
    read (summand a f) ps = 0 := by
  obtain ⟨_, _, ne, h⟩ := collision small a
  exact repeated ne h ps nd all f

/-- An irredundant list of `n!` permutations suffices. -/
theorem vanishes_of_length (small : d < n) (ps : List (Perm n))
    (nd : ps.Nodup) (len : ps.length = factorial n)
    (a : Fin n → Fin d) (f : (Fin n → Fin d) → R) :
    read (summand a f) ps = 0 := by
  obtain ⟨qs, _, every, size⟩ := QuarticCheck.Size.enumerate (permutation_order n)
  refine vanishes small ps nd (fun p => ?_) a f
  apply Classical.byContradiction
  intro absent
  have h := (List.nodup_cons.mpr ⟨absent, nd⟩).length_le_of_subset
    (l₂ := qs) (fun {_} _ => every _)
  rw [List.length_cons, size, len] at h
  omega

/-- The sum vanishes after closing the rest of the contraction.
The inner sum runs over the original contraction's dummy assignments.
Assignments can repeat and carry arbitrary scalar factors via `eval`. -/
theorem contracted {I : Type} (small : d < n)
    (ps : List (Perm n)) (nd : ps.Nodup) (len : ps.length = factorial n)
    (assignments : List I) (index : I → Fin n → Fin d)
    (eval : I → (Fin n → Fin d) → R) :
    read (fun p => read (fun z => summand (index z) (eval z) p) assignments) ps = 0 := by
  have add (l : List (Perm n)) (f g : Perm n → R) :
      read (fun p => f p + g p) l = read f l + read g l := by
    induction l with
    | nil => simp only [Coefficients.read]; grind
    | cons hd tl ih => simp only [Coefficients.read, ih]; grind
  induction assignments with
  | nil =>
    suffices h : ∀ l : List (Perm n), read (fun _ => (0 : R)) l = 0 from h ps
    intro l
    induction l with
    | nil => rfl
    | cons hd tl ih => rw [Coefficients.read, ih]; grind
  | cons i l ih =>
    simp only [Coefficients.read]
    rw [add ps (summand (index i) (eval i)), ih, vanishes_of_length small ps nd len]
    grind

theorem four_dimensions {I : Type}
    (ps : List (Perm 5)) (nd : ps.Nodup) (len : ps.length = 120)
    (assignments : List I) (index : I → Fin 5 → Fin 4)
    (eval : I → (Fin 5 → Fin 4) → R) :
    read (fun p => read (fun z => summand (index z) (eval z) p) assignments) ps = 0 :=
  contracted (by decide) ps nd len assignments index eval

/-- Sharpness. With enough values, the alternating sum can pick out just
the identity labelling. Thus this dimension bound cannot be strengthened
for general readouts. -/
theorem sharp (large : n ≤ d) (ps : List (Perm n))
    (nd : ps.Nodup) (all : ∀ p, p ∈ ps) :
    ∃ (a : Fin n → Fin d) (f : (Fin n → Fin d) → R), read (summand a f) ps = 1 := by
  classical
  let a (i : Fin n) : Fin d := ⟨i.val, Nat.lt_of_lt_of_le i.isLt large⟩
  let f (b : Fin n → Fin d) : R := if b = a then 1 else 0
  let e := Bij.refl (Fin n)
  refine ⟨a, f, ?_⟩
  have hit : summand a f e = 1 := by
    simp [summand, f, e, Wreath.parity_one, show a ∘ (Bij.refl (Fin n)).toFun = a from rfl]
  have miss (p : Perm n) (ne : p ≠ e) : summand a f p = 0 := by
    have neq : a ∘ p.toFun ≠ a := by
      intro eq
      exact ne (Bij.ext fun i => Fin.ext (congrArg (@Fin.val d) (congrFun eq i)))
    simp only [summand, f, neq, ite_false]
    split <;> grind
  have drop (l : List (Perm n)) (absent : e ∉ l) : read (summand a f) l = 0 := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      rw [List.mem_cons, _root_.not_or] at absent
      rw [Coefficients.read, miss p (Ne.symm absent.1), ih absent.2]
      grind
  obtain ⟨before, after, hx⟩ := List.append_of_mem (all e)
  rw [hx] at nd ⊢
  obtain ⟨_, fresh, apart⟩ := List.nodup_append.mp nd
  have off : e ∉ before := fun h => apart _ h _ (.head _) rfl
  rw [read_append, drop before off, Coefficients.read, hit, drop after (List.nodup_cons.mp fresh).1]
  grind

end Canon.Antisymmetriser
