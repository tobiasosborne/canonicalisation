import Canon.Wreath

/-!
# Linear validation and sign of a flat permutation

At cursor i, swap the current entry j into its home j, or advance
past a correct entry. The array can be updated in place. The two
credits per point pay for at most one placement and one advance.
-/

namespace Canon.ArrayParity
open CycleSymmetry

abbrev Sym (n : Nat) := Bij (Fin n) (Fin n)
abbrev Table (n : Nat) := {a : Array Nat // a.size = n}

variable {n : Nat} {a : Table n} {p : Sym n} {i j : Fin n}

def get (a : Table n) (i : Fin n) : Nat := a.val[i.val]'(a.property.symm ▸ i.isLt)

def swap (a : Table n) (i j : Fin n) : Table n :=
  ⟨a.val.swap i.val j.val (a.property.symm ▸ i.isLt) (a.property.symm ▸ j.isLt),
    Array.size_swap.trans a.property⟩

def Shows (a : Table n) (p : Sym n) : Prop := ∀ i, get a i = (p i).val

private def flip (i j k : Fin n) := if k = i then j else if k = j then i else k

private theorem twice (i j k : Fin n) : flip i j (flip i j k) = k := by
  by_cases e : j = i
  · subst j
    by_cases f : k = i <;> simp [flip,f]
  by_cases f : k = i
  · simp [f, flip, e]
  by_cases g : k = j
  · simp [g, flip, e]
  simp [flip, f, g]

def switch (i j : Fin n) : Sym n := ⟨flip i j, flip i j, twice i j, twice i j⟩

theorem parity_mul (p q : Sym n) :
    Wreath.parity (p.trans q) = (Wreath.parity p ^^ Wreath.parity q) :=
  edgeParity_mul (fun _ _ => Fin.ext) (List.nodup_finRange _) List.mem_finRange _ _

theorem parity_switch (h : i ≠ j) : Wreath.parity (switch i j) = true := by
  let xs := (List.finRange n).erase i
  have move := List.perm_cons_erase (List.mem_finRange i)
  have present : j ∈ xs :=
    (List.mem_cons.mp (move.subset (List.mem_finRange j))).resolve_left (Ne.symm h)
  let rest := xs.erase j
  have rearrange : (List.finRange n).Perm (i::j::rest) :=
    move.trans (.cons _ (List.perm_cons_erase present))
  have distinct := rearrange.nodup_iff.mp (List.nodup_finRange n)
  rw [List.nodup_cons, List.mem_cons, List.nodup_cons] at distinct
  have fixed : rest.map (switch i j).toFun = rest := by
    conv => rhs; rw [← List.map_id rest]
    apply List.map_congr_left
    intro z hz
    have zi : z ≠ i := fun e => distinct.1 (.inr (e ▸ hz))
    have zj : z ≠ j := fun e => distinct.2.1 (e ▸ hz)
    simp [switch, flip, zi, zj]
  have first : switch i j i = j := by simp [switch, flip]
  have second : switch i j j = i := by simp [switch, flip, Ne.symm h]
  rw [Wreath.parity, edgeParity_perm (fun _ _ => Fin.ext) rearrange, edgeParity,
    List.map_cons, List.map_cons, fixed, first, second]
  simp only [inversions, List.map_cons, xorList]
  rcases Nat.lt_or_gt_of_ne (show i.val ≠ j.val from fun e => h (Fin.ext e)) with lt | lt
  · simp [lt, Nat.not_lt_of_ge (Nat.le_of_lt lt), Bool.xor_left_comm]
  · simp [lt, Nat.not_lt_of_ge (Nat.le_of_lt lt), Bool.xor_left_comm]

theorem Shows.swap (s : Shows a p) (i j : Fin n) :
    Shows (ArrayParity.swap a i j) ((switch i j).trans p) := by
  intro k
  change _ = (p (flip i j k)).val
  simp only [get, ArrayParity.swap, Array.getElem_swap, ← Fin.ext_iff, flip]
  split <;> first | exact s _ | split <;> exact s _

private def finish (a : Table n) (b : Bool) : Option Bool :=
  if a.val == Array.range n then some b else none

private def run : Nat → Nat → Table n → Bool → Option Bool
  | 0, _, a, b => finish a b
  | fuel+1, k, a, b =>
    if hi : k < n then
      let i := (⟨k,hi⟩ : Fin n)
      let y := get a i
      if hj : y < n then
        if k = y then run fuel (k+1) a b
        else run fuel k (swap a i ⟨y,hj⟩) (!b)
      else none
    else finish a b

def check (a : Array Nat) := run (2*a.size) 0 (n := a.size) ⟨a,rfl⟩ false

private theorem finish_sound {b c : Bool} (h : finish a b = some c) :
    ∃ p, Shows a p ∧ (b ^^ Wreath.parity p) = c := by
  simp only [finish, beq_iff_eq] at h
  split at h
  · rename_i eq
    refine ⟨Bij.refl _,fun i => ?_, by simpa [Wreath.parity_one] using h⟩
    simp [get, eq, Bij.refl]
  · contradiction

private theorem sound {b c : Bool} {fuel k : Nat} (h : run fuel k a b = some c) :
    ∃ p, Shows a p ∧ (b ^^ Wreath.parity p) = c := by
  induction fuel generalizing k a b with
  | zero => exact finish_sound h
  | succ fuel ih =>
    rw [run] at h
    split at h
    · rename_i hk
      let i : Fin n := ⟨k,hk⟩
      dsimp only at h
      split at h
      · rename_i hy
        let j : Fin n := ⟨get a i,hy⟩
        split at h
        · exact ih h
        · rename_i ne
          obtain ⟨q,hq,eq⟩ := ih h
          have sh := hq.swap i j
          have cancel : swap (swap a i j) i j = a := Subtype.ext (Array.swap_swap ..)
          rw [cancel] at sh
          refine ⟨_,sh,?_⟩
          rw [parity_mul, parity_switch (show i ≠ j from fun e => ne (congrArg Fin.val e))]
          simpa using eq
      · contradiction
    · exact finish_sound h

theorem check_sound {xs : Array Nat} {b : Bool} (ok : check xs = some b) :
    ∃ p : Sym xs.size, Shows ⟨xs,rfl⟩ p ∧ Wreath.parity p = b := by
  obtain ⟨p,h,e⟩ := sound ok
  exact ⟨p,h,by simpa using e⟩

private theorem finish_complete {b : Bool} (s : Shows a p) (fixed : ∀ i, p i = i) :
    finish a b = some (b ^^ Wreath.parity p) := by
  have eq : a.val = Array.range n := by
    refine Array.ext (a.property.trans Array.size_range.symm) ?_
    intro k hk hk'
    let i : Fin n := ⟨k, Nat.lt_of_lt_of_eq hk a.property⟩
    rw [Array.getElem_range]
    exact (s i).trans (congrArg Fin.val (fixed i))
  have one : p = Bij.refl _ := Bij.ext fixed
  simp [finish,eq,one,Wreath.parity_one]

/-- The extra list is ghost state. Each placement adds a different
fixed point, so the search never spends more than two units per point. -/
private theorem complete {fuel k : Nat} (b : Bool) (s : Shows a p)
    (pre : ∀ i : Fin n, i.val < k → p i = i) (credit : List (Fin n))
    (distinct : credit.Nodup) (paid : ∀ i ∈ credit, p i = i)
    (enough : 2*n ≤ fuel + k + credit.length) :
    run fuel k a b = some (b ^^ Wreath.parity p) := by
  induction fuel generalizing k a b p credit with
  | zero =>
    have bound := distinct.length_le_of_subset (show credit ⊆ List.finRange n from
      fun {i} _ => List.mem_finRange i)
    rw [List.length_finRange] at bound
    exact finish_complete s fun i => pre i (by omega)
  | succ fuel ih =>
    rw [run]
    split
    · rename_i hk
      let i : Fin n := ⟨k,hk⟩
      let j := p i
      have getj : get a i = j.val := s i
      dsimp only
      split
      · split
        · rename_i e
          have pi : p i = i := Fin.ext (getj.symm.trans e.symm)
          refine ih _ s ?_ credit distinct paid (by omega)
          intro l hl
          by_cases h : l.val < k
          · exact pre _ h
          · have li : l = i := Fin.ext (show l.val = k by omega)
            rw [li, pi]
        · rename_i ne
          have ij : i ≠ j := fun e => ne ((congrArg Fin.val e).trans getj.symm)
          have moved : p j ≠ j := fun e => ij (p.inj e.symm)
          have preservation (l : Fin n) (hl : p l = l) : (switch i j).trans p l = l := by
            have li : l ≠ i := fun e => ij (by subst l; exact hl.symm)
            have lj : l ≠ j := fun e => moved (e ▸ hl)
            simp [Bij.trans, switch, flip, li, lj, hl]
          have sh := s.swap i j
          have hj : (switch i j).trans p j = j := by
            change p (flip i j j) = j
            simp [flip,Ne.symm ij,j]
          have h := ih (!b) sh (fun t ht => preservation t (pre t ht)) (j::credit)
            (List.nodup_cons.mpr ⟨fun mem => moved (paid j mem),distinct⟩)
            (List.forall_mem_cons.mpr ⟨hj,fun l hl => preservation l (paid l hl)⟩)
            (by rw [List.length_cons]; omega)
          rw [parity_mul, parity_switch ij] at h
          have val : (⟨get a i,by omega⟩ : Fin n) = j := Fin.ext getj
          simp only [← val] at h
          simpa using h
      · exact absurd (getj ▸ j.isLt : get a i < n) (by assumption)
    · exact finish_complete s fun i => pre i (by omega)

theorem check_complete {xs : Array Nat} {p : Sym xs.size} (s : Shows ⟨xs,rfl⟩ p) :
    check xs = some (Wreath.parity p) := by
  simpa [check] using complete (fuel := 2*xs.size) (k := 0) false s
    (by simp) [] (by simp) (by simp) (by simp)

end Canon.ArrayParity
