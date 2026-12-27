import Std

namespace Canon

abbrev Word := List Nat
abbrev State := Word × Bool

structure Generator where
  negative : Bool
  positions : List Nat
  labels : List Nat
  deriving Repr, DecidableEq

/-- Pull back positions, push forward labels, and toggle the sign if negative. -/
def Generator.step (g : Generator) (s : State) : State :=
  (g.positions.map (fun i => g.labels[(s.1[i]?.getD 0)]?.getD 0), s.2 ^^ g.negative)

def ValidWord (n m : Nat) (x : Word) : Prop :=
  x.length = n ∧ ∀ a ∈ x, a < m

def Generator.Valid (g : Generator) (n m : Nat) : Prop :=
  g.positions.Perm (List.range n) ∧ g.labels.Perm (List.range m)

-- Guard the sort and allocate only by the length of the supplied table.
private def checkPerm (k : Nat) (xs : List Nat) : Bool :=
  let len := xs.length
  len == k && xs.mergeSort == List.range len

private theorem checkPerm_iff {k : Nat} {xs : List Nat} :
    checkPerm k xs = true ↔ xs.Perm (List.range k) := by
  have perm := List.mergeSort_perm xs (fun a b => decide (a ≤ b))
  simp only [checkPerm, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨rfl, eq⟩
    exact perm.symm.trans (.of_eq eq)
  · intro h
    have len := h.length_eq.trans List.length_range
    refine ⟨len, ?_⟩
    rw [len]
    apply List.Perm.eq_of_pairwise (le := (· ≤ ·))
      (fun _ _ _ _ => Nat.le_antisymm) _ List.pairwise_le_range (perm.trans h)
    simpa using List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by simp; exact fun _ _ _ => Nat.le_trans)
      (by simp; exact Nat.le_total) xs

/-- Check dimensions, the input alphabet, and both tables of every generator. -/
def validInput (n m : Nat) (x : Word) (gs : List Generator) : Bool :=
  (x.length == n && x.all (fun a => decide (a < m))) &&
    gs.all (fun g => checkPerm n g.positions && checkPerm m g.labels)

variable {n m : Nat} {x : Word} {gs : List Generator} {g : Generator} {s t : State}

theorem validInput_iff :
    validInput n m x gs = true ↔ ValidWord n m x ∧ ∀ g ∈ gs, g.Valid n m := by
  simp only [validInput, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    checkPerm_iff, ValidWord, Generator.Valid]

theorem Generator.step_sign (g : Generator) (s : State) :
    (g.step s).2 = (s.2 ^^ g.negative) := rfl

namespace Generator.Valid

theorem positions_length (hg : g.Valid n m) : g.positions.length = n :=
  hg.1.length_eq.trans List.length_range

theorem labels_length (hg : g.Valid n m) : g.labels.length = m :=
  hg.2.length_eq.trans List.length_range

theorem step_length (hg : g.Valid n m) (s : State) : (g.step s).1.length = n :=
  (List.length_map _).trans hg.positions_length

theorem position_index (hg : g.Valid n m) (hx : ValidWord n m x) {j : Nat}
    (hj : j < g.positions.length) : g.positions[j] < x.length := by
  rw [hx.1]
  exact List.mem_range.mp (hg.1.subset (List.getElem_mem hj))

theorem label_index (hg : g.Valid n m) (hx : ValidWord n m x) {i : Nat}
    (hi : i < x.length) : x[i] < g.labels.length := by
  rw [hg.labels_length]
  exact hx.2 _ (List.getElem_mem hi)

private theorem lookup (hg : g.Valid n m) (hx : ValidWord n m x) {i : Nat}
    (hi : i < x.length) :
    g.labels[(x[i]?.getD 0)]?.getD 0 = g.labels[x[i]]'(hg.label_index hx hi) := by
  simp only [List.getElem?_eq_getElem hi, Option.getD_some,
    List.getElem?_eq_getElem (hg.label_index hx hi)]

/-- The two default branches in `step` are unreachable at every output index. -/
theorem step_getElem (hg : g.Valid n m) (hs : ValidWord n m s.1) {j : Nat} (hj : j < n) :
    let hp := Nat.lt_of_lt_of_eq hj hg.positions_length.symm
    let hi := hg.position_index hs hp
    (g.step s).1[j]'(Nat.lt_of_lt_of_eq hj (hg.step_length s).symm) =
      g.labels[s.1[g.positions[j]'hp]'hi]'(hg.label_index hs hi) := by
  simp only [Generator.step, List.getElem_map]
  exact hg.lookup hs _

theorem step_valid (hg : g.Valid n m) (hs : ValidWord n m s.1) :
    ValidWord n m (g.step s).1 := by
  refine ⟨hg.step_length s, ?_⟩
  intro b hb
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  rw [hg.step_getElem hs (Nat.lt_of_lt_of_eq hj (hg.step_length s))]
  exact List.mem_range.mp (hg.2.subset (List.getElem_mem _))

/-- Restricting to valid words makes the full signed state recoverable. -/
theorem step_injective (hg : g.Valid n m) (hs : ValidWord n m s.1)
    (ht : ValidWord n m t.1) (h : g.step s = g.step t) : s = t := by
  apply Prod.ext _ (Bool.xor_left_inj.mp (congrArg Prod.snd h))
  apply List.ext_getElem (hs.1.trans ht.1.symm)
  intro i his hit
  have hi : i ∈ g.positions :=
    hg.1.mem_iff.mpr (List.mem_range.mpr (Nat.lt_of_lt_of_eq his hs.1))
  have eq := List.map_inj_left.mp (congrArg Prod.fst h) i hi
  rw [hg.lookup hs his, hg.lookup ht hit] at eq
  exact (hg.2.nodup_iff.mpr List.nodup_range).getElem_inj.mp eq

end Generator.Valid
end Canon
