import Canon.Glued.Frame

/-!
# An ordered quartic cut and its inverse

The caller supplies the two partial wirings in local coordinates and a
bijection of their free legs. Checking by cutting the proposed matching
recovers every entry of these three tables. Injectivity proves that the
producer cannot substitute another closed matching.
-/

namespace Canon.Glued

open QuarticCheck Matching

abbrev Side (n : Nat) := Fin n → Bool

variable {n : Nat}

/-- The first k vertices are on the left. -/
def initial (n k : Nat) : Side n := fun v => decide (v.val < k)

def other (C : Side n) : Side n := fun v => !C v

@[simp] theorem other_other (C : Side n) : other (other C) = C := by
  funext v
  simp [other]

/-- The selected slots in increasing order. -/
def flags (C : Side n) : List (Slot n) :=
  (List.finRange (4 * n)).filter fun s => C (vertex s)

@[simp] theorem mem_flags {C : Side n} {s : Slot n} : s ∈ flags C ↔ C (vertex s) = true := by
  simp [flags]

/-- Partial mates use the length of the local word as the free sentinel. -/
def part (M : Matching n) (C : Side n) : List Nat :=
  (flags C).map fun s => (flags C).idxOf (M s)

/-- Free slots in their boundary order. -/
def legs (M : Matching n) (C : Side n) : List (Slot n) :=
  (flags C).filter fun s => !C (vertex (M s))

@[simp] theorem mem_legs {M : Matching n} {C : Side n} {s : Slot n} :
    s ∈ legs M C ↔ C (vertex s) = true ∧ C (vertex (M s)) = false := by
  simp [legs]

theorem across {M : Matching n} {C : Side n} {s : Slot n} (hs : s ∈ legs M C) :
    M s ∈ legs M (other C) := by
  obtain ⟨hl, hr⟩ := mem_legs.mp hs
  simp [other, M.invol, hl, hr]

/-- Each leg has one partner on the opposite side and this map is invertible. -/
def partners (M : Matching n) (C : Side n) :
    CycleSymmetry.Bij {s // s ∈ legs M C} {s // s ∈ legs M (other C)} where
  toFun s := ⟨M s.val, across s.property⟩
  inv t := ⟨M t.val, by simpa using across t.property⟩
  left s := Subtype.ext (M.invol s.val)
  right t := Subtype.ext (M.invol t.val)

/-- Original problem, with the two vertex counts supplied separately. -/
structure Input where
  left : List Nat
  right : List Nat
  joining : List Nat
  deriving DecidableEq, Repr

def split (M : Matching n) (C : Side n) : Input :=
  ⟨part M C, part M (other C), (legs M C).map fun s => (legs M (other C)).idxOf (M s)⟩

private theorem index_inj {l : List (Slot n)} {s t : Slot n}
    (mem : s ∈ l) (e : l.idxOf s = l.idxOf t) : s = t := by
  have hs := List.idxOf_lt_length_iff.mpr mem
  have ht := hs
  rw [e] at ht
  exact (List.getElem_idxOf hs).symm.trans
    ((congrArg (fun i : Fin l.length => l[i]) (Fin.ext e : (⟨_, hs⟩ : Fin l.length) = ⟨_, ht⟩)).trans
      (List.getElem_idxOf ht))

private theorem legs_of_part {C : Side n} {M N : Matching n} (h : part M C = part N C) :
    legs M C = legs N C := by
  refine List.filter_congr fun s hs => congrArg (!·) (Bool.eq_iff_iff.mpr ?_)
  rw [← mem_flags, ← mem_flags, ← List.idxOf_lt_length_iff, ← List.idxOf_lt_length_iff,
    List.map_inj_left.mp h s hs]

/-- The proposed closed mate word is uniquely determined by the caller's
input, even for empty sides and for a joining with no pairs. -/
theorem split_inj {C : Side n} {M N : Matching n} (e : split M C = split N C) : M = N := by
  obtain ⟨hl, hr, hj⟩ := Input.mk.inj e
  rw [← legs_of_part hl, ← legs_of_part hr] at hj
  have left (s : Slot n) (hs : C (vertex s) = true) : M s = N s := by
    cases h : C (vertex (M s)) with
    | true => exact index_inj (mem_flags.mpr h) (List.map_inj_left.mp hl s (mem_flags.mpr hs))
    | false =>
      have free : s ∈ legs M C := mem_legs.mpr ⟨hs, h⟩
      exact index_inj (across free) (List.map_inj_left.mp hj s free)
  apply Matching.ext
  intro s
  cases hs : C (vertex s) with
  | true => exact left s hs
  | false =>
    cases h : C (vertex (M s)) with
    | true =>
      have eq := left (M s) h
      rw [M.invol] at eq
      conv => rhs; rw [eq, N.invol]
    | false =>
      have hs' : other C (vertex s) = true := by simp [other, hs]
      have h' : other C (vertex (M s)) = true := by simp [other, h]
      exact index_inj (mem_flags.mpr h') (List.map_inj_left.mp hr s (mem_flags.mpr hs'))

/-! ## Wiring in the ambient slot set -/

/-- Internal wires of just one piece. All other slots are fixed points. -/
def internal (M : Matching n) (C : Side n) (s : Slot n) : Slot n :=
  if C (vertex s) && C (vertex (M s)) then M s else s

/-- Only the wires crossing between the two pieces. -/
def bridge (M : Matching n) (C : Side n) (s : Slot n) : Slot n :=
  if C (vertex s) == C (vertex (M s)) then s else M s

/-- Join two internal wirings by using the connecting wires at free ends. -/
def close (L R F : Slot n → Slot n) (s : Slot n) : Slot n :=
  if L s ≠ s then L s else if R s ≠ s then R s else F s

theorem internal_twice (M : Matching n) (C : Side n) (s : Slot n) :
    internal M C (internal M C s) = s := by
  cases hs : C (vertex s) <;> cases ht : C (vertex (M s)) <;>
    simp [internal, hs, ht, M.invol]

theorem internal_eq {M : Matching n} {C : Side n} {s : Slot n} :
    internal M C s ≠ s ↔ C (vertex s) = true ∧ C (vertex (M s)) = true := by
  cases hs : C (vertex s) <;> cases ht : C (vertex (M s)) <;>
    simp [internal, hs, ht, M.ne]

/-- The literal gluing operation recovers the submitted matching. -/
theorem close_split (M : Matching n) (C : Side n) :
    close (internal M C) (internal M (other C)) (bridge M C) = fun s => M s := by
  funext s
  cases hs : C (vertex s) <;> cases ht : C (vertex (M s)) <;>
    simp [close, internal, bridge, other, hs, ht, M.ne]

/-- The induced action on a wiring by a slot pushforward. -/
def carry (g : Move n) (F : Slot n → Slot n) (s : Slot n) : Slot n := g (F (g.inv s))

theorem carry_iff {g : Move n} {F U : Slot n → Slot n} :
    carry g F = U ↔ ∀ s, U (g s) = g (F s) := by
  constructor
  · rintro rfl s
    rw [carry, Move.inv_apply_apply]
  · intro h
    funext s
    exact (h (g.inv s)).symm.trans (by rw [Move.apply_inv_apply])

/-- Gluing is equivariant when the connecting wires move with the pieces. -/
theorem carry_close (g : Move n) (L R F : Slot n → Slot n) :
    carry g (close L R F) = close (carry g L) (carry g R) (carry g F) := by
  refine carry_iff.mpr fun s => ?_
  have eq (U : Slot n → Slot n) : carry g U (g s) = g (U s) := by rw [carry, Move.inv_apply_apply]
  simp only [close, eq]
  have cancel (t : Slot n) : g t = g s ↔ t = s := ⟨g.inj, congrArg _⟩
  simp only [ne_eq, cancel]
  split
  · rfl
  · split <;> rfl

end Canon.Glued
