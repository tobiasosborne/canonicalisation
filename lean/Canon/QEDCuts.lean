import Canon.QEDGraph

/-!
# Online bridge detection for QED cores

A rooted spanning tree of the contracted core tags each vertex by the
bits on its root path. We only require the local certificate for each bit:
exactly the chosen tree edge changes that bit. A chord clears every
pending bit in the XOR of its endpoints. This file proves the test
equivalent to deletion-connectivity on the actual multigraph, retaining
parallel edges and self-loops.
-/
namespace Canon.QEDCuts

open QEDGraph

abbrev Edge := Nat × Nat

variable {n : Nat} {e : Edge} {rest chords : List Edge}
variable {side : Nat → Bool}

/-- The two sides of one distinguished tree edge. The edge occurrence
is given separately so equal endpoints of parallel edges cause no erasure. -/
structure Cut (n : Nat) (e : Edge) (rest : List Edge) (side : Nat → Bool) : Prop where
  spanning : Connected n (e :: rest)
  bound : e.1 < n ∧ e.2 < n
  changes : side e.1 ≠ side e.2
  constant : ∀ a ∈ rest, side a.1 = side a.2

private theorem eq_other {a b c : Bool} (ne : a ≠ b) : c ≠ a ↔ c = b := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Two colourings changing across exactly this edge agree up to complement.
Here the second colouring is the predicate `S`. -/
private theorem determined (c : Cut n e rest side) (S : Nat → Prop)
    (internal : ∀ a ∈ rest, S a.1 ↔ S a.2) (split : ¬ (S e.1 ↔ S e.2))
    (x : Nat) (hx : x < n) :
    (S x ↔ S e.1) ↔ side x = side e.1 := by
  let P := fun y => (S y ↔ S e.1) ↔ side y = side e.1
  have stable : ∀ a ∈ e :: rest, P a.1 ↔ P a.2 := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · simp [P, Ne.symm c.changes, show ¬ (S a.2 ↔ S a.1) from fun h => split h.symm]
    · unfold P
      rw [internal a ha, c.constant a ha]
  exact c.spanning.all stable c.bound.1 (by simp [P]) hx

theorem deletion_iff (c : Cut n e rest side)
    (bounded : ∀ a ∈ chords, a.1 < n ∧ a.2 < n) :
    Connected n (rest ++ chords) ↔ ∃ a ∈ chords, side a.1 ≠ side a.2 := by
  constructor
  · intro connected
    apply Classical.byContradiction
    intro no
    have same : ∀ a ∈ rest ++ chords, side a.1 = side a.2 := by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact c.constant a ha
      · exact Decidable.byContradiction fun h => no ⟨_, ha, h⟩
    exact c.changes (connected.all (S := fun v => side e.1 = side v)
      (fun a ha => by rw [same a ha]) c.bound.1 rfl c.bound.2)
  · rintro ⟨a, ha, cross⟩
    refine (connected_iff_cut _ _).mpr ⟨c.spanning.1, ?_⟩
    intro S zero no
    have internal : ∀ b ∈ rest, S b.1 ↔ S b.2 :=
      fun b hb => no b (List.mem_append_left _ hb)
    have along : S a.1 ↔ S a.2 := no a (List.mem_append_right _ ha)
    have across : S e.1 ↔ S e.2 := by
      apply Classical.byContradiction
      intro split
      have left := determined c S internal split _ (bounded a ha).1
      have right := determined c S internal split _ (bounded a ha).2
      have agree : side a.1 = side e.1 ↔ side a.2 = side e.1 := by
        rw [← left, ← right, along]
      apply cross
      by_cases h : side a.1 = side e.1
      · exact h.trans (agree.mp h).symm
      · exact ((eq_other c.changes).mp h).trans
          ((eq_other c.changes).mp (fun j => h (agree.mpr j))).symm
    apply (connected_iff_cut _ _).mp c.spanning |>.2 S zero
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact across
    · exact internal b hb

/-- Deleting any chord retains the whole spanning tree. -/
theorem delete_chord {tree : List Edge} (h : Connected n tree) (remaining : List Edge) :
    Connected n (tree ++ remaining) :=
  ⟨h.1, fun v hv => (h.2 v hv).mono fun _ ha => List.mem_append_left _ ha⟩

/-- OR of the paths bypassed by chord insertions. -/
def covered (route : Nat → Nat) : List Edge → Nat
  | [] => 0
  | a :: as => (route a.1 ^^^ route a.2) ||| covered route as

private theorem xor_true (a b : Bool) : (a ^^ b) = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

theorem bit_covered (route : Nat → Nat) (i : Nat) (extra : List Edge) :
    (covered route extra).testBit i = true ↔
    ∃ a ∈ extra, (route a.1).testBit i ≠ (route a.2).testBit i := by
  induction extra with
  | nil => simp [covered]
  | cons a as ih =>
    simp only [covered, Nat.testBit_or, Nat.testBit_xor, Bool.or_eq_true, xor_true, ih,
      List.mem_cons, or_and_right, exists_or, exists_eq_left]

/-- Word-level bridge test with deletion semantics. -/
theorem bit_exact (route : Nat → Nat) (i : Nat)
    (c : Cut n e rest fun v => (route v).testBit i)
    (bounded : ∀ a ∈ chords, a.1 < n ∧ a.2 < n) :
    (covered route chords).testBit i = true ↔ Connected n (rest ++ chords) := by
  rw [bit_covered, deletion_iff c bounded]

/-- A new tree edge has a fresh bit, so none of the earlier chords could
already have cleared it. -/
theorem new_bit {route : Nat → Nat} {i : Nat}
    (old : ∀ a ∈ chords, (route a.1).testBit i = false ∧ (route a.2).testBit i = false) :
    (covered route chords).testBit i = false := by
  rw [← Bool.not_eq_true, bit_covered]
  rintro ⟨a, ha, ne⟩
  exact ne ((old a ha).1.trans (old a ha).2.symm)

/-! ## Subdivision by a new external photon at vertex n -/

variable {a b : Nat}

private theorem lift_cut {S : Nat → Prop} (ha : a < n)
    (bounds : ∀ t ∈ rest, t.1 < n ∧ t.2 < n)
    (zero : S 0) (stable : ∀ t ∈ rest, S t.1 ↔ S t.2) :
    let T := fun v => S (if v = n then a else v)
    T 0 ∧ (T a ↔ T n) ∧ ∀ t ∈ rest, T t.1 ↔ T t.2 := by
  dsimp only
  refine ⟨by simpa [show 0 ≠ n by omega] using zero, by simp [Nat.ne_of_lt ha], ?_⟩
  intro t ht
  simpa [Nat.ne_of_lt (bounds t ht).1, Nat.ne_of_lt (bounds t ht).2] using stable t ht

/-- Subdividing a chosen arc preserves connectivity, even if some *other*
edge has already been removed from the multigraph. -/
theorem subdivision (ha : a < n) (hb : b < n)
    (bounds : ∀ t ∈ rest, t.1 < n ∧ t.2 < n) :
    Connected (n + 1) ((a,n) :: (n,b) :: rest) ↔ Connected n ((a,b) :: rest) := by
  rw [connected_iff_cut, connected_iff_cut]
  simp only [List.forall_mem_cons]
  constructor
  · intro old
    refine ⟨by omega, fun S z stable v hv => ?_⟩
    obtain ⟨zero, across, within⟩ := lift_cut ha bounds z stable.2
    have right : S (if n = n then a else n) ↔ S (if b = n then a else b) := by
      simpa [Nat.ne_of_lt hb] using stable.1
    have reached := old.2 (fun v => S (if v = n then a else v)) zero ⟨across, right, within⟩ v (by omega)
    simpa [Nat.ne_of_lt hv] using reached
  · intro core
    refine ⟨by omega, fun S z stable v hv => ?_⟩
    have reach := core.2 S z ⟨stable.1.trans stable.2.1, stable.2.2⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hv) with rfl | lt
    · exact stable.1.mp (reach _ ha)
    · exact reach _ lt

/-- With either one of the two new halves removed, the fresh point is a
leaf. Connectivity is then exactly connectivity with the old arc removed. -/
theorem leaf (ha : a < n) (bounds : ∀ t ∈ rest, t.1 < n ∧ t.2 < n) :
    Connected (n + 1) ((a,n) :: rest) ↔ Connected n rest := by
  rw [connected_iff_cut, connected_iff_cut]
  simp only [List.forall_mem_cons]
  constructor
  · intro old
    refine ⟨by omega, fun S z stable v hv => ?_⟩
    obtain ⟨zero, across, within⟩ := lift_cut ha bounds z stable
    have reached := old.2 (fun v => S (if v = n then a else v)) zero ⟨across, within⟩ v (by omega)
    simpa [Nat.ne_of_lt hv] using reached
  · intro core
    refine ⟨by omega, fun S z stable v hv => ?_⟩
    have reach := core.2 S z stable.2
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hv) with rfl | lt
    · exact stable.1.mp (reach _ ha)
    · exact reach _ lt

/-- An insertion on an external fermion end introduces a bridge. -/
theorem isolated (pos : 0 < n) (bounds : ∀ t ∈ rest, t.1 < n ∧ t.2 < n) :
    ¬ Connected (n + 1) rest := by
  intro h
  have reached := h.all (S := fun v => v < n)
    (fun t ht => iff_of_true (bounds t ht).1 (bounds t ht).2) (Nat.zero_lt_succ n) pos (Nat.lt_succ_self n)
  exact Nat.lt_irrefl _ reached

end Canon.QEDCuts
