import Canon.FlagIncidence.Quartic
import Canon.FlagIncidence.Boundary

/-!
# Literal mate arrays

There are exactly `4 * n` entries. In an open piece exactly the sentinel
`4 * n` denotes a free flag. A closed word has no sentinel. Both readers
check the shape before constructing any tables and are exact inverses
of the respective writers on their stated domains.
-/

namespace Canon.FlagIncidence

open QuarticCheck

variable {n : Nat} {w : Array Nat}

/-- Slots are read in order, `4*v` through `4*v+3` at vertex `v`. -/
def pieceWord (D : Diagram 2 n (4 * n)) : Array Nat :=
  Array.ofFn fun i => ((D.mate i).map Fin.val).getD (4 * n)

def mateWord (M : Matching n) : Array Nat := pieceWord (quartic M)

@[simp] theorem pieceWord_size (D : Diagram 2 n (4 * n)) : (pieceWord D).size = 4 * n :=
  Array.size_ofFn

@[simp] theorem mateWord_size (M : Matching n) : (mateWord M).size = 4 * n :=
  Array.size_ofFn

@[simp] theorem mateWord_get (M : Matching n) (i : Slot n) :
    (mateWord M)[i.val]? = some (M i).val := by
  simp [mateWord, pieceWord, quartic, coloured]

private def entry (n j : Nat) : Option (Slot n) :=
  if h : j < 4 * n then some ⟨j, h⟩ else none

private def readEntries (n : Nat) (w : Array Nat) (i : Slot n) : Option (Slot n) :=
  entry n (w[i.val]?.getD (4 * n))

private theorem read_entries (D : Diagram 2 n (4 * n)) : readEntries n (pieceWord D) = D.mate := by
  funext i
  unfold readEntries
  simp [pieceWord]
  cases D.mate i <;> simp [entry]

private def partialDiagram (n : Nat) (w : Array Nat) (m : Slot n → Option (Slot n)) :
    Option (Diagram 2 n (4 * n)) :=
  if ok : ∀ i, m i ≠ some i ∧ (m i).bind m = (m i).map (fun _ => i) then
    let D : Diagram 2 n (4 * n) :=
      { vertexColour := cut n
        flagColour := fun _ => 0
        owner := vertex
        mate := m
        reciprocal := fun i j h => by
          have := (ok i).2
          rw [h] at this
          exact this
        distinct := fun i => (ok i).1 }
    if pieceWord D = w then some D else none
  else none

/-- An unmarked quartic piece, including the empty piece. The final
comparison rules out every out-of-range value other than the sentinel. -/
def readPiece (n : Nat) (w : Array Nat) : Option (Diagram 2 n (4 * n)) :=
  if w.size = 4 * n then
    partialDiagram n w (readEntries n w)
  else none

theorem readPiece_iff {D : Diagram 2 n (4 * n)} :
    readPiece n w = some D ↔ D.vertexColour = cut n ∧ D.flagColour = (fun _ => 0) ∧
      D.owner = vertex ∧ pieceWord D = w := by
  constructor
  · intro h
    unfold readPiece at h
    split at h <;> try contradiction
    rw [partialDiagram] at h
    split at h <;> try contradiction
    dsimp only at h
    split at h <;> try contradiction
    cases h
    exact ⟨rfl, rfl, rfl, by assumption⟩
  · rintro ⟨col, flags, owners, rfl⟩
    have ok : ∀ i, D.mate i ≠ some i ∧
        (D.mate i).bind D.mate = (D.mate i).map (fun _ => i) := by
      intro i
      refine ⟨D.distinct i, ?_⟩
      cases h : D.mate i with
      | none => rfl
      | some j => exact D.reciprocal i j h
    rw [readPiece, ite_eq_left (pieceWord_size D), read_entries, partialDiagram, dite_eq_left ok]
    cases D
    dsimp only at col flags owners
    subst_vars
    simp

/-- The two vertex colours are reserved even on an unmarked piece. A
matched flag has global colour 2 and a free one has colour 3 plus its rank. -/
theorem readPiece_pin_colour {D : Diagram 2 n (4 * n)} (h : readPiece n w = some D)
    (i : Slot n) : D.pin.graph.colour (n + i.val) =
      if D.mate i = none then 3 + D.rank i else 2 := by
  rw [Diagram.colour_flag]
  simp only [Diagram.pin, (readPiece_iff.mp h).2.1, Nat.mul_zero, Nat.add_zero]
  split <;> omega

private def closedMatching (n : Nat) (m : Vector (Slot n) (4 * n)) : Option (Matching n) :=
  if ok : ∀ i, m (m i) = i ∧ m i ≠ i then
    some ⟨m, fun i => (ok i).1, fun i => (ok i).2⟩
  else none

/-- A closed word. A missing or out-of-range entry would become a
fixed point, which is rejected by the distinctness check. -/
def readMatching (n : Nat) (w : Array Nat) : Option (Matching n) :=
  if w.size = 4 * n then
    closedMatching n (tab fun i => (readEntries n w i).getD i)
  else none

theorem readMatching_iff {M : Matching n} : readMatching n w = some M ↔ mateWord M = w := by
  constructor
  · intro h
    rw [readMatching] at h
    split at h <;> try contradiction
    rename_i size
    rw [closedMatching] at h
    split at h <;> try contradiction
    rename_i ok
    cases h
    refine Array.ext (by rw [mateWord_size, size]) (fun x hx hw => ?_)
    let i : Slot n := ⟨x, by omega⟩
    have hit : ((readEntries n w i).getD i).val = w[x] := by
      have ne := (ok i).2
      rw [tab_apply] at ne
      unfold readEntries entry at ne ⊢
      simp only [i, Array.getElem?_eq_getElem hw, Option.getD_some] at ne ⊢
      split <;> simp_all
    simp only [mateWord, pieceWord, Array.getElem_ofFn]
    change ((tab (fun i => (readEntries n w i).getD i)) i).val = _
    rwa [tab_apply]
  · rintro rfl
    have eq : tab (fun i => (readEntries n (mateWord M) i).getD i) = M.mate := by
      apply Table.ext
      intro i
      rw [tab_apply, mateWord, read_entries]
      rfl
    rw [readMatching, ite_eq_left (mateWord_size M), eq, closedMatching]
    have valid : ∀ i, M.mate (M.mate i) = i ∧ M.mate i ≠ i := fun i => ⟨M.invol i, M.ne i⟩
    rw [dite_eq_left valid]

end Canon.FlagIncidence
