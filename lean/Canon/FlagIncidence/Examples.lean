import Canon.FlagIncidence.Replay

/-!
# Replay from literal quartic words

These are small, complete certificates from the sparse producer. Both
the graph and every check are evaluated in the proofs. The certificates
carry neither a trusted order nor a trusted graph isomorphism.
-/

namespace Canon.FlagIncidence.Examples

open QuarticCheck Sparse
open CycleSymmetry (Size)

namespace Loop

/-- Two open flags and one loop. Move the loop past the open flags. -/
def beforeWord : Array Nat := #[4, 4, 3, 2]
def afterWord : Array Nat := #[1, 0, 4, 4]

def before := (readPiece 1 beforeWord).get (by decide +kernel)
def after := (readPiece 1 afterWord).get (by decide +kernel)

def free : Coverage.Certificate where
  image := #[0, 1, 2, 3, 4]
  representative := ⟨#[0, 2, 2, 2, 2], #[[1, 2, 3, 4], [0], [0], [0, 4], [0, 3]]⟩
  trace := [4, 0, 5, 0, 5, 0]
  generators := [#[0, 1, 2, 4, 3], #[0, 2, 1, 3, 4]]
  order := 4
  proof := [.split [⟨1, none⟩, ⟨2, some (1, 1)⟩],
    .split [⟨3, none⟩, ⟨4, some (3, 0)⟩], .leaf]

def pinned : Coverage.Certificate where
  image := #[0, 3, 4, 1, 2]
  representative := ⟨#[0, 2, 2, 3, 4], #[[1, 2, 3, 4], [0, 2], [0, 1], [0], [0]]⟩
  trace := [2, 0, 5, 0]
  generators := [#[0, 1, 2, 4, 3]]
  order := 2
  proof := [.split [⟨3, none⟩, ⟨4, some (3, 0)⟩], .leaf]

def free' : Coverage.Certificate :=
  { free with
    image := pinned.image
    generators := free.generators.reverse
    proof := [.split [⟨3, none⟩, ⟨4, some (3, 1)⟩],
      .split [⟨1, none⟩, ⟨2, some (1, 0)⟩], .leaf] }

def pinned' : Coverage.Certificate :=
  { pinned with
    image := free.image
    generators := [#[0, 2, 1, 3, 4]]
    proof := [.split [⟨1, none⟩, ⟨2, some (1, 0)⟩], .leaf] }

theorem before_ok : checkPiece 1 beforeWord free pinned = true := by cbv

theorem after_ok : checkPiece 1 afterWord free' pinned' = true := by cbv

theorem before_verified : Coverage.Verified before.graph free ∧
    Coverage.Verified before.pin.graph pinned := by
  have ok := before_ok
  rw [checkPiece, show readPiece 1 beforeWord = some before from (Option.some_get _).symm] at ok
  exact ⟨Coverage.sound (Bool.and_eq_true_iff.mp ok).1,
    Coverage.sound (Bool.and_eq_true_iff.mp ok).2⟩

theorem after_verified : Coverage.Verified after.pin.graph pinned' := by
  have ok := after_ok
  rw [checkPiece, show readPiece 1 afterWord = some after from (Option.some_get _).symm] at ok
  exact Coverage.sound (Bool.and_eq_true_iff.mp ok).2

/-- Flip the ends of the loop, exchange the two open legs, or do both.
Only flipping the loop acts trivially on the boundary. -/
theorem orders : Size (Transport before before) 4 ∧
    Size {t : Transport before before // t.FixesBoundary} 2 ∧
    Size {p // ∃ t : Transport before before, t.onLeg = p} 2 := by
  obtain ⟨v, w⟩ := before_verified
  obtain ⟨r, image, eq⟩ := numbered_boundary_order v w
  change r * 2 = 4 at eq
  have : r = 2 := by omega
  exact ⟨checked_order v, CycleSymmetry.Size.via (pinBij before before).symm (checked_order w),
    this ▸ image⟩

/-- Common pinned representatives give a map 0 ↦ 2, 1 ↦ 3 on the open
slots while preserving both leg numbers. -/
def route := (through before_verified.2 after_verified rfl).unpin

theorem route_legs : (∀ i, (route.onLeg i).val = i.val) ∧
    route.flag 0 = 2 ∧ route.flag 1 = 3 := by
  refine ⟨route.fixesBoundary_iff_onLeg.mp (Transport.unpin_fixes _), ?_⟩
  decide +kernel

/-- Swapping just the leg images is a free isomorphism only. -/
theorem wrong_order :
    Coverage.checkIso before.graph after.graph #[0, 4, 3, 1, 2] = true ∧
    Coverage.checkIso before.pin.graph after.pin.graph #[0, 4, 3, 1, 2] = false := by cbv

end Loop

namespace Parallel

open Matching

def word : Array Nat := #[4, 5, 6, 7, 0, 1, 2, 3]
def matching : Matching 2 := (readMatching 2 word).get (by decide +kernel)

def marked : Coverage.Certificate where
  image := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  representative := ⟨#[0, 1, 2, 2, 2, 2, 2, 2, 2, 2],
    #[[2, 3, 4, 5], [6, 7, 8, 9], [0, 6], [0, 7], [0, 8], [0, 9], [1, 2], [1, 3], [1, 4], [1, 5]]⟩
  trace := [4, 0, 10, 0, 10, 0, 10, 0]
  generators := [#[0, 1, 2, 3, 5, 4, 6, 7, 9, 8], #[0, 1, 2, 4, 3, 5, 6, 8, 7, 9],
    #[0, 1, 3, 2, 4, 5, 7, 6, 8, 9]]
  order := 24
  proof := [.split [⟨2, none⟩, ⟨3, some (2, 2)⟩, ⟨4, some (3, 1)⟩, ⟨5, some (4, 0)⟩],
    .split [⟨3, none⟩, ⟨4, some (3, 1)⟩, ⟨5, some (4, 0)⟩],
    .split [⟨4, none⟩, ⟨5, some (4, 0)⟩], .leaf]

def exchange : Count.Gen := #[1, 0, 6, 7, 8, 9, 2, 3, 4, 5]

def unmarked : Coverage.Certificate :=
  { marked with
    representative := { marked.representative with colours := #[0, 0, 2, 2, 2, 2, 2, 2, 2, 2] }
    trace := [0, 8, 0, 10, 0, 10, 0, 10, 0]
    generators := marked.generators ++ [exchange]
    order := 48
    proof := .split [⟨0, none⟩, ⟨1, some (0, 3)⟩] :: marked.proof }

theorem marked_ok : checkQuartic 2 1 word marked = true := by cbv

theorem unmarked_ok : checkQuartic 2 2 word unmarked = true := by cbv

theorem verified : Coverage.Verified (quartic matching).graph unmarked ∧
    Coverage.Verified (quartic matching 1).graph marked := by
  have a := unmarked_ok
  have b := marked_ok
  rw [checkQuartic, show readMatching 2 word = some matching from (Option.some_get _).symm] at a b
  exact ⟨Coverage.sound (Bool.and_eq_true_iff.mp a).2,
    Coverage.sound (Bool.and_eq_true_iff.mp b).2⟩

/-- All 4! permutations of the lines survive the cut. Forgetting the
cut admits exchange of the two vertices as well. -/
theorem orders : Size (Aut matching) 48 ∧ Size {g // Preserves matching 1 g} 24 ∧
    Size {side // ∃ a : Aut matching, carry a.val (cut 1) = side} 2 := by
  obtain ⟨v, w⟩ := verified
  obtain ⟨r, image, eq⟩ := cut_order v w
  change r * 24 = 48 at eq
  have : r = 2 := by omega
  exact ⟨unmarked_order v, quartic_order w, this ▸ image⟩

theorem exchange_test :
    Coverage.checkIso (quartic matching).graph (quartic matching).graph exchange = true ∧
    Coverage.checkIso (quartic matching 1).graph (quartic matching 1).graph exchange = false := by cbv

/-- Changing just the reported order produces an invalid proof. -/
theorem corrupted : checkQuartic 2 1 word {marked with order := 48} = false := by cbv

/-- A different slot ordering of the same four lines. -/
def crossedWord : Array Nat := #[4, 7, 5, 6, 0, 2, 3, 1]
def crossed : Matching 2 := (readMatching 2 crossedWord).get (by decide +kernel)

def crossedCert : Coverage.Certificate :=
  { unmarked with
    image := #[0, 1, 2, 3, 4, 5, 6, 8, 9, 7]
    generators := [#[0, 1, 2, 3, 5, 4, 6, 8, 7, 9], #[0, 1, 2, 4, 3, 5, 6, 9, 8, 7],
      #[0, 1, 3, 2, 4, 5, 9, 7, 8, 6], #[1, 0, 6, 7, 8, 9, 2, 5, 3, 4]] }

theorem crossed_ok : Coverage.Verified (quartic crossed).graph crossedCert :=
  Coverage.sound (by cbv)

def straighten : Move 2 := toMove (through crossed_ok verified.1 rfl)

theorem straighten_ok : Maps straighten crossed matching ∧
    (Array.ofFn fun i => (straighten i).val) = #[0, 1, 2, 3, 4, 6, 7, 5] := by
  exact ⟨toMove_maps _, by decide +kernel⟩

end Parallel

/-- Nullary vertices remain visible, including the distinction between
equal and different colours. -/
def scalars (c : Fin 2 → Fin 2) : Diagram 2 2 0 where
  vertexColour := c
  flagColour := Fin.elim0
  owner := Fin.elim0
  mate := Fin.elim0
  reciprocal i := Fin.elim0 i
  distinct i := Fin.elim0 i

theorem nullary :
    Coverage.checkIso (scalars (cut 2)).graph (scalars (cut 2)).graph #[1, 0] = true ∧
    Coverage.checkIso (scalars (cut 1)).graph (scalars (cut 1)).graph #[1, 0] = false := by cbv

/-- Reject short words, fixed points, asymmetric pairs, a free slot in a
closed matching, a spurious sentinel and an oversized cut. -/
theorem malformed :
    (readMatching 1 #[1, 0]).isNone ∧ (readPiece 1 #[0, 4, 4, 4]).isNone ∧
    (readPiece 1 #[1, 4, 4, 4]).isNone ∧ (readMatching 1 #[1, 0, 4, 4]).isNone ∧
    (readPiece 1 #[1, 0, 4, 5]).isNone ∧ checkQuartic 2 3 Parallel.word Parallel.unmarked = false := by
  decide +kernel

end Canon.FlagIncidence.Examples
