import Canon.FlagIncidence.Agreement
import Canon.FlagIncidence.Examples
import Canon.FlagIncidence.Local

/-! # A loop on the right, with a nontrivial kernel -/

namespace Canon.FlagIncidence.Examples.Loop
open QuarticCheck

def both : Matching 2 :=
  (readMatching 2 #[4, 5, 3, 2, 0, 1, 7, 6]).get (by decide +kernel)

def rightSide := Glued.other (Glued.initial 2 1)

theorem replay : PieceReplay both rightSide free pinned :=
  (piece_frame_result (M := both) (C := rightSide) before_ok (by decide +kernel)).2

/-- Reverse the sparse list. The frame chain starts with the leg exchange. -/
def report : Glued.PieceReport 2 :=
  ⟨⟨4, ((Side.free both rightSide).generators replay.free).reverse⟩, 2, 2⟩

theorem report_ok : report.check both rightSide = true := by decide +kernel

theorem agree : replay.Agreement report :=
  replay.agree (Glued.PieceReport.sound report_ok)

/-- The pinned generator flips only the right loop. Dropping this generator
and adjusting both orders preserves the product but fails the frame check. -/
theorem lost_kernel :
    ((Side.pinned both rightSide).generators replay.pinned).map (fun g => g.push.toArray.map Fin.val)
      = [#[0, 1, 2, 3, 4, 5, 7, 6]] ∧
    ({report with generators := report.generators.take 1, kernelOrder := 1, order := 2}).check
      both rightSide = false := by decide +kernel

/-- The same free list also passes a frame check on the local four slots. -/
theorem standalone :
    (Local.frame before false).check (List.finRange 1) (List.finRange 4)
      ((Local.free (show readPiece 1 beforeWord = some before from (Option.some_get _).symm)).generators
        before_verified.1) = some 4 := by decide +kernel

/-! ## A complete gluing with a loop on each side

Both partial words are the checked example above. Use literal involutions
for the glued claim so kernel reduction only needs the eight slot entries. -/

private def flipSlots (a : Vector (Slot 2) (4 * 2))
    (inv : ∀ i : Slot 2, a (a i) = i := by decide +kernel)
    (block : ∀ i : Slot 2, vertex (a i) = vertex (a (slot (vertex i) 0)) := by decide +kernel) :
    Move 2 := ⟨a, a, inv, inv, block, block⟩

private def leftLoop := flipSlots #v[0,1,3,2,4,5,6,7]
private def rightLoop := flipSlots #v[0,1,2,3,4,5,7,6]
private def swapLegs := flipSlots #v[1,0,2,3,5,4,6,7]
private def exchange := flipSlots #v[4,5,6,7,0,1,2,3]
private def leftLegs := flipSlots #v[1,0,2,3,4,5,6,7]
private def rightLegs := flipSlots #v[0,1,2,3,5,4,6,7]

private def joined : Glued.Claim 2 where
  input := both
  rep := (readMatching 2 #[1,0,4,5,2,3,7,6]).get (by decide +kernel)
  transport := flipSlots #v[2,3,0,1,4,5,6,7]
  full := ⟨16, [leftLoop, swapLegs, rightLoop, exchange]⟩
  cut := ⟨8, [leftLoop, swapLegs, rightLoop]⟩
  left := ⟨⟨4, [leftLegs, leftLoop]⟩, 2, 2⟩
  right := ⟨⟨4, [rightLegs, rightLoop]⟩, 2, 2⟩
  orbit := 72
  placements := 2
  matchings := 2
  signs := ⟨.zero, .zero, .zero, .positive, .zero⟩
  basis := [(3,0)]

private def supplied : Glued.Input := ⟨[4,4,3,2], [4,4,3,2], [0,1]⟩

example : ∃ (l : PieceReplay joined.input (Glued.initial 2 1) free pinned)
    (r : PieceReplay joined.input rightSide free pinned),
    l.Agreement joined.left ∧ r.Agreement joined.right := by
  have ok : Glued.check supplied (Glued.initial 2 1) joined = true := by decide +kernel
  exact (gluing_agree ok before_ok before_ok).2.2

end Canon.FlagIncidence.Examples.Loop
