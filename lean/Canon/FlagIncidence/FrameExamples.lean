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

end Canon.FlagIncidence.Examples.Loop
