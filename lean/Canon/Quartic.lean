import Canon.Quartic.Basis
import Canon.Quartic.Certificate
import Canon.Quartic.Character
import Canon.Quartic.CompactSquares
import Canon.Quartic.Directory
import Canon.Quartic.Index
import Canon.Quartic.Monomial
import Canon.Quartic.OrdinaryReplay
import Canon.Quartic.OrdinarySquares
import Canon.Quartic.Probes
import Canon.Quartic.Reduction
import Canon.Quartic.Replay
import Canon.Quartic.Complete
import Canon.Quartic.Sparse
import Canon.Quartic.Tensor

namespace Canon.Quartic

/-- The nontrivial local move for two loops is a reflection in pairing
zero. Both frequencies are in the same orbit, with opposite signs. -/
def reflection : Move := fun x => (1 - x, true, 0)
def doubleLoopTable : Table := fun x => ⟨0, (x == 1, 0), 0, x⟩

theorem double_loop :
    check [reflection] 2 doubleLoopTable ∧
    descriptors [reflection] 2 doubleLoopTable = [⟨0, ⟨1,2⟩, true⟩] := by
  decide +kernel

theorem bad_weight :
    ¬check [reflection] 2 (fun x => ⟨0, (false,0), 0, x⟩) := by
  decide +kernel

theorem incompatible_phases :
    check [reflection, fun x => (x, false, 1)] 2 doubleLoopTable ∧
    descriptors [reflection, fun x => (x, false, 1)] 2 doubleLoopTable = [] := by
  decide +kernel

end Canon.Quartic
