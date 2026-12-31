import Replay

/-! A closed kernel replay, independent of JSON and the schedule builder. -/
namespace Cert.Examples

def x : Node := ⟨0,1,1,1,0,1,0⟩
def y : Node := ⟨0,0,2,1,0,1,0⟩
def input : List Term := [(⟨[3],[1]⟩,x), (⟨[-1],[1]⟩,swap x)]
def zero : Fraction := ⟨[0],[1]⟩
def result : Claim := ⟨2,⟨[2,-1],[-3,1]⟩,zero,zero⟩
def scale : P := [-6,2]

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
theorem accepted : replay scale [x,y] input result = true := by decide +kernel

theorem order : replay scale [y,x] input result = false := by decide +kernel

theorem missing : replay scale [x] input result = false := by decide +kernel

theorem repeated : replay scale [x,x,y] input result = false := by decide +kernel

theorem wrongSign : replay scale [x,y] [(⟨[3],[1]⟩,x), (⟨[1],[1]⟩,swap x)]
    result = false := by decide +kernel

theorem zeroPivot : P.divides [0] [0,0] [2] = false := by decide +kernel

end Cert.Examples
