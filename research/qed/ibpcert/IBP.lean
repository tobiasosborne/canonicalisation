import Indices

/-! The executable IBP rows below are consequences of the earlier
divergence and routing hypotheses. All pivots are undivided. -/
set_option autoImplicit false
namespace Cert
open Lean.Grind
attribute [local instance] Ring.intCast

def cross (a b c h u v : Int) : Eqn :=
  ⟨[2*b], [
    ([-2*u-2-b-h,1], ⟨0,a,b,c,h,u+1,v⟩),
    ([b], ⟨0,a-1,b+1,c,h,u+1,v⟩),
    ([h], ⟨0,a,b,c-1,h+1,u+1,v⟩),
    ([b], ⟨0,a,b+1,c,h-1,u,v+1⟩),
    ([h-b], ⟨0,a,b,c,h,u,v+1⟩),
    ([-h], ⟨0,a,b-1,c,h+1,u,v+1⟩),
    ([u], ⟨0,a-1,b,c,h,u+1,v+1⟩),
    ([u], ⟨0,a,b,c,h-1,u+1,v+1⟩),
    ([-u], ⟨0,a,b-1,c,h,u+1,v+1⟩),
    ([-u], ⟨0,a,b,c-1,h,u+1,v+1⟩)]⟩

def side (a b c h u v : Int) : Eqn :=
  ⟨[b], [
    ([-2*u-2-b-h,1], ⟨0,a,b,c,h,u+1,v⟩),
    ([b], ⟨0,a-1,b+1,c,h,u+1,v⟩),
    ([h], ⟨0,a,b,c-1,h+1,u+1,v⟩),
    ([-h], ⟨0,a,b,c,h+1,u,v⟩)]⟩

def centre (a h u v : Int) : Eqn :=
  ⟨[2*a], [
    ([2*a+u+v,-1], ⟨0,a,1,1,h,u,v⟩),
    ([h], ⟨0,a,1,1,h+1,u-1,v⟩),
    ([h], ⟨0,a,1,1,h+1,u,v-1⟩),
    ([2*h], ⟨0,a,1,1,h+1,u,v⟩),
    ([u], ⟨0,a-1,1,1,h,u+1,v⟩),
    ([v], ⟨0,a-1,1,1,h,u,v+1⟩)]⟩

def numerator (h u v : Int) : Eqn :=
  ⟨[-u-2-h,1], [
    ([1], ⟨0,1,2,1,h+1,u-1,v-1⟩),
    ([-1], ⟨0,0,2,1,h,u,v⟩),
    ([-h-1], ⟨0,1,1,1,h+2,u-1,v-1⟩),
    ([1-u], ⟨0,0,1,1,h+1,u,v⟩)]⟩

def photon (h u v : Int) : Eqn :=
  let w := if u > 0 then u else u+1
  let next : Node := ⟨0,1,1,1,h,if u > 0 then u-1 else u+1,v⟩
  let y : Node := ⟨0,0,2,1,h,w,v⟩
  let z : Node := ⟨0,0,1,1,h,w,v⟩
  if h = 0 then
    let lo := [1+w,-1]
    let hi := [-4*w-2,2]
    if u > 0 then ⟨hi, [(lo,next), ([1-w],z), ([-2],y)]⟩
    else ⟨lo, [(hi,next), ([w-1],z), ([2],y)]⟩
  else
    let lo := [6+2*w+2*v,-3]
    let hi := [-8*w-8,4]
    if u > 0 then ⟨hi, [(lo,next), ([-8],y)]⟩
    else ⟨lo, [(hi,next), ([8],y)]⟩

variable {K : Type} [Field K] {d : K} {J : Family K}

macro "unpackRow" : tactic => `(tactic|
  simp only [Valid, linear, atNode, P.ev, Ring.intCast_mul, Ring.intCast_add,
    Ring.intCast_sub, Ring.intCast_neg, Ring.intCast_zero, Ring.intCast_one,
    Semiring.mul_zero, Semiring.mul_one, Semiring.add_zero])

theorem cross_valid (byparts : Masters.IBP d (J 0)) (a b c h u v : Int) :
    Valid d J ⟨0,a,b+1,c,h,u,v⟩ (cross a b c h u v) := by
  have eq := Masters.crossedDot byparts a b c h u v
  unfold Masters.twiceQR at eq
  unfold cross
  unpackRow
  grind

theorem side_valid (byparts : Masters.IBP d (J 0)) (a b c h u v : Int) :
    Valid d J ⟨0,a,b+1,c,h,u,v⟩ (side a b c h u v) := by
  have eq := Masters.adjacentSide byparts a b c h u v
  unfold side
  unpackRow
  grind

theorem centre_valid (byparts : Masters.IBP d (J 0)) (sym : Symmetry J)
    (a h u v : Int) (hh : h ≤ 0) :
    Valid d J ⟨0,a+1,1,1,h,u,v⟩ (centre a h u v) := by
  have eq := Masters.adjacentCentre byparts (sym.route 0) a h u v hh
  unfold centre
  unpackRow
  grind

theorem numerator_valid (byparts : Masters.IBP d (J 0)) (sym : Symmetry J)
    (h u v : Int) (hh : h < 0) :
    Valid d J ⟨0,1,1,1,h,u,v⟩ (numerator h u v) := by
  have eq := Masters.adjacentNumerator byparts (sym.route 0) h u v hh
  unfold numerator
  unpackRow
  grind

theorem photon_valid (byparts : Masters.IBP d (J 0)) (sym : Symmetry J)
    (h u v : Int) (hh : h = 0 ∨ h = 1) :
    Valid d J ⟨0,1,1,1,h,u,v⟩ (photon h u v) := by
  rcases hh with rfl | rfl
  · have eq := Masters.adjacentPhoton byparts (sym.route 0) (if u > 0 then u else u+1) v
    by_cases hu : u > 0 <;> simp [photon, hu] at eq ⊢ <;> unpackRow <;> grind
  · have eq := Masters.crossedPhoton byparts (sym.route 0) (if u > 0 then u else u+1) v
    by_cases hu : u > 0 <;> simp [photon, hu] at eq ⊢ <;> unpackRow <;> grind

end Cert
