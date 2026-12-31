import Std

/-! Conditional diagram, Ward and normalisation algebra for the labelled sum. -/
set_option autoImplicit false
namespace Labelled
open Lean.Grind.Semiring

section Weights

variable {α R : Type} [Lean.Grind.CommRing R]

def total (f : α → R) : List α → R
  | [] => 0
  | a::xs => f a + total f xs

theorem permute (f : α → R) {xs ys : List α} (perm : xs.Perm ys) :
    total f xs = total f ys := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => rw [total, total, ih]
  | swap => simp only [total]; grind
  | trans _ _ h g => exact h.trans g

theorem batch (f : α → R) (r : α) (xs : List α)
    (transport : ∀ a ∈ xs, f a = f r) :
    total f xs = total (fun _ : α => (1:R)) xs * f r := by
  induction xs with
  | nil => simp only [total]; grind
  | cons x xs ih =>
    rw [total, transport x (by simp), total, ih (fun a ha => transport a (by simp [ha]))]
    grind

theorem reuse (f : α → R) (words : List α) (groups : List (α × List α))
    (cover : (groups.flatMap Prod.snd).Perm words)
    (transport : ∀ g ∈ groups, ∀ a ∈ g.2, f a = f g.1) :
    total f words = total (fun g => total (fun _ : α => (1:R)) g.2 * f g.1) groups := by
  have split (xs ys : List α) : total f (xs ++ ys) = total f xs + total f ys := by
    induction xs with
    | nil => simp only [List.nil_append, total]; grind
    | cons x xs ih => rw [List.cons_append, total, ih, total]; grind
  rw [← permute f cover]
  clear cover
  induction groups with
  | nil => rfl
  | cons g groups ih =>
    rw [List.flatMap_cons, split, batch f g.1 g.2 (transport g (by simp)),
      ih (fun b hb => transport b (by simp [hb])), total]

theorem odd_cancel (f : α → R) (xs : List α) (flip : α → α)
    (cover : (xs.map flip).Perm xs)
    (sign : ∀ a ∈ xs, f (flip a) = -f a)
    (noTwo : ∀ z : R, z = -z → z = 0) : total f xs = 0 := by
  apply noTwo
  conv => lhs; rw [← permute f cover]
  clear cover
  induction xs with
  | nil => simp only [List.map_nil, total]; grind
  | cons x xs ih =>
    rw [List.map_cons, total, total, sign x (by simp), ih (fun a ha => sign a (by simp [ha]))]
    grind

/-- Two and four labelled cycles, and the two three-loop histograms.
The first equality counts distinctly named chord endpoints. -/
theorem counts :
    3*2*1 = 6 ∧ 5*4*3*2 = 2*60 ∧ 7*6*5*4*3*2 = 8*630 ∧
    2+4 = 6 ∧ 3*4+4*8+16 = 60 ∧
    7*4+15*8+17*16 = 420 ∧ 2+4*4+10*8+7*16 = 210 ∧
    420+210 = 630 ∧ 7+15+17+1+4+10+7 = 61 := by decide

end Weights

section Ward
variable {R : Type} [Lean.Grind.Ring R]

def product : List R → R
  | [] => 1
  | x::xs => x * product xs

def insertions (H : R) : List R → R
  | [] => 0
  | x::xs => (H*x-x*H)*product xs + x*insertions H xs

theorem ward_site (D S V H : R) (l : S*D = 1) (r : D*S = 1)
    (localV : V*H = H*V) : S*(D*H-H*D)*S*V = H*(S*V)-(S*V)*H := by
  calc
    _ = S*D*H*S*V - S*H*(D*S)*V := by grind
    _ = _ := by rw [l,r, mul_assoc S V H, localV]; grind

theorem ward (H : R) (w : List R) :
    insertions H w = H*product w-product w*H := by
  induction w with
  | nil => simp only [insertions, product]; grind
  | cons x w ih => rw [insertions, ih, product]; grind

theorem ward_zero (H : R) (w : List R) {K : Type} [Lean.Grind.Ring K]
    (tr : R → K) (sub : ∀ a b, tr (a-b) = tr a - tr b)
    (cyc : ∀ a b, tr (a*b) = tr (b*a)) : tr (insertions H w) = 0 := by
  rw [ward, sub, cyc]
  grind

/-- At fixed momentum the open chain has a nonzero boundary difference.
Here S precedes the contracted vertex and T follows it. -/
theorem inverse_difference (S T D E : R) (left : S*D = 1) (right : E*T = 1) :
    S*(E-D)*T = S-T := by
  calc
    _ = S*(E*T) - S*D*T := by grind
    _ = _ := by rw [left,right]; grind

def shifted (w : List (R × R)) : R := product (w.map Prod.snd)
def unshifted (w : List (R × R)) : R := product (w.map Prod.fst)

def openInsert : List (R × R) → R
  | [] => 0
  | (x,y)::xs => (x-y)*shifted xs + x*openInsert xs

theorem boundary (w : List (R × R)) :
    openInsert w = unshifted w - shifted w := by
  induction w with
  | nil => simp only [openInsert, unshifted, shifted, List.map_nil, product]; grind
  | cons a xs ih =>
    cases a
    rw [openInsert, ih]
    simp only [unshifted, shifted, List.map_cons, product]
    grind

/-- An anti-involution of the Dirac algebra reverses the order of every
factor. Vertex signs and reversed momenta remain in the transformed word. -/
theorem reversal (rev : R → R) (unit : rev 1 = 1)
    (anti : ∀ a b, rev (a*b) = rev b * rev a) (w : List R) :
    rev (product w) = product (w.reverse.map rev) := by
  have last (x : R) (xs : List R) : product (xs ++ [x]) = product xs * x := by
    induction xs with
    | nil => simp only [List.nil_append, product]; grind
    | cons y ys ih => rw [List.cons_append, product, product, ih]; grind
  induction w with
  | nil => exact unit
  | cons x w ih =>
    rw [product, anti, ih, List.reverse_cons, List.map_append, List.map_singleton, last]

end Ward

section Kinematics
variable {K : Type} [Lean.Grind.CommRing K]

structure Vec (K : Type) where
  x : K
  y : K
  z : K
  t : K

def dot (p q : Vec K) := p.x*q.x + p.y*q.y + p.z*q.z + p.t*q.t

def antiSelfDual (p q : Vec K) : Prop :=
  p.x*q.y-p.y*q.x = -(p.z*q.t-p.t*q.z) ∧
  p.x*q.z-p.z*q.x = p.y*q.t-p.t*q.y ∧
  p.x*q.t-p.t*q.x = -(p.y*q.z-p.z*q.y)

theorem frame (i s : K) (ii : i*i = -1) (half : 2*s*s = 1) :
    let k : Vec K := ⟨0,0,s,i*s⟩
    let l : Vec K := ⟨0,0,s,-i*s⟩
    let e : Vec K := ⟨s,-i*s,0,0⟩
    let f : Vec K := ⟨s,i*s,0,0⟩
    dot k k = 0 ∧ dot l l = 0 ∧ dot e e = 0 ∧ dot f f = 0 ∧
    dot k l = 1 ∧ dot e f = 1 ∧
    dot k e = 0 ∧ dot k f = 0 ∧ dot l e = 0 ∧ dot l f = 0 ∧
    antiSelfDual k e ∧ antiSelfDual l f := by
  dsimp only [dot,antiSelfDual]
  grind

/-- Fourier derivatives give F_i · F_j = -2 s_i s_j for opposite
directions in the null frame and zero for like directions. -/
theorem quartic (x y : K) :
    8*((-2*x*y)*(-2*(-x)*(-y)) + 0*0 + (-2*x*(-y))*(-2*y*(-x))) =
      64*x^2*y^2 := by grind

/-- The factor 4 converts a coefficient of b⁴, and 1/4 roots the
two-chord vacuum loop. The comparison uses the full labelled weight. -/
theorem conversion (A B : Rat) :
    (64/16 : Rat) * ((2*A+B)/4) = 2*A+B ∧
    (2*A+B)/2048 = (2*A+B)/(128*4^2) := by grind

/-- External e^4 is common. Per-loop measure in units 1/π² and the
internal charges give 1/(16*4^k), before the labelled projection. -/
theorem units :
    (8/16/64 : Rat) = 1/128 ∧ (8*4/16^2/64 : Rat) = 1/512 ∧
    (8*4^2/16^3/64 : Rat) = 1/2048 := by grind

/-- A non-forward configuration. The four waves carry exactly the
same real, transverse polarisation, so every dual contraction is zero. -/
theorem normal_frame (i : K) (ii : i*i = -1) :
    let a : Vec K := ⟨0,0,1,i⟩
    let b : Vec K := ⟨1,0,0,-i⟩
    let c : Vec K := ⟨-1,0,0,-i⟩
    let d : Vec K := ⟨0,0,-1,i⟩
    let e : Vec K := ⟨0,1,0,0⟩
    dot a a = 0 ∧ dot b b = 0 ∧ dot c c = 0 ∧ dot d d = 0 ∧
    dot a e = 0 ∧ dot b e = 0 ∧ dot c e = 0 ∧ dot d e = 0 ∧ dot e e = 1 ∧
    dot a d = -2 ∧ dot b c = -2 ∧
    dot a b = 1 ∧ dot a c = 1 ∧ dot d b = 1 ∧ dot d c = 1 ∧
    a.x+b.x+c.x+d.x = 0 ∧ a.y+b.y+c.y+d.y = 0 ∧
    a.z+b.z+c.z+d.z = 0 ∧ a.t+b.t+c.t+d.t = 0 := by
  dsimp only [dot]
  grind

theorem normal_factor (t : K) :
    8*((-2*t^2)^2 + (-2*t^2)^2 + (4*t^2)^2) = 192*t^4 := by grind

/-- Cleared relation of the three raw sums. A and B here include the
common loop factor, and p,m,n denote the actual labelled weights. -/
theorem normal_prediction (p m n A B : K)
    (plus : p = 64*(A-B)) (mixed : m = 32*(A+B)) (normal : n = 192*A) :
    2*n = 3*p + 6*m := by rw [plus,mixed,normal]; grind

end Kinematics

section Transport

/-- Label i maps to j ± i mod 4. The sign of x y can be read from
the product of momentum signs on legs 0 and 1. -/
def image (j : Fin 4) (rev : Bool) (i : Fin 4) : Fin 4 :=
  ⟨(j.val + if rev then 4-i.val else i.val)%4, by omega⟩

def sameBeam (i j : Fin 4) : Bool := i.val%2 == j.val%2

def mixedPair (i : Fin 4) : Bool := i.val == 0 || i.val == 3

def mixedPreserved (j : Fin 4) (rev : Bool) : Bool :=
  [0,1,2,3].all fun i =>
    (mixedPair (image j rev i) == mixedPair i) == mixedPair (image j rev 0)

def beamSign (i : Fin 4) : Int := if i.val < 2 then 1 else -1

def beamDot (i j : Fin 4) : Int :=
  if sameBeam i j then 0 else beamSign i * beamSign j

def angleDot (i j : Fin 4) : Int :=
  if i == j then 0 else if mixedPair i == mixedPair j then -2 else 1

set_option maxHeartbeats 1500000 in
theorem frame_transport : ∀ (j : Fin 4) (rev : Bool),
    let f := image j rev
    let s := beamSign (f 0) * beamSign (f 1)
    s*s = 1 ∧ (mixedPreserved j rev = true ↔ s = 1) ∧
    ∀ a b, (f a = f b ↔ a = b) ∧ sameBeam (f a) (f b) = sameBeam a b ∧
      beamDot (f a) (f b) = s * beamDot a b ∧
      (s = 1 → angleDot (f a) (f b) = angleDot a b) := by decide

end Transport
end Labelled
