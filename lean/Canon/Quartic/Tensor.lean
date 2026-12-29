import Canon.Quartic.Fourier

/-!
Coordinatewise change of basis for arbitrarily many factors. The two
trees are indexed by binary words, with the first bit at the root.
-/
namespace Canon.Quartic

inductive Tensor : Nat → Type where
  | leaf (z : K) : Tensor 0
  | fork {n : Nat} (left right : Tensor n) : Tensor (n+1)

namespace Tensor

abbrev Op := K → K → K

def zip {n : Nat} (op : Op) : Tensor n → Tensor n → Tensor n
  | leaf x, leaf y => leaf (op x y)
  | fork a b, fork c d => fork (zip op a c) (zip op b d)

def change {n : Nat} (u v : Op) : Tensor n → Tensor n
  | leaf z => leaf z
  | fork a b =>
    let x := change u v a
    let y := change u v b
    fork (zip u x y) (zip v x y)

theorem zip_left {n : Nat} {u v w : Op} (h : ∀ a b, w (u a b) (v a b) = a)
    (x y : Tensor n) : zip w (zip u x y) (zip v x y) = x := by
  induction x with
  | leaf => cases y; simp [zip, h]
  | fork x z ih ik => cases y; simp [zip, ih, ik]

theorem zip_right {n : Nat} {u v w : Op} (h : ∀ a b, w (u a b) (v a b) = b)
    (x y : Tensor n) : zip w (zip u x y) (zip v x y) = y := by
  induction x with
  | leaf => cases y; simp [zip, h]
  | fork x z ih ik => cases y; simp [zip, ih, ik]

/-- At each level first undo the local two by two matrix, then
recurse. Undoing levels in reverse order avoids commutation assumptions. -/
def undo {n : Nat} (u v : Op) : Tensor n → Tensor n
  | leaf z => leaf z
  | fork a b => fork (undo u v (zip u a b)) (undo u v (zip v a b))
termination_by n

theorem undo_change {n : Nat} {u v r s : Op}
    (h : ∀ a b, r (u a b) (v a b) = a) (k : ∀ a b, s (u a b) (v a b) = b)
    (t : Tensor n) : undo r s (change u v t) = t := by
  induction t with
  | leaf => simp [change, undo]
  | fork a b ih ik => simp [change, undo, zip_left h, zip_right k, ih, ik]

theorem change_undo {n : Nat} {u v r s : Op}
    (h : ∀ a b, u (r a b) (s a b) = a) (k : ∀ a b, v (r a b) (s a b) = b)
    (t : Tensor n) : change u v (undo r s t) = t := by
  induction n with
  | zero => cases t; simp [change, undo]
  | succ n ih => cases t; simp [change, undo, ih, zip_left h, zip_right k]

open K

def zeroPair (x y : K) := x + y
def onePair (x y : K) := w*x + bar w*y

theorem tensor_inverse {n : Nat} (t : Tensor n) :
    undo plus minus (change zeroPair onePair t) = t ∧
    change zeroPair onePair (undo plus minus t) = t := by
  exact ⟨undo_change (fun a b => (inverse_forward a b).1)
        (fun a b => (inverse_forward a b).2) t,
    change_undo (fun a b => (forward_inverse a b).1)
        (fun a b => (forward_inverse a b).2.1) t⟩

end Tensor
end Canon.Quartic
