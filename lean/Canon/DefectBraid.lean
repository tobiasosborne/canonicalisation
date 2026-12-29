import Canon.DefectClifford

/-!
The signed permutation action and the exact Artin relations. Removing the
common scalar preserves stabilisers. Inverting the crossing reverses one
sign bit and restores the original vector up to a nonzero factor two.
-/
universe u

namespace Canon.Defect
open Crossed

/-- Move a strand label through a crossing at (i,i+1). -/
def swap (i k : Nat) : Nat := if k = i then i+1 else if k = i+1 then i else k

def negative (r : Bool) (i k : Nat) : Bool :=
  if k = i then !r else if k = i+1 then r else false

theorem swap_swap (i k : Nat) : swap i (swap i k) = k := by unfold swap; grind

theorem swap_inverse (r : Bool) (i k : Nat) :
    negative (!r) i (swap i k) = negative r i k := by
  unfold negative swap
  grind

section Algebra
variable {A : Type u} [Lean.Grind.CommRing A] (w : Root A)

theorem scale_scale (a b : A) (v : Wave A) : scale a (scale b v) = scale (a*b) v := by
  funext k
  simp only [scale]
  grind

theorem rotate_scale (r : Bool) (i : Nat) (a : A) (v : Wave A) :
    rotate w r i (scale a v) = scale a (rotate w r i v) := by
  simp only [rotate, gamma_scale]
  funext b
  simp only [add, scale]
  grind

theorem rotate_add (r : Bool) (i : Nat) (v t : Wave A) :
    rotate w r i (add v t) = add (rotate w r i v) (rotate w r i t) := by
  simp only [rotate, gamma_add]
  funext b
  simp only [add, scale]
  grind

theorem probe_scale (i j : Nat) (a : A) (v : Wave A) :
    probe w i j (scale a v) = scale a (probe w i j v) := by
  simp only [probe, gamma_scale]
  funext b
  simp only [scale]
  grind

theorem probe_add (i j : Nat) (v t : Wave A) :
    probe w i j (add v t) = add (probe w i j v) (probe w i j t) := by
  simp only [probe, gamma_add]
  funext b
  simp only [add, scale]
  grind

theorem probe_sq {i j : Nat} (h : i ≠ j) (v : Wave A) :
    probe w i j (probe w i j v) = v := by
  unfold probe
  rw [gamma_scale, gamma_scale, gamma_anti w h.symm, gamma_sq, gamma_scale, gamma_sq]
  funext b
  simp only [scale]
  have := i_sq w
  grind

theorem rotate_inverse (r : Bool) (i : Nat) (v : Wave A) :
    rotate w (!r) i (rotate w r i v) = scale 2 v := by
  rw [rotate, rotate, gamma_add, gamma_scale, gamma_anti w (show i+1 ≠ i by omega),
    gamma_sq, gamma_add, gamma_scale, gamma_scale, gamma_sq]
  funext b
  simp only [add, scale, sign_not]
  have := sign_sq (A := A) r
  grind

/-- The arithmetic assumptions already imply 2 is a unit. -/
theorem twice_inverse : (2 : A) * (w.invRoot * w.invRoot) = 1 := by
  have h : w.value ([⟨0,2⟩,⟨0,2⟩] : Crossed.Sum) = w.value 1 :=
    w.same_sound (by decide)
  rw [w.value_one] at h
  simp only [Root.value] at h
  grind

theorem diagonal_unit (s : Signs) (d : Bool) :
    ∃ c, c * w.value (diagonal s d) = 1 := by
  let k := (braid s (species d) (species d) .one + 2 * orient (!(d ^^ s.fermion))) % 16
  refine ⟨w.value ([⟨15*k,1⟩,⟨15*k,1⟩] : Crossed.Sum), ?_⟩
  rw [← w.value_mul, ← w.value_one]
  apply w.same_sound
  unfold k
  rcases s with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

/-- Transport the Clifford generators with the oriented sign intact. -/
theorem transport (r : Bool) (i j : Nat) (v : Wave A) :
    rotate w r i (gamma w j v) =
      scale (sign (negative r i j)) (gamma w (swap i j) (rotate w r i v)) := by
  have h : i+1 ≠ i := by omega
  have hs := sign_sq (A := A) r
  by_cases a : j = i
  · subst j
    simp only [swap, negative, ite_true, sign_not, rotate, gamma_add, gamma_scale]
    rw [gamma_anti w h, gamma_scale, gamma_sq, gamma_anti w h, gamma_sq]
    funext b
    simp only [scale, add]
    grind
  by_cases b : j = i+1
  · subst j
    simp only [swap, negative, h, ite_false, ite_true, rotate, gamma_add, gamma_scale, gamma_sq]
    funext t
    simp only [scale, add]
    grind
  simp only [swap, negative, a, b, ite_false, rotate, gamma_add, gamma_scale]
  rw [gamma_anti w (Ne.symm b), gamma_scale, gamma_anti w (Ne.symm a)]
  funext t
  simp only [scale, add, show sign (A := A) false = 1 from rfl]
  grind

theorem move_probe (r : Bool) (i k l : Nat) (v : Wave A) :
    rotate w r i (probe w k l v) =
      scale (sign (negative r i k ^^ negative r i l))
        (probe w (swap i k) (swap i l) (rotate w r i v)) := by
  unfold probe
  rw [rotate_scale, transport, transport, gamma_scale, sign_mul]
  funext t
  simp only [scale]
  grind

/-- A signed, ordered edge is a claimed eigenvalue of a fermion parity. -/
def Eigen (i j : Nat) (o : Bool) (v : Wave A) : Prop :=
  probe w i j v = scale (sign o) v

theorem Eigen.reverse {i j : Nat} {o : Bool} {v : Wave A}
    (eq : Eigen w i j o v) (h : i ≠ j) : Eigen w j i (!o) v := by
  unfold Eigen probe at *
  rw [gamma_anti w h.symm]
  funext t
  have e := congrFun eq t
  simp only [scale, sign_not] at e ⊢
  grind

theorem Eigen.move {k l : Nat} {o : Bool} {v : Wave A}
    (eq : Eigen w k l o v) (r : Bool) (i : Nat) :
    Eigen w (swap i k) (swap i l) (o ^^ negative r i k ^^ negative r i l) (rotate w r i v) := by
  have h := move_probe w r i k l v
  unfold Eigen at *
  rw [eq, rotate_scale] at h
  funext b
  have e := congrFun h b
  have hs := sign_sq (A := A) (negative r i k ^^ negative r i l)
  rw [Bool.xor_assoc, sign_mul]
  simp only [scale] at e ⊢
  grind

theorem rotate_distant {i j : Nat} (h : i+1 < j) (r t : Bool) (v : Wave A) :
    rotate w r i (rotate w t j v) = rotate w t j (rotate w r i v) := by
  have n : ∀ k, i+1 < k → negative r i k = false ∧ swap i k = k := by
    intro k hk
    simp [negative, swap, show k ≠ i by omega, show k ≠ i+1 by omega]
  have localOp (u) : rotate w t j u = add u (scale (sign t) (gamma w j (gamma w (j+1) u))) := rfl
  simp only [localOp, rotate_add, rotate_scale, transport, (n j h).1,
    (n j h).2, (n (j+1) (by omega)).1, (n (j+1) (by omega)).2, gamma_scale]
  funext b
  simp only [add, scale, show sign (A := A) false = 1 from rfl]
  grind

/-- Exact, including the scalar, on every triple of adjacent strands. -/
theorem rotate_artin (r : Bool) (i : Nat) (v : Wave A) :
    rotate w r i (rotate w r (i+1) (rotate w r i v)) =
      rotate w r (i+1) (rotate w r i (rotate w r (i+1) v)) := by
  let a := gamma w i
  let b := gamma w (i+1)
  let c := gamma w (i+1+1)
  let P := fun u => a (b u)
  let Q := fun u => b (c u)
  have ps (u) : P (P u) = scale (-1) u := by
    unfold P a b
    rw [gamma_anti w (show i+1 ≠ i by omega), gamma_sq, gamma_scale, gamma_sq]
  have qs (u) : Q (Q u) = scale (-1) u := by
    unfold Q b c
    rw [gamma_anti w (show i+1+1 ≠ i+1 by omega), gamma_sq, gamma_scale, gamma_sq]
  have qp (u) : Q (P u) = scale (-1) (P (Q u)) := by
    unfold P Q a b c
    rw [gamma_sq, gamma_anti w (show i+1+1 ≠ i by omega), gamma_scale,
      gamma_anti w (show i+1 ≠ i by omega), gamma_anti w (show i+1+1 ≠ i+1 by omega),
      gamma_scale, gamma_sq, gamma_scale]
    funext t
    simp only [scale]
    grind
  have pqp : P (Q (P v)) = Q v := by
    rw [qp]
    change a (b (scale (-1) _)) = _
    rw [show ∀ z, b (scale (-1) z) = scale (-1) (b z) from gamma_scale w (i+1) (-1),
      show ∀ z, a (scale (-1) z) = scale (-1) (a z) from gamma_scale w i (-1)]
    change scale (-1) (P (P (Q v))) = _
    rw [ps]
    funext t
    simp only [scale]
    grind
  have qpq : Q (P (Q v)) = P v := by
    rw [qp, qs]
    unfold P a b
    rw [gamma_scale, gamma_scale]
    funext t
    simp only [scale]
    grind
  simp only [rotate, gamma_add, gamma_scale]
  dsimp only [P,Q,a,b,c] at pqp qpq ps qs qp
  rw [pqp, qpq, ps, qs, qp]
  funext t
  simp only [add, scale]
  have := sign_sq (A := A) r
  grind

theorem exchange_artin (s : Signs) (d : Bool) (i : Nat) (v : Wave A) :
    exchange w s d i (exchange w s d (i+1) (exchange w s d i v)) =
      exchange w s d (i+1) (exchange w s d i (exchange w s d (i+1) v)) := by
  simp only [exchange, rotate_scale, rotate_artin]

end Algebra
end Canon.Defect
