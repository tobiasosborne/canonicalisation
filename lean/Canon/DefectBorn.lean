import Canon.DefectTrace

/-!
Derive the finite-register squared norm from scalar identities and prove
the probabilities reported for every accepted measurement. No assumption on
the measure of a branch or the unitary action of the probes is needed.
-/
universe u v

namespace Canon.Defect
open Crossed

section RegisterSum
variable {B : Type v} [Lean.Grind.CommRing B]

/-- Sum over all binary words of length n, extended by false outside the register. -/
def sumBits : Nat → Wave B → B
  | 0, f => f (fun _ => false)
  | n+1, f => sumBits n f + sumBits n (fun b => f (toggle n b))

theorem sum_toggle (n j : Nat) (hj : j < n) (f : Wave B) :
    sumBits n (fun b => f (toggle j b)) = sumBits n f := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    simp only [sumBits]
    by_cases h : j = n
    · subst j
      simp only [toggle_twice]
      grind
    · have h' : j < n := by omega
      rw [ih h' f]
      simp only [toggle_comm j n]
      rw [ih h' (fun b => f (toggle n b))]

theorem sum_add (n : Nat) (f g : Wave B) :
    sumBits n (fun b => f b + g b) = sumBits n f + sumBits n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [sumBits, ih]
    grind

theorem sum_scale (n : Nat) (c : B) (f : Wave B) :
    sumBits n (fun b => c * f b) = c * sumBits n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [sumBits, ih]
    grind

end RegisterSum

variable {A : Type u} [Lean.Grind.CommRing A] (w : Root A)
variable {B : Type v} [Lean.Grind.CommRing B]

/-- Squared absolute value, specified only by its scalar laws. -/
structure Square (B : Type v) [Lean.Grind.CommRing B] where
  sq : A → B
  half : B
  twice : 2 * half = 1
  zero : sq 0 = 0
  neg : ∀ a, sq (-a) = sq a
  im : ∀ a, sq (imaginary w * a) = sq a
  quad : ∀ a b, sq (a + b) + sq (a - b) = 2 * (sq a + sq b)

variable (Q : Square w B)

theorem signed_sq (s : Bool) (a : A) : Q.sq (sign s * a) = Q.sq a := by
  cases s
  · rw [show sign (A := A) false * a = a by unfold sign; simp; grind]
  · rw [show sign (A := A) true * a = -a by unfold sign; simp; grind, Q.neg]

theorem phase_sq (i : Nat) (b : Bits) (a : A) : Q.sq (phase w i b * a) = Q.sq a := by
  unfold phase
  rw [Lean.Grind.Semiring.mul_assoc, signed_sq]
  split
  · rw [Lean.Grind.Semiring.one_mul]
  · rw [show -imaginary w * a = -(imaginary w * a) by grind, Q.neg, Q.im]

theorem probe_sq_coord (i j : Nat) (v : Wave A) (b : Bits) :
    Q.sq (probe w i j v b) = Q.sq (v (toggle (j/2) (toggle (i/2) b))) := by
  rw [probe, scale, show ∀ a, -imaginary w * a = -(imaginary w * a) by intro a; grind, Q.neg, Q.im]
  simp only [gamma, phase_sq]

/-- The entire register is used, including the zero amplitudes on the
other total-charge slice. -/
def born (n : Nat) : Mass w (2*n) B where
  value v := sumBits n (fun b => Q.sq (v b))
  half := Q.half
  twice := Q.twice
  signed s v := by simp only [scale, signed_sq]
  probe_preserves i j hi hj v := by
    simp only [probe_sq_coord]
    rw [sum_toggle n (i/2) (by omega) (fun b => Q.sq (v (toggle (j/2) b))),
      sum_toggle n (j/2) (by omega) (fun b => Q.sq (v b))]
  parallelogram v u := by
    rw [← sum_add, ← sum_add, ← sum_scale]
    have hn (a b : A) : a + -1 * b = a - b := by grind
    simp only [scale, add, hn, Q.quad]

/-- The two cases of the probability flag as equations of squared masses,
with both projection operators doubled. -/
theorem probability {n i j : Nat} {s fair : Bool} {v : Wave A}
    (ok : Licensed w (2*n) v (.measure i j s fair)) :
    (born w Q n).value (post w i j s v) =
      (if fair then 2 else 4) * (born w Q n).value v ∧
    (born w Q n).value (post w i j (!s) v) =
      (if fair then 2 else 0) * (born w Q n).value v := by
  obtain ⟨ij,hj,proof⟩ := ok
  cases fair
  · have e : Eigen w i j s v := proof
    obtain ⟨a,b⟩ := definite w e
    rw [a,b]
    have hz : (born w Q n).value zeroWave = 0 := by
      change sumBits n (fun _ => Q.sq 0) = 0
      rw [Q.zero]
      clear a b
      suffices ∀ k, sumBits k (fun _ => (0 : B)) = 0 from this n
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [sumBits, ih]; grind
    have h := (born w Q n).parallelogram v v
    rw [show add v v = scale 2 v by funext b; simp only [add,scale]; grind,
      show add v (scale (-1) v) = zeroWave by funext b; simp only [add,scale,zeroWave]; grind,
      hz] at h
    rw [hz]
    simp only [Bool.false_eq_true, ite_false]
    constructor <;> grind
  · obtain ⟨k,_,hk,ik,kj,e⟩ := proof
    have m := half_mass w (born w Q n) (Nat.lt_trans ij hj) hj hk
      (Nat.ne_of_lt ij) ik kj e
    exact ⟨m s,m (!s)⟩

end Canon.Defect
