import Canon.DefectBorn

/-!
Postselection protocols on oriented parity probes. An ancilla implements an
exchange on selected strands. Alternating cycles encode products of measurement
probabilities and supply a compact witness for a zero overlap.
-/
universe u v

namespace Canon.Defect
open Crossed

section Ancilla
variable {A : Type u} [Lean.Grind.CommRing A] (w : Root A)

/-- Move strand i+1+n to position i+1 by n consecutive leftward
exchanges. At chirality x use exponent x, so the effective sign bit
of each rotation is false. -/
def approach (i : Nat) : Nat → Wave A → Wave A
  | 0 => id
  | n+1 => approach i n ∘ rotate w false (i+1+n)

theorem distant (i n : Nat) (v : Wave A) :
    approach w i n (probe w i (i+1+n) v) =
      probe w i (i+1) (approach w i n v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ (i+1) n, approach, Function.comp_apply, Function.comp_apply, move_probe]
    have a : i ≠ i+1+n := by omega
    have b : i ≠ i+1+n+1 := by omega
    simp only [negative, swap, a, b, Nat.succ_ne_self, ite_false, ite_true, Bool.false_xor,
      show sign (A := A) false = 1 from rfl]
    have hs (u : Wave A) : scale 1 u = u := by
      funext t
      simp only [scale, Lean.Grind.Semiring.one_mul]
    rw [hs,ih]

theorem reverse_probe {i j : Nat} (h : i ≠ j) (v : Wave A) :
    probe w i j v = scale (-1) (probe w j i v) := by
  unfold probe
  rw [gamma_anti w h]
  funext b
  simp only [scale]
  grind

theorem join_probe {i j a : Nat} (ia : i ≠ a) (ja : j ≠ a) (ij : i ≠ j) (v : Wave A) :
    probe w a j (probe w i a v) = gamma w i (gamma w j v) := by
  simp only [probe, gamma_scale]
  rw [gamma_anti w ia, gamma_scale, gamma_anti w ja, gamma_scale, gamma_scale,
    gamma_sq, gamma_anti w ij.symm]
  funext b
  have := i_sq w
  simp only [scale]
  grind

/-- Twice-project onto i→a, then a→j, then restore the a→b sign.
The vector identity determines even the conditional scalar. The bit
for a→j must be complemented when a > j and the input rows are sorted. -/
theorem measurement_exchange {i j a b : Nat} {v : Wave A} {p : Bool}
    (ij : i ≠ j) (ia : i ≠ a) (ja : j ≠ a) (ib : i ≠ b) (jb : j ≠ b) (ab : a ≠ b)
    (ancilla : Eigen w a b p v) (x y : Bool) :
    post w a b p (post w a j y (post w i a x v)) =
      scale 2 (add v (scale (sign (x ^^ y)) (gamma w i (gamma w j v)))) := by
  have ac (t : Wave A) : probe w a b (probe w i a t) =
      scale (-1) (probe w i a (probe w a b t)) := by
    rw [reverse_probe w ia, reverse_probe w ia, probe_scale, incident w ab ia.symm ib.symm]
  have bc (t : Wave A) := incident w ab ja.symm jb.symm t
  unfold Eigen at ancilla
  simp only [post, probe_add, probe_scale]
  rw [bc, bc, ac, ancilla]
  simp only [probe_scale,join_probe w ia ja ij]
  funext k
  have := sign_sq (A := A) p
  simp only [scale, add, sign_mul]
  grind

end Ancilla
namespace Cycle

/-- At the current endpoint k, the target requests k→j. The original
matching has j→l, so l becomes the endpoint after the projection. -/
structure Leg where
  j : Nat
  l : Nat
  requested : Bool
  original : Bool
  deriving DecidableEq, Repr

def pathSign (p : Bool) : List Leg → Bool
  | [] => p
  | e :: es => pathSign (p ^^ e.requested ^^ e.original) es

def endpoint (k : Nat) : List Leg → Nat
  | [] => k
  | e :: es => endpoint e.l es

/-- The oriented sign product is negative exactly when the closing
channel succeeds. Signs are stored as exponent bits. -/
def compatible (p close : Bool) (es : List Leg) : Bool := pathSign p es ^^ close

/-- At each step the remaining original edges are disjoint from the
measured endpoints. The last edge runs from the endpoint back to i. -/
def Clean (n i k : Nat) : List Leg → Prop
  | [] => k < n ∧ i ≠ k
  | e :: es =>
    k < n ∧ i ≠ k ∧ e.j < n ∧ k ≠ e.j ∧ i ≠ e.j ∧ e.l ≠ k ∧ e.l ≠ e.j ∧
    (∀ a ∈ es, a.j ≠ k ∧ a.j ≠ e.j ∧ a.l ≠ k ∧ a.l ≠ e.j) ∧ Clean n i e.l es

variable {A : Type u} [Lean.Grind.CommRing A] (w : Root A)

def shrink (k : Nat) (v : Wave A) : List Leg → Wave A
  | [] => v
  | e :: es => shrink e.l (post w k e.j e.requested v) es

def Partners (v : Wave A) (es : List Leg) : Prop :=
  ∀ e ∈ es, Eigen w e.j e.l e.original v

variable {B : Type v} [Lean.Grind.CommRing B] {n : Nat} (norm : Mass w n B)

/-- Each open step is fair. After all open steps the remaining channel
is fixed and its eigenvalue is the product along the path. -/
theorem open_path {i k : Nat} {p : Bool} {v : Wave A} {es : List Leg}
    (hi : i < n) (h : Clean n i k es) (hv : Live v)
    (eig : Eigen w i k p v) (mates : Partners w v es) :
    Live (shrink w k v es) ∧
    Eigen w i (endpoint k es) (pathSign p es) (shrink w k v es) ∧
    norm.value (shrink w k v es) = 2^es.length * norm.value v := by
  induction es generalizing k p v with
  | nil =>
    refine ⟨hv,eig,?_⟩
    rw [shrink,List.length_nil]
    grind
  | cons e es ih =>
    obtain ⟨hk,ik,hj,kj,ij,lk,lj,rest,fwd⟩ := h
    have rev := Eigen.reverse w eig ik
    have live := post_live w kj ik.symm ij rev hv e.requested
    have prob := half_mass w norm hk hj hi kj ik.symm ij rev e.requested
    have next := repair w kj ik ij lk lj rev (mates e (by simp)) e.requested
    rw [Bool.not_not] at next
    have unused : Partners w (post w k e.j e.requested v) es := by
      intro a ha
      obtain ⟨ak,aj,bk,bj⟩ := rest a ha
      exact unchanged w ak aj bk bj (mates a (by simp [ha])) _
    obtain ⟨last,signEnd,massEnd⟩ := ih fwd live next unused
    refine ⟨last,signEnd,?_⟩
    rw [shrink, massEnd, prob, List.length_cons, Lean.Grind.Semiring.pow_succ]
    grind

/-- With r original edges, the probability for an entire alternating
cycle is either zero or 2^(1−r). Only the r−1 open steps are fair. -/
theorem cycle {i k : Nat} {p : Bool} {v : Wave A} {es : List Leg}
    (hi : i < n) (h : Clean n i k es) (hv : Live v)
    (eig : Eigen w i k p v) (mates : Partners w v es) (close : Bool) :
    let t := shrink w k v es
    let final := post w (endpoint k es) i close t
    norm.value t = 2^es.length * norm.value v ∧
    (if compatible p close es then Live t ∧ final = scale 2 t else final = zeroWave) := by
  obtain ⟨live,sg,mass⟩ := open_path w norm hi h hv eig mates
  have last : i ≠ endpoint k es := by
    clear live sg mass mates eig hv
    induction es generalizing k with
    | nil => exact h.2
    | cons e es ih => exact ih h.2.2.2.2.2.2.2.2
  obtain ⟨success,fail⟩ := definite w (Eigen.reverse w sg last)
  rw [Bool.not_not] at fail
  refine ⟨mass,?_⟩
  cases hit : compatible p close es with
  | false =>
    unfold compatible at hit
    have eq : close = pathSign p es := by grind
    rw [eq]
    exact fail
  | true =>
    unfold compatible at hit
    have eq : close = !(pathSign p es) := by
      generalize pathSign p es = s at hit ⊢
      cases s <;> cases close <;> simp_all
    rw [eq]
    exact ⟨live,success⟩

end Cycle
end Canon.Defect
