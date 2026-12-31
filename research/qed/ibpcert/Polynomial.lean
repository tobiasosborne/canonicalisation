import Masters

/-! Exact arithmetic for the replay. Quotient discovery is outside the proof:
only a coefficient-wise multiplication check can certify a division. -/
set_option autoImplicit false
namespace Cert

open Lean.Grind
attribute [local instance] Ring.intCast
abbrev P := List Int

namespace P
def add : P → P → P
  | [], q => q
  | p, [] => p
  | x :: p, y :: q => (x+y) :: add p q

def scale (x : Int) (p : P) : P := p.map (x * ·)

def mul : P → P → P
  | [], _ => []
  | [x], q => scale x q
  | x :: y :: p, q => add (scale x q) (0 :: mul (y :: p) q)

def trim : P → P
  | [] => []
  | x :: p =>
    let t := trim p
    if t.isEmpty && x == 0 then [] else x :: t

/-- Long division from the leading coefficient. A wrong suggestion just
fails validation. The fuel equals the possible quotient length. -/
def guess (lead : Int) (rest : P) : Nat → P → P → P
  | n+1, x :: p, out =>
    let y := x / lead
    guess lead rest n (add p (scale (-y) rest)) (y :: out)
  | _, _, out => out

def quotient (p q : P) : P :=
  match (trim q).reverse with
  | [] => []
  | x :: xs =>
    let a := (trim p).reverse
    guess x xs (a.length - xs.length) a []

def divides (p q t : P) : Bool :=
  !(trim q).isEmpty && trim (mul q t) == trim p

variable {K : Type} [Field K]
def ev (d : K) : P → K
  | [] => 0
  | x :: p => ↑x + d * ev d p

/-- An indeterminate over the integers. In particular no nonzero
integer polynomial is lost to specialisation or finite characteristic. -/
def Generic (d : K) := ∀ p : P, trim p ≠ [] → ev d p ≠ 0

variable (d : K)
@[simp] theorem ev_add (p q : P) : ev d (add p q) = ev d p + ev d q := by
  induction p generalizing q with
  | nil => simp only [add, ev]; grind
  | cons x p ih =>
    cases q with
    | nil => simp only [add, ev, Semiring.add_zero]
    | cons y q =>
      simp only [add, ev, ih, Ring.intCast_add]
      grind

@[simp] theorem ev_scale (x : Int) (p : P) : ev d (scale x p) = ↑x * ev d p := by
  induction p with
  | nil => simp [scale, ev, Semiring.mul_zero]
  | cons y p ih =>
    change ev d (x * y :: scale x p) = _
    simp only [ev, ih, Ring.intCast_mul]
    grind

@[simp] theorem ev_mul (p q : P) : ev d (mul p q) = ev d p * ev d q := by
  induction p with
  | nil => simp only [mul, ev, Semiring.zero_mul]
  | cons x p ih =>
    cases p <;> simp only [mul, ev_add, ev_scale, ev, Ring.intCast_zero, ih] <;> grind

@[simp] theorem ev_trim (p : P) : ev d (trim p) = ev d p := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    simp only [trim]
    split
    · rename_i h
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
      rw [h.1, ev] at ih
      rw [ev, ev, h.2, Ring.intCast_zero, ← ih]
      grind
    · rw [ev, ev, ih]

theorem divides_sound {p q t : P} (g : Generic d) (ok : divides p q t = true) :
    ev d q ≠ 0 ∧ ev d q * ev d t = ev d p := by
  simp only [divides, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
             beq_iff_eq] at ok
  have eq := congrArg (ev d) ok.2
  rw [ev_trim, ev_trim, ev_mul] at eq
  exact ⟨g q ok.1, eq⟩

end P
end Cert
