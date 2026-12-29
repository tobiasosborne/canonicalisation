import Canon.Defect

/-!
Majorana operators on the pair coordinates. A wave function is evaluated
pointwise. It may be supported on a fixed parity slice of the first n bits,
with every other bit zero. Acting on all bits makes the same local operator
laws apply for every register length. No basis of size 2^n is constructed.
-/
universe u

namespace Canon.Defect
open Crossed

abbrev Bits := Nat → Bool
abbrev Wave (A : Type u) := Bits → A

def toggle (j : Nat) (b : Bits) : Bits := fun k => if k = j then !(b k) else b k

theorem toggle_twice (j : Nat) (b : Bits) : toggle j (toggle j b) = b := by
  funext k
  by_cases h : k = j <;> simp [toggle, h]

theorem toggle_comm (j k : Nat) (b : Bits) :
    toggle j (toggle k b) = toggle k (toggle j b) := by
  funext r
  by_cases h : r = j <;> by_cases g : r = k <;> simp [toggle, h, g] <;> split <;> simp

def pref (b : Bits) : Nat → Bool
  | 0 => false
  | n+1 => pref b n ^^ b n

theorem pref_toggle (j n : Nat) (b : Bits) :
    pref (toggle j b) n = (decide (j < n) ^^ pref b n) := by
  induction n with
  | zero => simp [pref]
  | succ n ih =>
    rw [pref, ih, pref]
    by_cases h : n = j
    · subst n
      simp [toggle]
    · have h' : (j < n+1) = (j < n) := by apply propext; omega
      simp [toggle, h, h']

/-- At fixed total q, the n pair coordinates range over this slice. -/
def Register (n : Nat) (q : Bool) (b : Bits) : Prop :=
  pref b n = q ∧ ∀ j, n ≤ j → b j = false

theorem adjacent_closed {n j : Nat} {q : Bool} (h : j + 1 < n) (b : Bits) :
    Register n q (toggle (j+1) (toggle j b)) ↔ Register n q b := by
  have hj : j < n := by omega
  have outside : ∀ k, n ≤ k → toggle (j+1) (toggle j b) k = b k := by
    intro k hk
    simp [toggle, show k ≠ j by omega, show k ≠ j+1 by omega]
  simp only [Register, pref_toggle, h, hj, decide_true, Bool.true_xor, Bool.not_not]
  constructor
  · exact fun ⟨eq,r⟩ => ⟨eq, fun k hk => (outside k hk).symm.trans (r k hk)⟩
  · exact fun ⟨eq,r⟩ => ⟨eq, fun k hk => (outside k hk).trans (r k hk)⟩

variable {A : Type u} [Lean.Grind.CommRing A] (w : Root A)

/-- Coefficient of γ_i on an output coordinate. Y|0⟩ = i|1⟩, so the
prefix includes the toggled bit at odd i and the scalar is −i. -/
def phase (i : Nat) (b : Bits) : A :=
  sign (pref b ((i+1)/2)) * (if i % 2 = 0 then 1 else -imaginary w)

def gamma (i : Nat) (v : Wave A) : Wave A := fun b => phase w i b * v (toggle (i/2) b)

def scale (a : A) (v : Wave A) : Wave A := fun b => a * v b

def add (v u : Wave A) : Wave A := fun b => v b + u b

theorem gamma_scale (i : Nat) (a : A) (v : Wave A) :
    gamma w i (scale a v) = scale a (gamma w i v) := by
  funext b
  simp only [gamma, scale]
  grind

theorem gamma_add (i : Nat) (v u : Wave A) :
    gamma w i (add v u) = add (gamma w i v) (gamma w i u) := by
  funext b
  simp only [gamma, add]
  grind

theorem phase_toggle (i j : Nat) (b : Bits) :
    phase w i (toggle j b) = sign (decide (j < (i+1)/2)) * phase w i b := by
  simp only [phase, pref_toggle, sign_mul]
  grind

theorem gamma_sq (i : Nat) (v : Wave A) : gamma w i (gamma w i v) = v := by
  funext b
  simp only [gamma, phase_toggle, toggle_twice]
  unfold phase
  have hi := i_sq w
  have hs := sign_sq (A := A) (pref b ((i+1)/2))
  by_cases h : i % 2 = 0
  · simp only [h, ite_true, show ¬ (i/2 < (i+1)/2) by omega, decide_false]
    rw [show sign (A := A) false = 1 from rfl]
    grind
  · simp only [h, ite_false, show i/2 < (i+1)/2 by omega, decide_true]
    rw [show sign (A := A) true = -1 from rfl]
    grind

theorem gamma_anti {i j : Nat} (h : i ≠ j) (v : Wave A) :
    gamma w i (gamma w j v) = scale (-1) (gamma w j (gamma w i v)) := by
  funext b
  simp only [gamma, phase_toggle, scale]
  rw [toggle_comm (j/2) (i/2)]
  have he : decide (i/2 < (j+1)/2) = !(decide (j/2 < (i+1)/2)) := by
    by_cases hj : j/2 < (i+1)/2
    · simp [hj, show ¬(i/2 < (j+1)/2) by omega]
    · simp [hj, show i/2 < (j+1)/2 by omega]
  rw [he, sign_not]
  grind

/-- Oriented fermion parity −i γ_i γ_j. -/
def probe (i j : Nat) (v : Wave A) : Wave A :=
  scale (-imaginary w) (gamma w i (gamma w j v))

/-- The diagonal Z operator of a paired channel. -/
theorem probe_even (j : Nat) (v : Wave A) (b : Bits) :
    probe w (2*j) (2*j+1) v b = sign (b j) * v b := by
  simp only [probe, scale, gamma, phase_toggle]
  simp only [phase,
    show (2*j+1+1)/2 = j+1 by omega, show (2*j+1)/2 = j by omega,
    show 2*j/2 = j by omega, toggle_twice, show (2*j+1)%2 ≠ 0 by omega,
    show 2*j%2 = 0 by omega, ite_true, ite_false, Nat.lt_succ_self,
    decide_true, pref, sign_mul]
  have hi := i_sq w
  have hs := sign_sq (A := A) (pref b j)
  have st : sign (A := A) true = -1 := rfl
  rw [st]
  grind

/-- The XX operator between two pairs. -/
theorem probe_odd (j : Nat) (v : Wave A) (b : Bits) :
    probe w (2*j+1) (2*j+2) v b = v (toggle (j+1) (toggle j b)) := by
  simp only [probe, scale, gamma, phase_toggle]
  simp only [phase,
    show (2*j+2+1)/2 = j+1 by omega, show (2*j+1+1)/2 = j+1 by omega,
    show (2*j+1)/2 = j by omega,
    show (2*j+1)%2 ≠ 0 by omega, show (2*j+2)%2 = 0 by omega,
    ite_true, ite_false, Nat.lt_succ_self, decide_true]
  have hi := i_sq w
  have hs := sign_sq (A := A) (pref b (j+1))
  have st : sign (A := A) true = -1 := rfl
  rw [st]
  grind

/-- The exchange with the common nonzero diagonal coefficient removed. -/
def rotate (reverse : Bool) (i : Nat) (v : Wave A) : Wave A :=
  add v (scale (sign reverse) (gamma w i (gamma w (i+1) v)))

theorem rotate_as_probe (r : Bool) (i : Nat) (v : Wave A) (b : Bits) :
    rotate w r i v b = v b + imaginary w * sign r * probe w i (i+1) v b := by
  simp only [rotate, add, scale, probe]
  have := i_sq w
  grind

/-- Positive braid, with its scalar retained. -/
def exchange (s : Signs) (d : Bool) (i : Nat) (v : Wave A) : Wave A :=
  scale (w.value (diagonal s d)) (rotate w (d ^^ s.fermion) i v)

theorem exchange_even (s : Signs) (d : Bool) (j : Nat) (v : Wave A) (b : Bits) :
    exchange w s d (2*j) v b =
      ((solution s).map w.value).R (species d) (species d) (channel (b j)) * v b := by
  simp only [exchange, scale, rotate_as_probe, probe_even, within, sign_mul]
  grind

theorem exchange_odd (s : Signs) (d : Bool) (j : Nat) (v : Wave A) (b : Bits) :
    exchange w s d (2*j+1) v b =
      between ((solution s).map w.value) d (b j) (b j) * v b +
      between ((solution s).map w.value) d (b j) (!(b j)) * v (toggle (j+1) (toggle j b)) := by
  have hn : b j ≠ !(b j) := by cases b j <;> decide
  simp only [exchange, scale, rotate_as_probe, probe_odd, across, hn, ite_true, ite_false]
  grind

/-- Legal adjacent braids do not leak out of a fixed total charge. -/
theorem exchange_closed {n i : Nat} {q d : Bool} {v : Wave A}
    (inside : i+1 < 2*n) (supported : ∀ b, ¬ Register n q b → v b = 0)
    (s : Signs) (b : Bits) (h : ¬Register n q b) : exchange w s d i v b = 0 := by
  obtain ⟨j, rfl | rfl⟩ : ∃ j, i = 2*j ∨ i = 2*j+1 := ⟨i/2, by omega⟩
  · rw [exchange_even, supported b h]; grind
  · have hh := mt (adjacent_closed (n := n) (j := j) (q := q) (by omega) b).mp h
    rw [exchange_odd, supported b h, supported _ hh]; grind

end Canon.Defect
