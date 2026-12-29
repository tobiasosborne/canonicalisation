import Canon.Crossed

/-!
Pair coordinates and the exact local representation for a string of identical
duality defects. We use both species, all eight choices of signs, and the actual
crossed symbols. Coordinates record fusion outcomes, never equivalences of
objects. The integer indices of strands and pairs start at zero.
-/
universe u

namespace Canon.Defect
open Crossed Crossed.Charge

def species (minusSide : Bool) : Charge := if minusSide then minus else plus

def channel (bit : Bool) : Charge := if bit then psi else one

theorem pair_channels (d : Bool) :
    fuse (species d) (species d) = [channel false, channel true] := by
  cases d <;> rfl

theorem channel_fuse (a b : Bool) : fuse (channel a) (channel b) = [channel (a ^^ b)] := by
  cases a <;> cases b <;> rfl

theorem channel_injective {a b : Bool} (h : channel a = channel b) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

/-- Pair the leaves, then associate the pair outputs to the right. -/
def Admissible (d : Bool) : List Charge → Charge → Prop
  | [], t => t = one
  | c :: cs, t => c ∈ fuse (species d) (species d) ∧
      ∃ q, Admissible d cs q ∧ t ∈ fuse c q

def parity (xs : List Bool) : Bool := xs.foldr (· ^^ ·) false

theorem coordinates (d : Bool) (cs : List Charge) (t : Charge) :
    Admissible d cs t ↔ ∃ xs, cs = xs.map channel ∧ t = channel (parity xs) := by
  induction cs generalizing t with
  | nil =>
    simp [Admissible, parity, channel]
  | cons c cs ih =>
    rw [Admissible, pair_channels]
    constructor
    · rintro ⟨hc, q, hq, ht⟩
      obtain ⟨xs, rfl, rfl⟩ := (ih q).mp hq
      obtain ⟨b, rfl⟩ : ∃ b, c = channel b := by
        simp at hc
        rcases hc with rfl | rfl
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩
      rw [channel_fuse, List.mem_singleton] at ht
      exact ⟨b :: xs, rfl, ht⟩
    · rintro ⟨_ | ⟨b, xs⟩, h, rfl⟩
      · contradiction
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by cases b <;> simp, channel (parity xs), (ih _).mpr ⟨xs,rfl,rfl⟩, ?_⟩
      rw [channel_fuse]
      exact List.mem_singleton.mpr rfl

/-- At fixed total charge, store all bits except the first one. -/
def encode (q : Bool) (free : List Bool) : List Charge :=
  ((q ^^ parity free) :: free).map channel

theorem encoded (d q : Bool) (free : List Bool) :
    Admissible d (encode q free) (channel q) ∧
    (encode q free).length = free.length + 1 ∧
    ((encode q free).tail.map magnetic) = free := by
  have inv : ∀ b, magnetic (channel b) = b := by intro b; cases b <;> rfl
  refine ⟨(coordinates ..).mpr ⟨(q ^^ parity free) :: free, rfl, ?_⟩, ?_⟩
  · simp [parity]
  · simp [encode, List.map_map, Function.comp_def, inv]

theorem complete {d q : Bool} {cs : List Charge} (ok : Admissible d cs (channel q))
    (nonempty : cs ≠ []) : encode q (cs.tail.map magnetic) = cs := by
  obtain ⟨_ | ⟨b,xs⟩, h, ht⟩ := (coordinates ..).mp ok
  · exact (nonempty h).elim
  have eq := channel_injective ht
  have inv : ∀ a, magnetic (channel a) = a := by intro a; cases a <;> rfl
  rw [h, eq]
  simp [encode, parity, List.map_map, Function.comp_def, inv]

section Local
variable {A : Type u} [Lean.Grind.CommRing A] (w : Root A)

/-- Phase -1 for a set bit, 1 otherwise. -/
def sign (b : Bool) : A := if b then -1 else 1

theorem sign_mul (p q : Bool) : sign (A := A) (p ^^ q) = sign p * sign q := by
  cases p <;> cases q <;> simp [sign] <;> grind

theorem sign_sq (p : Bool) : sign (A := A) p * sign p = 1 := by
  cases p <;> simp [sign] <;> grind

theorem sign_not (p : Bool) : sign (A := A) (!p) = -sign p := by
  cases p <;> simp [sign] <;> grind

/-- The diagonal entry of the exchange between pairs is
R(vacuum) times exp(−iπx/4)/√2, x = species times the fermion sign. -/
def diagonal (s : Signs) (d : Bool) : Crossed.Sum :=
  [⟨(braid s (species d) (species d) one + 2 * orient (!(d ^^ s.fermion))) % 16, 1⟩]

def imaginary : A := w.zeta ^ 4

theorem i_sq : imaginary w * imaginary w = -1 := by
  unfold imaginary
  have := w.eight
  grind

/-- The two intermediate channels of the F R Fᵀ exchange. -/
def between {K : Type u} [Mul K] [Add K] (D : Data K) (d p q : Bool) : K :=
  let a := species d
  let term := fun k => D.F a a a a (channel p) k *
    (D.R a a k * D.F a a a a (channel q) k)
  term one + term psi

/-- Associating the last two leaves of the four-strand block costs no
extra phase, even when the first pair and the output are both fermions. -/
theorem regroup (s : Signs) (d p q : Bool) :
    ((solution s).map w.value).F (channel p) (species d) (species d)
      (channel (p ^^ q)) (species d) (channel q) = 1 := by
  rw [← w.value_one]
  apply w.same_sound
  cases d <;> cases p <;> cases q <;> rfl

private theorem i_sign (b : Bool) : w.value (root (4 + Crossed.flip b)) = imaginary w * sign b := by
  cases b <;> simp [root, Root.value, Crossed.flip, sign, imaginary]
  all_goals have := w.eight; grind

/-- In a pair the exchange is diagonal. Its generator is Z. -/
theorem within (s : Signs) (d b : Bool) :
    ((solution s).map w.value).R (species d) (species d) (channel b) =
      w.value (diagonal s d) * (1 + imaginary w * sign (d ^^ s.fermion ^^ b)) := by
  rw [← i_sign, ← w.value_one, ← w.value_add, ← w.value_mul]
  apply w.same_sound
  rcases s with ⟨k,e,f⟩
  cases k <;> cases e <;> cases f <;> cases d <;> cases b <;> decide +kernel

/-- Crossing the middle two leaves either preserves both pair bits or flips
both. The output XOR is fixed. The off-diagonal multiplier is i x. -/
theorem across (s : Signs) (d p q : Bool) :
    between ((solution s).map w.value) d p q =
      w.value (diagonal s d) * (if p = q then 1 else imaginary w * sign (d ^^ s.fermion)) := by
  have h : between ((solution s).map w.value) d p q =
      w.value (between (solution s) d p q) := by
    simp only [between, Data.map, w.value_add, w.value_mul]
  rw [h, ← i_sign, ← w.value_one, ← apply_ite w.value, ← w.value_mul]
  apply w.same_sound
  rcases s with ⟨k,e,f⟩
  cases k <;> cases e <;> cases f <;> cases d <;> cases p <;> cases q <;> decide +kernel

end Local
end Canon.Defect
