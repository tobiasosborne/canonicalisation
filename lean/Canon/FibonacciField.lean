import Canon.FibonacciConjugate
import Canon.FibonacciPositive

/-!
The field Q(√5) with coordinates over 1 and φ = (1 + √5)/2. There are exactly
two gauge classes of consistent tables. Neither contains an orthogonal table.
The executable pentagon check runs in this field.
-/

namespace Canon.Fibonacci
open Lean.Grind Charge

/-- The number c + dφ. -/
structure Golden where
  c : Rat
  d : Rat
  deriving DecidableEq

namespace Golden

@[ext] theorem ext {x y : Golden} (h : x.c = y.c) (k : x.d = y.d) : x = y := by
  cases x; cases y; simp_all

instance : Add Golden := ⟨fun x y => ⟨x.c + y.c, x.d + y.d⟩⟩
instance : Mul Golden := ⟨fun x y => ⟨x.c * y.c + x.d * y.d, x.c * y.d + x.d * y.c + x.d * y.d⟩⟩
instance : Neg Golden := ⟨fun x => ⟨-x.c, -x.d⟩⟩
instance : Sub Golden := ⟨fun x y => ⟨x.c - y.c, x.d - y.d⟩⟩
instance : NatCast Golden := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast Golden := ⟨fun n => ⟨n, 0⟩⟩
instance (n : Nat) : OfNat Golden n := ⟨⟨n, 0⟩⟩
instance : HPow Golden Nat Golden := ⟨fun x n => n.rec 1 fun _ y => y * x⟩
instance : SMul Nat Golden := ⟨fun n x => (n : Golden) * x⟩
instance : SMul Int Golden := ⟨fun n x => (n : Golden) * x⟩

theorem add_c (x y : Golden) : (x + y).c = x.c + y.c := rfl
theorem add_d (x y : Golden) : (x + y).d = x.d + y.d := rfl
theorem mul_c (x y : Golden) : (x * y).c = x.c * y.c + x.d * y.d := rfl
theorem mul_d (x y : Golden) : (x * y).d = x.c * y.d + x.d * y.c + x.d * y.d := rfl
theorem neg_c (x : Golden) : (-x).c = -x.c := rfl
theorem neg_d (x : Golden) : (-x).d = -x.d := rfl
theorem sub_c (x y : Golden) : (x - y).c = x.c - y.c := rfl
theorem sub_d (x y : Golden) : (x - y).d = x.d - y.d := rfl
theorem one_c : (1 : Golden).c = 1 := rfl
theorem one_d : (1 : Golden).d = 0 := rfl
theorem zero_c : (0 : Golden).c = 0 := rfl
theorem zero_d : (0 : Golden).d = 0 := rfl

local macro "coordinates" : tactic => `(tactic|
  (intros; apply ext <;>
    simp only [add_c, add_d, mul_c, mul_d, neg_c, neg_d, sub_c, sub_d, one_c, one_d, zero_c,
      zero_d] <;> grind))

instance : CommRing Golden where
  add_zero := by coordinates
  add_comm := by coordinates
  add_assoc := by coordinates
  mul_assoc := by coordinates
  mul_comm := by coordinates
  mul_one := by coordinates
  one_mul := by coordinates
  left_distrib := by coordinates
  right_distrib := by coordinates
  zero_mul := by coordinates
  mul_zero := by coordinates
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    apply ext
    · change ((n + 1 : Nat) : Rat) = (n : Rat) + 1
      simp
    · change (0 : Rat) = 0 + 0
      grind
  neg_add_cancel := by coordinates
  sub_eq_add_neg := by coordinates
  neg_zsmul n x := by
    apply ext
    · change ((-n : Int) : Rat) * x.c + 0 * x.d = -((n : Rat) * x.c + 0 * x.d)
      simp only [Rat.intCast_neg]; grind
    · change ((-n : Int) : Rat) * x.d + 0 * x.c + 0 * x.d = -((n : Rat) * x.d + 0 * x.c + 0 * x.d)
      simp only [Rat.intCast_neg]; grind

end Golden

/-- The number 1/φ = φ - 1. -/
def inversePhi : Golden := ⟨-1, 1⟩

theorem inversePhi_root : inversePhi * inversePhi + inversePhi = 1 := by decide +kernel

theorem inversePhi_conjugate : conjugate inversePhi = ⟨0, -1⟩ := by decide +kernel

/-- No integer square is five times another one, except zero. -/
theorem five_descent : ∀ n m : Nat, m * m = 5 * (n * n) → n = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m h
    have hm : m % 5 = 0 := by
      have : m * m % 5 = 0 := by omega
      rw [Nat.mul_mod] at this
      have small : m % 5 < 5 := Nat.mod_lt _ (by decide)
      generalize m % 5 = r at this small
      match r, small with
      | 0, _ => rfl
      | 1, _ | 2, _ | 3, _ | 4, _ => simp at this
    obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero hm
    have hn : n * n = 5 * (k * k) := by
      have : 5 * k * (5 * k) = 25 * (k * k) := by grind
      omega
    apply Classical.byContradiction
    intro nonzero
    have less : k < n := by
      apply Nat.lt_of_not_le
      intro le
      have := Nat.mul_le_mul le le
      have : 0 < n * n := Nat.mul_pos (by omega) (by omega)
      omega
    have := ih k less n hn
    rw [this] at hn
    have : 0 < n * n := Nat.mul_pos (by omega) (by omega)
    omega

/-- √5 is irrational. -/
theorem no_root_five (x : Rat) : x * x ≠ 5 := by
  intro h
  have e : mkRat (x.num * x.num) (x.den * x.den) = mkRat 5 1 := by
    rw [← Rat.mul_def', h]
    decide
  have nz := x.den_nz
  rw [Rat.mkRat_eq_iff (Nat.mul_ne_zero nz nz) (by decide)] at e
  apply nz
  apply five_descent x.den x.num.natAbs
  have : (x.num.natAbs * x.num.natAbs : Int) = x.num * x.num := Int.natAbs_mul_self
  apply Int.ofNat.inj
  simp only [Int.ofNat_eq_natCast, Int.natCast_mul]
  grind

namespace Golden

/-- Exchange √5 and -√5. -/
def conj (x : Golden) : Golden := ⟨x.c + x.d, -x.d⟩

def conjHom : Hom Golden Golden where
  map := conj
  one := by decide +kernel
  add x y := by apply ext <;> simp only [conj, add_c, add_d] <;> grind
  mul x y := by apply ext <;> simp only [conj, mul_c, mul_d] <;> grind

def norm (x : Golden) : Rat := x.c * x.c + x.c * x.d - x.d * x.d

theorem norm_mul (x y : Golden) : norm (x * y) = norm x * norm y := by
  simp only [norm, mul_c, mul_d]; grind

theorem norm_zero {x : Golden} (h : norm x = 0) : x = 0 := by
  have square : (2 * x.c + x.d) * (2 * x.c + x.d) = 5 * (x.d * x.d) := by
    simp only [norm] at h; grind
  have hd : x.d = 0 := by
    apply Classical.byContradiction
    intro nonzero
    apply no_root_five ((2 * x.c + x.d) / x.d)
    grind
  have hc : x.c = 0 := by
    rw [hd] at square
    grind
  exact ext hc hd

theorem domain (x y : Golden) (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have : norm x * norm y = 0 := by rw [← norm_mul, h]; decide +kernel
  have : norm x = 0 ∨ norm y = 0 := by grind
  exact this.imp norm_zero norm_zero

end Golden

/-- Over Q(√5) every consistent table lies in exactly one of two gauge classes. -/
theorem two_classes (F : Table Golden) (units : UnitsInvertible F) (h : Pentagon F) :
    (Equivalent F (table inversePhi) ∧ ¬Equivalent F (table (conjugate inversePhi))) ∨
    (Equivalent F (table (conjugate inversePhi)) ∧ ¬Equivalent F (table inversePhi)) := by
  obtain ⟨e,root⟩ := classification F units h
  have distinct := conjugate_inequivalent inversePhi_root (by decide +kernel)
  rcases roots Golden.domain inversePhi_root root with r | r <;> rw [r] at e
  · exact .inl ⟨e, fun k => distinct (e.symm.trans k)⟩
  · exact .inr ⟨e, fun k => distinct (k.symm.trans e)⟩

/-- The field automorphism exchanges the two classes. -/
theorem conjugation_exchanges (F : Table Golden) :
    Equivalent F (table inversePhi) ↔
      Equivalent (Golden.conjHom.apply F) (table (conjugate inversePhi)) := by
  have move : Golden.conjHom.map inversePhi = conjugate inversePhi := by decide +kernel
  have back : Golden.conjHom.map (conjugate inversePhi) = inversePhi := by decide +kernel
  constructor
  · exact conjugate_class Golden.conjHom move
  · intro h
    have k := Golden.conjHom.equivalent h
    rw [Golden.conjHom.table, back] at k
    have twice : Golden.conjHom.apply (Golden.conjHom.apply F) = F := by
      funext a b c d e f
      apply Golden.ext <;>
        simp only [Hom.apply, Golden.conjHom, Golden.conj] <;> grind
    rwa [twice] at k

theorem not_square (w : Golden) : w * w ≠ inversePhi ∧ w * w ≠ conjugate inversePhi := by
  have key (x : Golden) (hx : Golden.norm x = -1) : w * w ≠ x := by
    intro h
    have := Golden.norm_mul w w
    rw [h, hx] at this
    have := OrderedRing.sq_nonneg (a := Golden.norm w)
    grind
  exact ⟨key _ (by decide +kernel), key _ (by decide +kernel)⟩

/-- No table with entries in Q(√5) is both consistent and orthogonal. -/
theorem no_orthogonal (F : Table Golden) (units : UnitsInvertible F) (h : Pentagon F) :
    ¬Orthogonal F := by
  intro o
  obtain ⟨e,root⟩ := classification F units h
  obtain ⟨w,hw⟩ := (orthogonal_iff root).mp ⟨F,e.symm,o⟩
  rcases roots Golden.domain inversePhi_root root with r | r <;> rw [r] at hw
  · exact (not_square w).1 hw
  · exact (not_square w).2 hw

/-! ### Executable checks -/

/-- Reverse the sign of the lower right corner. -/
def corrupt {K : Type} [One K] [Neg K] (a : K) : Table K
  | tau, tau, tau, tau, tau, tau => a
  | p, q, r, s, e, f => table a p q r s e f

theorem executable : failures (table inversePhi) = [] ∧
    failures (table (conjugate inversePhi)) = [] :=
  ⟨(pentagon_iff _).mpr (sufficient _ inversePhi_root),
    (pentagon_iff _).mpr (sufficient _ (conjugate_root inversePhi_root))⟩

theorem corruption : (failures (corrupt inversePhi)).length = 4 ∧
    (failures (corrupt (conjugate inversePhi))).length = 4 := by decide +kernel

end Canon.Fibonacci
