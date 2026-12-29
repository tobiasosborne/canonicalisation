import Canon.QuarticCheck.Linear

/-!
# Adjoining a cube root of unity to the rationals

The character calculation uses a primitive cube root of unity. A space cut
out by rational equations has the same dimension over the larger field.
-/

namespace Canon.QuarticCheck

open Lean.Grind

/-- The number `re + im * ω`, with `ω * ω = -1 - ω`. -/
structure Eis where
  re : Rat
  im : Rat

namespace Eis

@[ext] theorem ext {x y : Eis} (h : x.re = y.re) (k : x.im = y.im) : x = y := by
  cases x; cases y; cases h; cases k; rfl

def ofRat (a : Rat) : Eis := ⟨a, 0⟩
/-- A primitive cube root of unity. -/
def omega : Eis := ⟨0, 1⟩

def add (x y : Eis) : Eis := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : Eis) : Eis := ⟨-x.re, -x.im⟩
def mul (x y : Eis) : Eis :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩
def norm (x : Eis) : Rat := x.re * x.re - x.re * x.im + x.im * x.im
def inv (x : Eis) : Eis := ⟨(x.re - x.im) * (norm x)⁻¹, -x.im * (norm x)⁻¹⟩
def pow (x : Eis) : Nat → Eis
  | 0 => ofRat 1
  | n + 1 => mul (pow x n) x

instance : Add Eis := ⟨add⟩
instance : Neg Eis := ⟨neg⟩
instance : Sub Eis := ⟨fun x y => add x (neg y)⟩
instance : Mul Eis := ⟨mul⟩
instance : Inv Eis := ⟨inv⟩
instance : Div Eis := ⟨fun x y => mul x (inv y)⟩
instance : NatCast Eis := ⟨fun n => ofRat n⟩
instance : IntCast Eis := ⟨fun n => ofRat n⟩
instance (n : Nat) : OfNat Eis n := ⟨ofRat n⟩
instance : SMul Nat Eis := ⟨fun n x => mul (ofRat n) x⟩
instance : SMul Int Eis := ⟨fun n x => mul (ofRat n) x⟩
instance : HPow Eis Nat Eis := ⟨pow⟩
instance : HPow Eis Int Eis := ⟨fun x n => match n with
  | .ofNat n => pow x n
  | .negSucc n => inv (pow x (n + 1))⟩

@[simp] theorem re_add (x y : Eis) : (x + y).re = x.re + y.re := rfl
@[simp] theorem im_add (x y : Eis) : (x + y).im = x.im + y.im := rfl
@[simp] theorem re_neg (x : Eis) : (-x).re = -x.re := rfl
@[simp] theorem im_neg (x : Eis) : (-x).im = -x.im := rfl
@[simp] theorem re_mul (x y : Eis) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] theorem im_mul (x y : Eis) :
    (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl
@[simp] theorem re_num (n : Nat) : (OfNat.ofNat n : Eis).re = (n : Rat) := rfl
@[simp] theorem im_num (n : Nat) : (OfNat.ofNat n : Eis).im = 0 := rfl

@[simp] theorem re_zero : (0 : Eis).re = 0 := rfl
@[simp] theorem im_zero : (0 : Eis).im = 0 := rfl
@[simp] theorem re_one : (1 : Eis).re = 1 := rfl
@[simp] theorem im_one : (1 : Eis).im = 0 := rfl

private theorem square_nonneg (a : Rat) : 0 ≤ a * a := by
  rcases Rat.le_total (a := 0) (b := a) with h | h
  · exact Rat.mul_nonneg h h
  · have : 0 ≤ -a := by grind
    have := Rat.mul_nonneg this this
    grind

theorem norm_ne_zero {x : Eis} (h : x ≠ 0) : norm x ≠ 0 := by
  intro hn
  have hs : norm x + norm x + norm x + norm x =
      (x.re + x.re - x.im) * (x.re + x.re - x.im) + 3 * (x.im * x.im) := by
    rw [norm]; grind
  have p := square_nonneg (x.re + x.re - x.im)
  have q := square_nonneg x.im
  have zi : x.im * x.im = 0 := by grind
  have him : x.im = 0 := by rcases Field.of_mul_eq_zero zi with h | h <;> exact h
  have zr : x.re * x.re = 0 := by rw [norm, him] at hn; grind
  have hre : x.re = 0 := by rcases Field.of_mul_eq_zero zr with h | h <;> exact h
  exact h (Eis.ext hre him)

instance : CommRing Eis where
  add_zero x := by ext <;> simp <;> grind
  add_comm x y := by ext <;> simp <;> grind
  add_assoc x y z := by ext <;> simp <;> grind
  mul_assoc x y z := by ext <;> simp <;> grind
  mul_one x := by ext <;> simp <;> grind
  one_mul x := by ext <;> simp <;> grind
  left_distrib x y z := by ext <;> simp <;> grind
  right_distrib x y z := by ext <;> simp <;> grind
  zero_mul x := by ext <;> simp <;> grind
  mul_zero x := by ext <;> simp <;> grind
  mul_comm x y := by ext <;> simp <;> grind
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    ext
    · change ((n + 1 : Nat) : Rat) = (n : Rat) + 1
      exact Rat.natCast_add ..
    · change (0 : Rat) = 0 + 0
      grind
  neg_add_cancel x := by ext <;> simp <;> grind
  sub_eq_add_neg _ _ := rfl
  neg_zsmul n x := by
    change mul (ofRat _) x = neg (mul (ofRat _) x)
    ext <;> simp [mul, neg, ofRat] <;> grind
  intCast_neg n := by
    change ofRat _ = neg (ofRat _)
    ext <;> simp [neg, ofRat]

private theorem mul_inv {x : Eis} (h : x ≠ 0) : x * inv x = 1 := by
  have := Field.mul_inv_cancel (norm_ne_zero h)
  ext
  · change x.re * ((x.re - x.im) * (norm x)⁻¹) - x.im * (-x.im * (norm x)⁻¹) = 1
    rw [← this]
    generalize (norm x)⁻¹ = c
    rw [norm]
    grind
  · change x.re * (-x.im * (norm x)⁻¹) + x.im * ((x.re - x.im) * (norm x)⁻¹) -
      x.im * (-x.im * (norm x)⁻¹) = 0
    grind

private theorem inv_zero' : inv 0 = 0 := by
  ext
  · change ((0 : Rat) - 0) * _ = 0
    grind
  · change -(0 : Rat) * _ = 0
    grind

private theorem one_ne_zero : (1 : Eis) ≠ 0 := fun h => by
  have := congrArg re h
  simp at this

private theorem inv_inv' (x : Eis) : inv (inv x) = x := by
  by_cases h : x = 0
  · rw [h, inv_zero', inv_zero']
  · have e := mul_inv h
    have h' : inv x ≠ 0 := fun z => one_ne_zero (by rw [← e, z]; grind)
    have e' := mul_inv h'
    grind

instance : Field Eis where
  div_eq_mul_inv _ _ := rfl
  zero_ne_one h := one_ne_zero h.symm
  inv_zero := inv_zero'
  mul_inv_cancel := mul_inv
  zpow_zero _ := rfl
  zpow_succ _ _ := rfl
  zpow_neg x n := by
    cases n with
    | ofNat n =>
      cases n with
      | zero =>
        have := mul_inv one_ne_zero
        change (1 : Eis) = inv 1
        grind
      | succ n => rfl
    | negSucc n => exact (inv_inv' (pow x (n + 1))).symm

theorem omega_spec : omega * omega + omega + 1 = 0 := by
  ext <;> simp [omega] <;> decide +kernel

theorem three_ne_zero : (3 : Eis) ≠ 0 := fun h => by
  have : (3 : Rat) = 0 := congrArg re h
  exact absurd this (by decide +kernel)

/-! ## Rational equations keep their dimension -/

variable {X : Type}

theorem lsum_re {ι : Type} (l : List ι) (f : ι → Eis) :
    (lsum l f).re = lsum l fun i => (f i).re := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [lsum_cons, lsum_cons, re_add, ih]

theorem lsum_im {ι : Type} (l : List ι) (f : ι → Eis) :
    (lsum l f).im = lsum l fun i => (f i).im := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [lsum_cons, lsum_cons, im_add, ih]

/-- A rational basis remains a basis after adjoining `ω`. -/
theorem extend {P : (X → Rat) → Prop} {Q : (X → Eis) → Prop} (hP : Subspace P)
    (split : ∀ f, Q f ↔ P (fun x => (f x).re) ∧ P (fun x => (f x).im)) {d : Nat}
    (hd : HasDim P d) : HasDim Q d := by
  obtain ⟨b, hb, coords⟩ := hd
  have re (a : Fin d → Eis) (x : X) :
      (comb a (fun i x => ofRat (b i x)) x).re = comb (fun i => (a i).re) b x := by
    rw [comb, lsum_re]
    exact lsum_congr fun i _ => by
      change (a i).re * b i x - (a i).im * 0 = _
      grind
  have im (a : Fin d → Eis) (x : X) :
      (comb a (fun i x => ofRat (b i x)) x).im = comb (fun i => (a i).im) b x := by
    rw [comb, lsum_im]
    exact lsum_congr fun i _ => by
      change (a i).re * 0 + (a i).im * b i x - (a i).im * 0 = _
      grind
  refine ⟨fun i x => ofRat (b i x), fun i => (split _).mpr ⟨hb i, hP.zero⟩, fun f hf => ?_⟩
  obtain ⟨hr, hi⟩ := (split f).mp hf
  obtain ⟨r, er, ur⟩ := coords _ hr
  obtain ⟨s, es, us⟩ := coords _ hi
  refine ⟨fun i => ⟨r i, s i⟩, fun x => Eis.ext ?_ ?_, fun a ha => ?_⟩
  · rw [re]; exact er x
  · rw [im]; exact es x
  · have h1 := ur (fun i => (a i).re) fun x => by rw [← re, ← ha x]
    have h2 := us (fun i => (a i).im) fun x => by rw [← im, ← ha x]
    funext i
    exact Eis.ext (congrFun h1 i) (congrFun h2 i)

/-- The dimension computed over the larger field is the rational dimension. -/
theorem descend {P : (X → Rat) → Prop} {Q : (X → Eis) → Prop} (hP : Subspace P)
    (hQ : Subspace Q)
    (split : ∀ f, Q f ↔ P (fun x => (f x).re) ∧ P (fun x => (f x).im))
    {l : List X} (all : ∀ x, x ∈ l) {d : Nat} (hd : HasDim Q d) : HasDim P d := by
  obtain ⟨e, he⟩ := exists_dim l hP fun f _ h x => h x (all x)
  rwa [hd.unique hQ (extend hP split he)]

end Eis

end Canon.QuarticCheck
