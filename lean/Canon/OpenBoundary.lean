import Canon.Coset

/-!
# Symmetries of an open object and their effect on its boundary

A group `H` of signed symmetries acts on the boundary through a homomorphism
`ρ`. Its kernel contains the symmetries that fix every leg. The results below
recover `H` from its boundary image and that kernel, and identify when the
sign is a function of the effect on the boundary.
-/

namespace Canon.Open

open Composition Chain
open Schreier (Generated Closure)

universe u v w

variable {G : Type u} {B : Type v} {X : Type w} {K : Group G} {L : Group B}
  {H : G → Prop} {g h t : G}

/-! ## Transports form a torsor on both sides -/

/-- The permitted moves from `x` to `y`. -/
def Transport (A : RightAction K X) (H : G → Prop) (x y : X) (g : G) : Prop :=
  H g ∧ A.act x g = y

theorem cancel_left {a b c : G} (h : K.mul a b = K.mul a c) : b = c := by
  have := congrArg (K.mul (K.inv a)) h
  rwa [← K.mul_assoc, ← K.mul_assoc, K.inv_mul, K.one_mul, K.one_mul] at this

theorem cancel_right {a b c : G} (h : K.mul b a = K.mul c a) : b = c := by
  have := congrArg (K.mul · (K.inv a)) h
  rwa [K.mul_assoc, K.mul_assoc, K.mul_inv, K.mul_one, K.mul_one] at this

theorem inv_unique {a b : G} (h : K.mul a b = K.one) : b = K.inv a :=
  cancel_left (K := K) (a := a) (h.trans (K.mul_inv a).symm)

variable {A : RightAction K X} {x y c : X} {a b : G}

theorem Transport.inv (S : IsSubgroup K H) (h : Transport A H x y g) :
    Transport A H y x (K.inv g) :=
  ⟨S.inv h.1, by rw [← h.2, A.act_mul, K.mul_inv, A.act_one]⟩

theorem Transport.trans {z : X} (S : IsSubgroup K H) (h : Transport A H x y g)
    (k : Transport A H y z t) : Transport A H x z (K.mul g t) :=
  ⟨S.mul h.1 k.1, by rw [← A.act_mul, h.2, k.2]⟩

/-- Symmetries of the source act freely and transitively on the left. -/
theorem left_torsor (S : IsSubgroup K H) (base : Transport A H x y t) (g : G) :
    Transport A H x y g ↔ ∃ s, stabiliser A H x s ∧ g = K.mul s t ∧
      ∀ s', g = K.mul s' t → s' = s := by
  constructor
  · intro hg
    refine ⟨K.mul g (K.inv t), hg.trans S (base.inv S), ?_, ?_⟩
    · rw [K.mul_assoc, K.inv_mul, K.mul_one]
    · rintro s' rfl
      rw [K.mul_assoc, K.mul_inv, K.mul_one]
  · rintro ⟨s, hs, rfl, _⟩
    exact Transport.trans S hs base

/-- Symmetries of the target act freely and transitively on the right. -/
theorem right_torsor (S : IsSubgroup K H) (base : Transport A H x y t) (g : G) :
    Transport A H x y g ↔ ∃ s, stabiliser A H y s ∧ g = K.mul t s ∧
      ∀ s', g = K.mul t s' → s' = s := by
  constructor
  · intro hg
    refine ⟨K.mul (K.inv t) g, (base.inv S).trans S hg, ?_, ?_⟩
    · rw [← K.mul_assoc, K.mul_inv, K.one_mul]
    · rintro s' rfl
      rw [← K.mul_assoc, K.inv_mul, K.one_mul]
  · rintro ⟨s, hs, rfl, _⟩
    exact base.trans S hs

/-- With one transport `a`, `b` from each input to a common representative,
the moves between the inputs are the conjugates of its symmetries. -/
theorem skeleton_transport (S : IsSubgroup K H) (ha : Transport A H x c a)
    (hb : Transport A H y c b) (g : G) :
    Transport A H x y g ↔
      ∃ r, stabiliser A H c r ∧ g = K.mul (K.mul a r) (K.inv b) := by
  constructor
  · intro hg
    refine ⟨K.mul (K.mul (K.inv a) g) b, ((ha.inv S).trans S hg).trans S hb, ?_⟩
    simp only [K.mul_assoc, K.mul_inv, K.mul_one]
    rw [← K.mul_assoc, K.mul_inv, K.one_mul]
  · rintro ⟨r, hr, rfl⟩
    exact (ha.trans S hr).trans S (hb.inv S)

/-! ## Homomorphisms, kernels and lifts -/

/-- A homomorphism for products written in application order. -/
structure Hom (K : Group G) (L : Group B) where
  map : G → B
  map_mul : ∀ g h, map (K.mul g h) = L.mul (map g) (map h)

namespace Hom

variable (ρ : Hom K L)

theorem map_one : ρ.map K.one = L.one := by
  have h := ρ.map_mul K.one K.one
  rw [K.one_mul] at h
  exact cancel_left (K := L) (h.symm.trans (L.mul_one _).symm)

theorem map_inv (g : G) : ρ.map (K.inv g) = L.inv (ρ.map g) :=
  inv_unique (K := L) (by rw [← ρ.map_mul, K.mul_inv, ρ.map_one])

/-- The elements of `H` with no effect on the target. -/
def Kernel (H : G → Prop) (g : G) : Prop := H g ∧ ρ.map g = L.one

/-- The effects of `H` on the target. -/
def Image (H : G → Prop) (b : B) : Prop := ∃ g, H g ∧ ρ.map g = b

theorem image_subgroup (S : IsSubgroup K H) : IsSubgroup L (ρ.Image H) := by
  refine ⟨⟨_, S.one, ρ.map_one⟩, ?_, ?_⟩
  · rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨_, S.mul hg hh, ρ.map_mul g h⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact ⟨_, S.inv hg, ρ.map_inv g⟩

theorem kernel_subgroup (S : IsSubgroup K H) : IsSubgroup K (ρ.Kernel H) := by
  refine ⟨⟨S.one, ρ.map_one⟩, ?_, ?_⟩
  · rintro g h ⟨hg, eg⟩ ⟨hh, eh⟩
    exact ⟨S.mul hg hh, by rw [ρ.map_mul, eg, eh, L.one_mul]⟩
  · rintro g ⟨hg, eg⟩
    exact ⟨S.inv hg, by rw [ρ.map_inv, eg]; exact (inv_unique (L.one_mul _)).symm⟩

/-- Two elements with the same effect differ by one kernel element. -/
theorem lifts_iff (S : IsSubgroup K H) (ht : H t) (g : G) :
    H g ∧ ρ.map g = ρ.map t ↔ ∃ k, ρ.Kernel H k ∧ g = K.mul k t := by
  constructor
  · rintro ⟨hg, eq⟩
    refine ⟨K.mul g (K.inv t), ⟨S.mul hg (S.inv ht), ?_⟩, ?_⟩
    · rw [ρ.map_mul, ρ.map_inv, eq, L.mul_inv]
    · rw [K.mul_assoc, K.inv_mul, K.mul_one]
  · rintro ⟨k, ⟨hk, ek⟩, rfl⟩
    exact ⟨S.mul hk ht, by rw [ρ.map_mul, ek, L.one_mul]⟩

theorem generated_lift {W : List G} {b : B} (hb : Generated L (W.map ρ.map) b) :
    ∃ g, Generated K W g ∧ ρ.map g = b := by
  induction hb with
  | one => exact ⟨_, .one, ρ.map_one⟩
  | gen hm =>
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
    exact ⟨g, .gen hg, rfl⟩
  | mul _ _ ih ik =>
    obtain ⟨g, hg, rfl⟩ := ih
    obtain ⟨h, hh, rfl⟩ := ik
    exact ⟨_, .mul hg hh, ρ.map_mul g h⟩
  | inv _ ih =>
    obtain ⟨g, hg, rfl⟩ := ih
    exact ⟨_, .inv hg, ρ.map_inv g⟩

theorem generated_map {W : List G} (hg : Generated K W g) :
    Generated L (W.map ρ.map) (ρ.map g) := by
  induction hg with
  | one => rw [ρ.map_one]; exact .one
  | gen hm => exact .gen (List.mem_map_of_mem hm)
  | mul _ _ ih ik => rw [ρ.map_mul]; exact .mul ih ik
  | inv _ ih => rw [ρ.map_inv]; exact .inv ih

theorem image_generated (W : List G) :
    ρ.Image (Generated K W) = Generated L (W.map ρ.map) := by
  funext b
  apply propext
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ρ.generated_map hg
  · exact ρ.generated_lift

/-- Kernel generators and one lift of each image generator generate the group. -/
theorem extension_generates (S : IsSubgroup K H) {N W : List G}
    (kernel : Generated K N = ρ.Kernel H) (inside : ∀ w ∈ W, H w)
    (image : Generated L (W.map ρ.map) = ρ.Image H) :
    Generated K (N ++ W) = H := by
  funext g
  apply propext
  constructor
  · apply Coset.generated_le S
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · have : ρ.Kernel H d := kernel ▸ Closure.gen hd
      exact this.1
    · exact inside d hd
  · intro hg
    have hb : Generated L (W.map ρ.map) (ρ.map g) := image ▸ ⟨g, hg, rfl⟩
    obtain ⟨t, ht, eq⟩ := ρ.generated_lift hb
    have hT := Coset.generated_le S inside ht
    obtain ⟨k, hk, rfl⟩ := (ρ.lifts_iff S hT g).mp ⟨hg, eq.symm⟩
    have hk' : Generated K N k := kernel ▸ hk
    exact .mul (hk'.lift fun _ hm => .gen (List.mem_append_left _ hm))
      (ht.lift fun _ hm => .gen (List.mem_append_right _ hm))

/-- Translate the target by the effect of each element. The stabiliser of the
identity is the kernel and its orbit is the image. -/
def translation : RightAction K B where
  act b g := L.mul b (ρ.map g)
  act_one b := by rw [ρ.map_one, L.mul_one]
  act_mul b g h := by rw [ρ.map_mul, L.mul_assoc]

theorem translation_stabiliser :
    stabiliser ρ.translation H L.one = ρ.Kernel H := by
  funext g
  apply propext
  exact and_congr_right' (by
    show L.mul L.one (ρ.map g) = L.one ↔ _
    rw [L.one_mul])

/-- The order is the product of the orders of the image and the kernel. -/
theorem extension_order (S : IsSubgroup K H) {m n : Nat}
    (image : HasOrder (ρ.Image H) m) (kernel : HasOrder (ρ.Kernel H) n) :
    HasOrder H (m * n) := by
  classical
  obtain ⟨ys, distinct, mem, rfl⟩ := image
  let t (b : B) : G := if hb : ρ.Image H b then hb.choose else K.one
  have entry (b : B) (hb : b ∈ ys) : H (t b) ∧ ρ.translation.act L.one (t b) = b := by
    have ex := (mem b).mp hb
    simp only [t, ex, dite_true]
    exact ⟨ex.choose_spec.1, (L.one_mul _).trans ex.choose_spec.2⟩
  have cover (g : G) (hg : H g) : ρ.translation.act L.one g ∈ ys :=
    (mem _).mpr ⟨g, hg, (L.one_mul _).symm⟩
  have T := Transversal.of_orbit distinct entry cover
  have total := T.order_mul S (ρ.translation_stabiliser ▸ kernel)
  rwa [List.length_map] at total

end Hom

/-! ## The sign seen from the boundary -/

variable {ρ : Hom K L} {neg : G → Bool}

/-- The sign descends to the boundary exactly when the kernel is even. An odd
element of `H` with a visible effect does not prevent this. -/
theorem sign_descends_iff (S : IsSubgroup K H)
    (mul : ∀ a b, neg (K.mul a b) = (neg a ^^ neg b)) :
    (∃ χ : B → Bool, ∀ g, H g → neg g = χ (ρ.map g)) ↔
      ∀ k, ρ.Kernel H k → neg k = false := by
  classical
  have one : neg K.one = false := by
    have h := mul K.one K.one
    rw [K.one_mul, Bool.xor_self] at h
    exact h
  constructor
  · rintro ⟨χ, h⟩ k ⟨hk, ek⟩
    rw [h k hk, ek, ← ρ.map_one, ← h _ S.one, one]
  · intro even
    refine ⟨fun b => if hb : ρ.Image H b then neg hb.choose else false, fun g hg => ?_⟩
    have ex : ρ.Image H (ρ.map g) := ⟨g, hg, rfl⟩
    simp only [ex, dite_true]
    obtain ⟨k, hk, eq⟩ := (ρ.lifts_iff S ex.choose_spec.1 g).mp
      ⟨hg, ex.choose_spec.2.symm⟩
    conv => lhs; rw [eq, mul, even k hk, Bool.false_xor]

def signed (b : Bool) (z : Int) : Int := if b then -z else z

/-- A value on every relabelling of the boundary, compatible with each signed
symmetry. It models a tensor at pairwise distinct index values. -/
def Covariant (ρ : Hom K L) (H : G → Prop) (neg : G → Bool) (value : B → Int) : Prop :=
  ∀ g, H g → ∀ b, value (L.mul (ρ.map g) b) = signed (neg g) (value b)

/-- An odd symmetry fixing the boundary forces every value to vanish. -/
theorem vanishes_of_odd_kernel {k : G} (hk : ρ.Kernel H k) (odd : neg k = true)
    {value : B → Int} (cov : Covariant ρ H neg value) (b : B) : value b = 0 := by
  have h := cov k hk.1 b
  rw [hk.2, L.one_mul, odd] at h
  simp only [signed, ite_true] at h
  omega

/-- Without such a symmetry a nonzero compatible value exists. In particular
an odd symmetry that moves a leg is no reason to discard an open object. -/
theorem nonzero_iff (S : IsSubgroup K H)
    (mul : ∀ a b, neg (K.mul a b) = (neg a ^^ neg b)) :
    (∃ value : B → Int, Covariant ρ H neg value ∧ value L.one ≠ 0) ↔
      ∀ k, ρ.Kernel H k → neg k = false := by
  classical
  constructor
  · rintro ⟨value, cov, ne⟩ k hk
    exact Bool.eq_false_iff.mpr fun odd => ne (vanishes_of_odd_kernel hk odd cov _)
  · intro even
    obtain ⟨χ, hχ⟩ := (sign_descends_iff S mul).mpr even
    refine ⟨fun b => if ρ.Image H b then signed (χ b) 1 else 0, ?_, ?_⟩
    · intro g hg b
      have sub := ρ.image_subgroup S
      have iff : ρ.Image H (L.mul (ρ.map g) b) ↔ ρ.Image H b := by
        constructor
        · intro hb
          have h := sub.mul (sub.inv ⟨g, hg, rfl⟩) hb
          rwa [← L.mul_assoc, L.inv_mul, L.one_mul] at h
        · exact sub.mul ⟨g, hg, rfl⟩
      by_cases hb : ρ.Image H b
      · have product : χ (L.mul (ρ.map g) b) = (neg g ^^ χ b) := by
          obtain ⟨h, hh, rfl⟩ := hb
          rw [← ρ.map_mul, ← hχ _ (S.mul hg hh), mul, ← hχ h hh]
        simp only [iff.mpr hb, hb, ite_true, product, signed]
        cases neg g <;> cases χ b <;> rfl
      · simp only [mt iff.mp hb, hb, ite_false, signed]
        cases neg g <;> rfl
    · have root : ρ.Image H L.one := ⟨_, S.one, ρ.map_one⟩
      simp only [root, ite_true, signed]
      cases χ L.one <;> decide

end Canon.Open
