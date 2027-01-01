import Std

/-! Exact algebra for the three-loop self-dual field kernels.
    All polynomial and series identities are pointwise over ℚ. -/
set_option autoImplicit false
namespace Series

structure Vec where
  x : Rat
  y : Rat
  z : Rat

structure Mat where
  a : Vec
  b : Vec
  c : Vec

def Vec.shift (a v : Vec) (t : Rat) : Vec :=
  ⟨a.x + t*v.x, a.y + t*v.y, a.z + t*v.z⟩

/-- Add t u vᵀ. This also covers the nonsymmetric source for a marked pair. -/
def update (M : Mat) (u v : Vec) (t : Rat) : Mat :=
  ⟨M.a.shift v (t*u.x), M.b.shift v (t*u.y), M.c.shift v (t*u.z)⟩

def det (M : Mat) : Rat :=
  M.a.x*(M.b.y*M.c.z-M.b.z*M.c.y)
  + M.a.y*(M.b.z*M.c.x-M.b.x*M.c.z)
  + M.a.z*(M.b.x*M.c.y-M.b.y*M.c.x)

/-- vᵀ adj(M) u. -/
def marked (M : Mat) (u v : Vec) : Rat :=
  u.x * det ⟨v, M.b, M.c⟩ + u.y * det ⟨M.a, v, M.c⟩ + u.z * det ⟨M.a, M.b, v⟩

set_option maxHeartbeats 800000 in
theorem det_affine (M : Mat) (u v : Vec) (t : Rat) :
    det (update M u v t) = det M + t * marked M u v := by
  simp only [marked, det, update, Vec.shift]
  grind

/-- The two endpoint weights drop out *before* extracting any series. -/
theorem marked_drop_left (M : Mat) (u v w : Vec) (t : Rat) :
    marked (update M u w t) u v = marked M u v := by
  simp only [marked, det, update, Vec.shift]
  grind

theorem marked_drop_right (M : Mat) (u v w : Vec) (t : Rat) :
    marked (update M w v t) u v = marked M u v := by
  simp only [marked, det, update, Vec.shift]
  grind

theorem endpoints_absent (M : Mat) (u v : Vec) (s t : Rat) :
    marked (update (update M u u s) v v t) u v = marked M u v := by
  rw [marked_drop_right, marked_drop_left]

/-- Root 3. The two oriented edges not touching it supply the phase. -/
def physical (a b c d e f h : Rat) : Mat :=
  ⟨⟨a, b-h, c⟩, ⟨b+h, d, e-h⟩, ⟨c, e+h, f⟩⟩

theorem phase_square (a b c d e f h : Rat) :
    det (physical a b c d e f h) =
    det (physical a b c d e f 0) + h*h*(a + 2*c + f) := by
  simp only [physical, det]
  grind

abbrev Jet := Nat → Rat

def sumBelow (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => sumBelow f n + f n

theorem sumBelow_congr (f g : Nat → Rat) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    sumBelow f n = sumBelow g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumBelow, sumBelow, ih (fun i hi => h i (by omega)), h n (by omega)]

def lower (q y : Jet) (n : Nat) := sumBelow (fun i => y i * q (n-i)) n

def productAt (q y : Jet) (n : Nat) := lower q y n + y n * q 0

def readAt (xs : List Rat) (i : Nat) := xs[i]?.getD 0

/-- Compute through index n-1, in ascending degree. -/
def divide (p q : Jet) : Nat → List Rat
  | 0 => []
  | n+1 =>
    let xs := divide p q n
    xs ++ [(p n - lower q (readAt xs) n) / q 0]

theorem divide_length (p q : Jet) (n : Nat) : (divide p q n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [divide, ih]

theorem lower_congr (q y z : Jet) (n : Nat) (h : ∀ i, i < n → y i = z i) :
    lower q y n = lower q z n :=
  sumBelow_congr _ _ _ (fun i hi => by rw [h i hi])

theorem divide_correct (p q : Jet) (hq : q 0 ≠ 0) (n : Nat) :
    ∀ i, i < n → productAt q (readAt (divide p q n)) i = p i := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro i hi
    have old : ∀ j, j < n → readAt (divide p q (n+1)) j = readAt (divide p q n) j := by
      intro j hj
      simp only [divide, readAt, List.getElem?_append_left (show j < (divide p q n).length by
        rwa [divide_length])]
    unfold productAt
    rw [lower_congr q _ (readAt (divide p q n)) i (fun j hj => old j (by omega))]
    by_cases h : i < n
    · rw [old i h]
      exact ih i h
    · have eq : i = n := by omega
      subst i
      have last : readAt (divide p q (n+1)) n =
          (p n - lower q (readAt (divide p q n)) n) / q 0 := by
        unfold readAt
        rw [divide, List.getElem?_append_right (by simp [divide_length])]
        simp [divide_length]
        rfl
      rw [last, Rat.div_mul_cancel hq]
      grind

theorem product_unique (p q y z : Jet) (hq : q 0 ≠ 0) (n : Nat)
    (hy : ∀ i, i < n → productAt q y i = p i)
    (hz : ∀ i, i < n → productAt q z i = p i) :
    ∀ i, i < n → y i = z i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have h := (hy i hi).trans (hz i hi).symm
    unfold productAt at h
    rw [lower_congr q y z i (fun j hj => ih j hj (by omega))] at h
    have eq : (y i - z i) * q 0 = 0 := by grind
    have diff := (Rat.mul_eq_zero.mp eq).resolve_right hq
    grind

def replay (p q : Jet) (n : Nat) (xs : List Rat) : Bool :=
  decide (q 0 ≠ 0) && decide (xs.length = n) &&
  (List.range n).all fun i => decide (productAt q (readAt xs) i = p i)

theorem replay_exact (p q : Jet) (n : Nat) (xs : List Rat) :
    replay p q n xs = true ↔ q 0 ≠ 0 ∧ xs = divide p q n := by
  simp only [replay, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨hq, len⟩, hp⟩
    refine ⟨hq, ?_⟩
    have eq := product_unique p q _ _ hq n hp (divide_correct p q hq n)
    apply List.ext_getElem
    · rw [len, divide_length]
    · intro i hx hy
      have e := eq i (by omega)
      simpa only [readAt, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy,
        Option.getD_some] using e
  · rintro ⟨hq, rfl⟩
    exact ⟨⟨hq, divide_length ..⟩, divide_correct p q hq n⟩

example : replay (fun _ => 1) (fun n => if n < 2 then 1 else 0) 4 [1,0,1,0] =
    true := by decide +kernel
example : replay (fun _ => 1) (fun n => if n < 2 then 1 else 0) 4 [1,0,1,1] =
    false := by decide +kernel

end Series
