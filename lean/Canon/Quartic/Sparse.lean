import Canon.Quartic.Reduction

/-! Exact sparse rational sums and witnesses in the direct sum of graphs. -/
namespace Canon.Quartic.Sparse

variable {α : Type} [DecidableEq α]

/-- A list is an association store. Reading a missing key gives zero. -/
abbrev Store (ι : Type) := List (ι × Rat)

def get (p : α) : Store α → Rat
  | [] => 0
  | (q,x)::xs => if p = q then x else get p xs

def remove (p : α) (xs : Store α) := xs.filter fun v => decide (v.1 ≠ p)

def put (p : α) (x : Rat) (xs : Store α) :=
  if x = 0 then remove p xs else (p,x) :: remove p xs

theorem remove_spec (p q : α) (xs : Store α) :
    get q (remove p xs) = if q = p then 0 else get q xs := by
  induction xs with
  | nil => simp [get, remove]
  | cons v xs ih =>
    obtain ⟨k,y⟩ := v
    by_cases h : k = p <;> simp [get, remove, h] at ih ⊢ <;> grind

theorem put_spec (p q : α) (x : Rat) (xs : Store α) :
    get q (put p x xs) = if q = p then x else get q xs := by
  unfold put
  split <;> simp [get, remove_spec] <;> grind

/-- Each contribution is added once. This specification also handles
repeated coordinates in the input, including exact cancellation. -/
def addScaled (a : Rat) (xs : Store α) : Store α → Store α
  | [] => xs
  | (p,y)::ys =>
    let zs := addScaled a xs ys
    put p (get p zs + a*y) zs

def accumulated (q : α) : Store α → Rat
  | [] => 0
  | (p,y)::ys => (if q = p then y else 0) + accumulated q ys

theorem add_scaled (a : Rat) (xs ys : Store α) (q : α) :
    get q (addScaled a xs ys) = get q xs + a * accumulated q ys := by
  induction ys with
  | nil => simp [addScaled, accumulated, Rat.add_zero]
  | cons v ys ih =>
    obtain ⟨p,y⟩ := v
    simp only [addScaled, accumulated, put_spec]
    by_cases h : q = p <;> simp [h] at * <;> grind

theorem absent {q : α} {xs : Store α} (h : q ∉ xs.map Prod.fst) : get q xs = 0 := by
  induction xs with
  | nil => rfl
  | cons v xs ih => simp [get] at *; grind

def separate (xs ys : Store α) : Option α :=
  (xs.map Prod.fst ++ ys.map Prod.fst).find? fun p => decide (get p xs ≠ get p ys)

theorem identity {xs ys : Store α} :
    separate xs ys = none ↔ ∀ q, get q xs = get q ys := by
  simp only [separate, List.find?_eq_none, List.mem_append, Bool.not_eq_true,
    decide_eq_false_iff_not, Classical.not_not]
  constructor
  · intro h q
    by_cases hq : q ∈ xs.map Prod.fst ∨ q ∈ ys.map Prod.fst
    · exact h q hq
    · rw [absent (fun hx => hq (.inl hx)), absent (fun hy => hq (.inr hy))]
  · exact fun h q _ => h q

theorem witness {xs ys : Store α} {q : α} (h : separate xs ys = some q) :
    get q xs ≠ get q ys := by
  exact of_decide_eq_true (List.find?_eq_some_iff_append.mp h).1

/-- A presentation of each graph by frequency generators and labels. -/
structure Blocks (ι : Type) where
  moves : ι → List Move
  width : ι → Nat
  table : ι → Table
  ok : ∀ i, check (moves i) (width i) (table i)

section DirectSum
omit [DecidableEq α]

def Equivalent (b : Blocks α) (xs ys : α → Sum) :=
  ∀ i f, Respects (b.moves i) (b.width i) f → eval f (xs i) = eval f (ys i)

def readCoord (z : K) (second : Bool) : Rat := if second then z.b else z.a

/-- Probes on one graph suffice to distinguish global expressions. -/
theorem direct_sum (b : Blocks α) (xs ys : α → Sum)
    (hx : ∀ i, Bounded (b.width i) (xs i)) (hy : ∀ i, Bounded (b.width i) (ys i)) :
    Equivalent b xs ys ↔
      ∀ i r, r < b.width i → Free (b.moves i) (b.width i) (b.table i) r →
        ∀ bit, readCoord (coefficient (b.table i) r (xs i)) bit =
          readCoord (coefficient (b.table i) r (ys i)) bit := by
  constructor
  · intro h i r lt free bit
    rw [(reduction_exact (b.ok i) (hx i) (hy i)).mp (h i) r lt free]
  · intro h i
    apply (reduction_exact (b.ok i) (hx i) (hy i)).mpr
    intro r lt free
    exact K.ext (h i r lt free false) (h i r lt free true)

/-- One rational coordinate suffices in place of both components on
a self-conjugate free orbit. -/
theorem self_coordinate (η : Phase) (x y : K)
    (hx : x = unit η * x.bar) (hy : y = unit η * y.bar) :
    coordinate η x = coordinate η y ↔ x = y := by
  constructor
  · intro h
    exact ((descent η x).1.mp hx).trans (by rw [h, ← (descent η y).1.mp hy])
  · exact congrArg _
end DirectSum

/-- Cross-cancelled product, with nonzero denominators. -/
theorem product (a b c d u v : Rat) (hb : b ≠ 0) (hd : d ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    (a*u)/(b*v) * ((c*v)/(d*u)) = (a*c)/(b*d) := by
  have f := Rat.div_mul_cancel (a := a*u) (show b*v ≠ 0 by grind)
  have g := Rat.div_mul_cancel (a := c*v) (show d*u ≠ 0 by grind)
  have h := Rat.div_mul_cancel (a := a*c) (show b*d ≠ 0 by grind)
  grind

/-- Common-divisor addition before cancelling a factor of the numerator. -/
theorem addition (a c x y g : Rat) (hx : x ≠ 0) (hy : y ≠ 0) (hg : g ≠ 0) :
    a/(x*g) + c/(y*g) = (a*y+c*x)/(x*y*g) := by
  have f := Rat.div_mul_cancel (a := a) (show x*g ≠ 0 by grind)
  have h := Rat.div_mul_cancel (a := c) (show y*g ≠ 0 by grind)
  have k := Rat.div_mul_cancel (a := a*y+c*x) (show x*y*g ≠ 0 by grind)
  grind

end Canon.Quartic.Sparse
