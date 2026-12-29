import Canon.Covariant.Words

/-!
# Covariant jets and the full commutator

Derivative slots follow the four curvature slots, innermost first.
An internal contraction has its own bound name, written as `none`.
At materialisation this is replaced by a name fresh for the whole word.
-/
namespace Canon.Covariant
open QuarticCheck Lean.Grind

inductive Jet where
  | one (slots : Factor)
  | pair (tensor curvature : List (Option Nat))
  deriving DecidableEq

/-- Product rule on a pair with one bound contraction. Tensor first,
curvature second. A derivative on either factor is appended at the end. -/
def derive (i : Nat) : Jet → List Jet
  | .one t => [.one (t ++ [i])]
  | .pair t u => [.pair (t ++ [some i]) u, .pair t (u ++ [some i])]

def outer : Factor → Jet → List Jet
  | [], t => [t]
  | i :: is, t => (derive i t).flatMap (outer is)

theorem outer_one (ds w : Factor) : outer ds (.one w) = [.one (w ++ ds)] := by
  induction ds generalizing w with
  | nil => simp [outer]
  | cons i ds ih => simp [outer, derive, ih]

theorem outer_length (ds : Factor) (a b : List (Option Nat)) :
    (outer ds (.pair a b)).length = 2 ^ ds.length := by
  induction ds generalizing a b with
  | nil => rfl
  | cons i ds ih => simp [outer, derive, ih, Nat.pow_succ]; omega

/-- The mask representation used by the native generator. The low bit
selects the factor receiving the innermost remaining derivative. -/
def distribute : Factor → Nat → List (Option Nat) → List (Option Nat) → Jet
  | [], _, a, b => .pair a b
  | i :: is, m, a, b =>
    if m % 2 = 0 then distribute is (m / 2) (a ++ [some i]) b
    else distribute is (m / 2) a (b ++ [some i])

theorem outer_masks (ds : Factor) (a b : List (Option Nat)) :
    (outer ds (.pair a b)).Perm
      ((List.range (2 ^ ds.length)).map (fun m => distribute ds m a b)) := by
  have split (n : Nat) : ((List.range n).map (fun i => 2*i) ++
      (List.range n).map (fun i => 2*i+1)).Perm (List.range (n*2)) := by
    induction n with
    | zero => exact .refl _
    | succ n ih =>
      rw [show (n+1)*2 = n*2+1+1 by omega, List.range_succ, List.range_succ, List.range_succ,
        List.map_append, List.map_append, List.map_singleton, List.map_singleton,
        Nat.mul_comm n 2, ← List.append_assoc, List.append_assoc _ [2*n]]
      rw [Nat.mul_comm n 2] at ih
      refine List.Perm.append_right _ (List.Perm.trans (List.perm_append_comm.append_left _) ?_)
      rw [← List.append_assoc]
      exact ih.append_right _
  induction ds generalizing a b with
  | nil => exact .refl _
  | cons i ds ih =>
    rw [List.length_cons, Nat.pow_succ]
    refine List.Perm.trans ?_ ((split _).map _)
    simp only [outer, derive, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_append, List.map_map]
    have even (m : Nat) : 2*m / 2 = m := by omega
    have odd (m : Nat) : (2*m+1) / 2 = m := by omega
    have off (m : Nat) : (2*m+1) % 2 ≠ 0 := by omega
    simp only [Function.comp_def, distribute, Nat.mul_mod_right, ↓reduceIte, even, odd, off]
    exact (ih _ _).append (ih _ _)

/-- Move exactly one slot to the curvature, including a derivative slot
when the marked pair lies outside other derivatives. Repeated names do
not collapse the list of slot positions. -/
def ricci (w : Factor) (c d : Nat) : List Jet :=
  (List.finRange w.length).map fun i =>
    .pair ((w.map some).set i.val none) [some c,some d,some w[i],none]

def tail (w : Factor) (c d : Nat) (ds : Factor) : List Jet :=
  (ricci w c d).flatMap (outer ds)

theorem tail_length (w : Factor) (c d : Nat) (ds : Factor) :
    (tail w c d ds).length = w.length * 2 ^ ds.length := by
  have len (xs : List (Fin w.length)) :
      ((xs.map (fun i => Jet.pair ((w.map some).set i.val none)
        [some c,some d,some w[i],none])).flatMap (outer ds)).length = xs.length * 2 ^ ds.length := by
    induction xs with
    | nil => simp
    | cons i is ih =>
      rw [List.map_cons, List.flatMap_cons, List.length_append, outer_length, ih,
        List.length_cons, Nat.succ_mul, Nat.add_comm]
  simpa only [tail, ricci, List.length_finRange] using len (List.finRange w.length)

/-- Primitive tensor identities and closure under differentiation.
The commutator sign is for covariant indices and c then d in slot order.
The differential identity can act on either curvature pair. -/
inductive Law : List Jet → List Jet → Prop
  | cyclic (a b c d : Nat) : Law [.one [a,b,c,d],.one [a,c,d,b],.one [a,d,b,c]] []
  | second (a b c d e : Nat) :
      Law [.one [a,b,c,d,e],.one [a,b,d,e,c],.one [a,b,e,c,d]] []
  | first (a b c d e : Nat) :
      Law [.one [a,b,c,d,e],.one [b,e,c,d,a],.one [e,a,c,d,b]] []
  | commute (w : Factor) (h : 4 ≤ w.length) (c d : Nat) :
      Law (.one (w ++ [c,d]) :: ricci w c d) [.one (w ++ [d,c])]
  | derivative (i : Nat) {a b} : Law a b → Law (a.flatMap (derive i)) (b.flatMap (derive i))

theorem Law.iterate {x y : List Jet} (h : Law x y) (ds : Factor) :
    Law (x.flatMap (outer ds)) (y.flatMap (outer ds)) := by
  induction ds generalizing x y with
  | nil => simpa [outer] using h
  | cons i ds ih =>
    simpa only [List.flatMap_assoc, outer] using ih (h.derivative i)

/-- The marked source really yields the differentiated identity, with
the complete product-rule tail and both highest-order terms. -/
theorem commutator (w : Factor) (hw : 4 ≤ w.length) (c d : Nat) (ds : Factor) :
    Law (.one (w ++ c :: d :: ds) :: tail w c d ds) [.one (w ++ d :: c :: ds)] := by
  simpa [outer_one, tail] using (Law.commute w hw c d).iterate ds

/-- A model in an additive tensor algebra. The derivative acts on
tensors, including contraction. No choice of coordinates or assertion
about derivatives of individual scalar components is needed. -/
structure Calculus (V : Type) [CommRing V] where
  value : Jet → V
  derivative : Nat → V → V
  zero : ∀ i, derivative i 0 = 0
  add : ∀ i a b, derivative i (a+b) = derivative i a + derivative i b
  one : ∀ i t, derivative i (value (.one t)) = value (.one (t ++ [i]))
  leibniz : ∀ i a b, derivative i (value (.pair a b)) =
    value (.pair (a ++ [some i]) b) + value (.pair a (b ++ [some i]))
  cyclic : ∀ a b c d, value (.one [a,b,c,d]) + value (.one [a,c,d,b]) + value (.one [a,d,b,c]) = 0
  second : ∀ a b c d e, value (.one [a,b,c,d,e]) + value (.one [a,b,d,e,c]) +
    value (.one [a,b,e,c,d]) = 0
  first : ∀ a b c d e, value (.one [a,b,c,d,e]) + value (.one [b,e,c,d,a]) +
    value (.one [e,a,c,d,b]) = 0
  commute : ∀ w : Factor, 4 ≤ w.length → ∀ c d, value (.one (w ++ [c,d])) +
    lsum (ricci w c d) value = value (.one (w ++ [d,c]))

variable {V : Type} [CommRing V] (C : Calculus V)

theorem Calculus.distribute_sum (i : Nat) (x : List Jet) :
    lsum (x.flatMap (derive i)) C.value = C.derivative i (lsum x C.value) := by
  induction x with
  | nil => exact (C.zero i).symm
  | cons t x ih =>
    rw [List.flatMap_cons, lsum_append, ih, lsum_cons, C.add]
    cases t with
    | one => simp only [derive, lsum_cons, lsum_nil, C.one]; grind
    | pair => simp only [derive, lsum_cons, lsum_nil, C.leibniz]; grind

theorem Law.sound {x y : List Jet} (h : Law x y) :
    lsum x C.value = lsum y C.value := by
  induction h with
  | cyclic a b c d => have := C.cyclic a b c d; simp only [lsum_cons, lsum_nil]; grind
  | second a b c d e => have := C.second a b c d e; simp only [lsum_cons, lsum_nil]; grind
  | first a b c d e => have := C.first a b c d e; simp only [lsum_cons, lsum_nil]; grind
  | commute w hw c d => rw [lsum_cons, C.commute w hw, lsum_cons, lsum_nil]; grind
  | derivative _ _ ih => rw [C.distribute_sum, C.distribute_sum, ih]

end Canon.Covariant
