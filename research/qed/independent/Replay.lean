import Std

/-! Division-free residue evaluation from three integer polynomials.
    The input consists of the common scales, those polynomials and a
    seed checked by convolution. All subsequent rows are computed here. -/
set_option autoImplicit false
namespace Independent.Replay

abbrev Row := List Int

/-- Coefficient n of the Cauchy product, with zero padding. -/
def coeff : Row → Row → Nat → Int
  | [], _, _ => 0
  | x :: _, b, 0 => x * b.getD 0 0
  | x :: xs, b, n+1 => x * b.getD (n+1) 0 + coeff xs b n

theorem coeff_congr (u v : Row) (n : Nat)
    (eq : ∀ i ≤ n, u.getD i 0 = v.getD i 0) (a : Row) :
    coeff a u n = coeff a v n := by
  induction n generalizing a with
  | zero =>
    cases a with
    | nil => rfl
    | cons x xs => rw [coeff, coeff, eq 0 (Nat.le_refl _)]
  | succ n ih =>
    cases a with
    | nil => rfl
    | cons x xs =>
      rw [coeff, coeff, eq _ (Nat.le_refl _), ih (fun i hi => eq i (by omega))]

/-- At every finite precision the convolution determines a unique seed. -/
theorem seed_unique (a : Int) (ha : a ≠ 0) (as u v : Row) (N : Nat)
    (eq : ∀ i < N, coeff (a::as) u i = coeff (a::as) v i) :
    ∀ i < N, u.getD i 0 = v.getD i 0 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro h
    apply Int.eq_of_mul_eq_mul_left ha
    have e := eq i h
    cases i with
    | zero => exact e
    | succ i =>
      have t := coeff_congr u v i (fun j hj => ih j (by omega) (by omega)) as
      rw [coeff, coeff, t] at e
      omega

structure Seed where
  scale : Int
  common : Int
  odd : Row
  first : Row

def valid (s : Seed) (size : Nat) : Bool :=
  decide (0 < s.scale) && decide (0 < s.common) &&
  s.odd.length == size && s.first.length == size &&
  (List.range size).all (fun i =>
    (2*(i:Int)+1) * s.odd.getD i 0 == s.common &&
    coeff s.odd s.first i == s.scale*s.common)

theorem valid_coefficients (s : Seed) (size : Nat) (ok : valid s size = true)
    (i : Nat) (hi : i < size) :
    (2*(i:Int)+1)*s.odd.getD i 0 = s.common ∧
    coeff s.odd s.first i = s.scale*s.common := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at ok
  exact ok.2 i hi

def advanceFrom (q m prev : Int) : Row → Row
  | [] => []
  | x :: xs => (q-2*m)*(x-prev) :: advanceFrom q (m+1) x xs

def advance (q : Nat) (xs : Row) : Row := advanceFrom q 0 0 xs

theorem advance_length (q m prev : Int) (xs : Row) :
    (advanceFrom q m prev xs).length = xs.length := by
  induction xs generalizing m prev with
  | nil => rfl
  | cons x xs ih => simp only [advanceFrom, List.length_cons, ih]

theorem advance_entry (q m prev : Int) (xs : Row) (i : Nat) (hi : i < xs.length) :
    (advanceFrom q m prev xs).getD i 0 =
      (q-2*(m+i))*(xs.getD i 0-(prev::xs).getD i 0) := by
  induction xs generalizing m prev i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [advanceFrom]
    | succ i =>
      rw [advanceFrom, List.getD_cons_succ, ih _ _ i (by simpa using hi),
          List.getD_cons_succ, List.getD_cons_succ]
      grind

structure Ranks where
  scale : Int
  rank0 : Row
  rank1 : Row
  rank2 : Row

def complete (p : Ranks) (size : Nat) : Bool :=
  decide (0 < p.scale) && p.rank0.length == size &&
    p.rank1.length == size && p.rank2.length == size

/-- A row of V(0) is an exact fraction. The pair count n starts at 2.
    The starting residue row y is Y_(2n-2). -/
structure Entry where
  num : Int
  den : Int

def numerator (p : Ranks) (n : Nat) (y : Row) : Int :=
  let middle := advance (2*n-2) y
  let last := advance (2*n-1) middle
  coeff p.rank0 last (n+2) + 2*coeff p.rank1 middle (n+2) +
    4*coeff p.rank2 y (n+2)

def nextPair (n : Nat) (y : Row) : Row :=
  advance (2*n-1) (advance (2*n-2) y)

def walk (p : Ranks) (scale : Int) : Nat → Row → List Entry → Bool
  | _, _, [] => true
  | n, y, e::es =>
    decide (0 < e.den) &&
    e.den*numerator p n y == e.num*scale*p.scale*2^(2*n-1) &&
    walk p scale (n+1) (nextPair n y) es

def skip : Nat → Row → Nat → Row
  | _, y, 0 => y
  | n, y, i+1 => skip (n+1) (nextPair n y) i

theorem walk_sound (p : Ranks) (scale : Int) (n : Nat) (y : Row)
    (es : List Entry) (ok : walk p scale n y es = true)
    (e : Entry) (i : Nat) (he : es[i]? = some e) :
    0 < e.den ∧ e.den*numerator p (n+i) (skip n y i) =
      e.num*scale*p.scale*2^(2*(n+i)-1) := by
  induction es generalizing n y i with
  | nil => simp at he
  | cons b es ih =>
    simp only [walk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at he
      subst b
      exact ok.1
    | succ i =>
      rw [skip, show n+i.succ = n+1+i by omega]
      exact ih _ _ ok.2 i he

def check (p : Ranks) (s : Seed) (limit : Nat) (es : List Entry) : Bool :=
  decide (2 ≤ limit) && es.length == limit-1 &&
    valid s (limit+3) && complete p (limit+3) &&
    walk p s.scale 2 (advance 1 s.first) es

/-- The precision and the number of listed outputs are checked before
    projecting a particular coefficient. Truncating the claim fails. -/
theorem sound (p : Ranks) (s : Seed) (N : Nat) (es : List Entry)
    (ok : check p s N es = true) :
    es.length = N-1 ∧ valid s (N+3) = true ∧ complete p (N+3) = true ∧
    ∀ e i, es[i]? = some e →
      0 < e.den ∧ e.den*numerator p (2+i) (skip 2 (advance 1 s.first) i) =
        e.num*s.scale*p.scale*2^(2*(2+i)-1) := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at ok
  exact ⟨ok.1.1.1.2, ok.1.1.2, ok.1.2, walk_sound p s.scale 2 _ es ok.2⟩

end Independent.Replay
