import Canon.QuarticCounts.Series

/-!
# Eliminating one cycle length at a time

A polynomial records the exponents of the cycle lengths that remain, starting
at the current length. `raise` multiplies by the exponential of a term.
`integrate` replaces a power of the current length by its number of fixed
matchings, the Gaussian moment. Group the terms by their least cycle length.
Then every length can be integrated as soon as its own terms are included.
-/

namespace Canon.QuarticCounts

/-! ## Moments -/

/-- Matchings fixed by a permutation with `m` cycles of length `j`. This is the
`m`-th moment of a Gaussian with variance `j` and mean one or zero for `j` even
or odd. -/
def moment (j : Nat) : Nat → Nat
  | 0 => 1
  | 1 => if j % 2 = 0 then 1 else 0
  | m + 2 => (if j % 2 = 0 then moment j (m + 1) else 0) + (m + 1) * j * moment j m

private theorem joins_absent {j : Nat} {c : List Nat} (h : j ∉ c) (f : List Nat → Int) :
    joins j c f = 0 := by
  induction c generalizing f with
  | nil => rfl
  | cons d c ih =>
    have ne : d ≠ j := fun e => h (by rw [e]; exact List.mem_cons_self ..)
    rw [joins, ih (fun k => h (List.mem_cons_of_mem _ k)), ite_eq_right ne]
    rfl

private theorem joins_replicate {j : Nat} {c : List Nat} (h : j ∉ c) (m : Nat) :
    ∀ f : List Nat → Int, joins j (List.replicate m j ++ c) f =
      m * j * f (List.replicate (m - 1) j ++ c) := by
  induction m with
  | zero => intro f; simp [joins_absent h]
  | succ m ih =>
    intro f
    rw [List.replicate_succ, List.cons_append, joins, ite_eq_left rfl, ih, Nat.add_sub_cancel]
    match m with
    | 0 => simp
    | m + 1 =>
      rw [Nat.add_sub_cancel, List.replicate_succ, List.cons_append]
      push_cast
      grind

/-- Cycles of one length contribute an independent factor. -/
theorem count_replicate {j : Nat} (pos : 0 < j) {c : List Nat} (h : j ∉ c) :
    ∀ m, count (List.replicate m j ++ c) = moment j m * count c
  | 0 => by simp [moment]
  | 1 => by
    rw [List.replicate_succ, List.cons_append, count_cons pos, joins_replicate h, moment]
    simp only [List.replicate_zero, List.nil_append]
    split <;> simp
  | m + 2 => by
    rw [List.replicate_succ, List.cons_append, count_cons pos, joins_replicate h,
      Nat.add_sub_cancel, count_replicate pos h (m + 1), count_replicate pos h m, moment]
    push_cast
    split <;> grind

/-- A function of the cycles to which each length contributes its moments. -/
def Factors (F : List Nat → Rat) : Prop :=
  ∀ {j : Nat} {c : List Nat}, 0 < j → j ∉ c → ∀ m,
    F (List.replicate m j ++ c) = (moment j m : Nat) * F c

theorem matched_factors : Factors matched := fun pos h m => by
  rw [matched, count_replicate pos h, Rat.intCast_mul]
  rfl

/-- Integrate a length that occurs in none of the remaining terms. -/
theorem expand_replicate {F : List Nat → Rat} (hF : Symmetric F) (hM : Factors F) {j : Nat}
    (pos : 0 < j) : ∀ (ts : List Term), (∀ t ∈ ts, j ∉ t.cycles) →
    ∀ (n : Nat) {c : List Nat}, j ∉ c → ∀ m,
      expand F ts n (List.replicate m j ++ c) = (moment j m : Nat) * expand F ts n c
  | [], _, n, c, h, m => by
    simp only [expand]
    split
    · exact hM pos h m
    · exact (Rat.mul_zero _).symm
  | t :: ts, free, n, c, h, m => by
    have ht := free t (List.mem_cons_self ..)
    simp only [expand]
    rw [← sum_mul]
    refine sum_congr fun k _ => ?_
    split
    · have p : (t.copies k ++ (List.replicate m j ++ c)).Perm
          (List.replicate m j ++ (t.copies k ++ c)) := by
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.perm_append_comm.append_right c
      have absent : j ∉ t.copies k ++ c := by
        rw [List.mem_append]
        rintro (h' | h')
        · obtain ⟨l, hl, hj⟩ := List.mem_flatten.mp h'
          exact ht ((List.mem_replicate.mp hl).2 ▸ hj)
        · exact h h'
      rw [expand_perm hF ts _ p, expand_replicate hF hM pos ts
        (fun s hs => free s (List.mem_cons_of_mem _ hs)) _ absent]
      grind
    · exact (Rat.mul_zero _).symm

/-- The order of the terms does not affect the coefficients. -/
theorem expand_terms_perm {F : List Nat → Rat} (hF : Symmetric F) {ts us : List Term}
    (p : ts.Perm us) (pos : ∀ t ∈ us, 0 < t.degree) (n : Nat) (c : List Nat) :
    expand F ts n c = expand F us n c := by
  have pos' : ∀ t ∈ ts, 0 < t.degree := fun t ht => pos t (p.mem_iff.mp ht)
  refine expand_unique hF us pos (expand F ts) n (fun c => ?_) (fun k _ c => ?_) n (Nat.le_refl n) c
  · exact (expand_unique hF ts pos' (fun _ => F) 0 (fun _ => rfl) (fun k hk c => by
      obtain rfl : k = 0 := by omega
      rw [derivative, sum_eq_zero fun t ht => ite_eq_right (by have := pos' t ht; omega)]
      exact Rat.zero_mul _) 0 (Nat.le_refl 0) c).symm
  · rw [expand_derivative hF ts pos']
    exact sum_perm (p.map _)

/-! ## Polynomials -/

/-- A monomial with the exponents of successive cycle lengths, a degree in
`z` and a coefficient. -/
structure Entry where
  exponents : List Nat
  degree : Nat
  coefficient : Rat

abbrev Poly := List Entry

/-- The cycles named by exponents of the lengths `j`, `j + 1` and so on. -/
def spell (j : Nat) : List Nat → List Nat
  | [] => []
  | a :: e => List.replicate a j ++ spell (j + 1) e

/-- The coefficient of `z^n` after including the remaining terms. -/
def value (F : List Nat → Rat) (j : Nat) (ts : List Term) (n : Nat) (S : Poly) : Rat :=
  (S.map fun x => if x.degree ≤ n then
    x.coefficient * expand F ts (n - x.degree) (spell j x.exponents) else 0).sum

/-- Add exponents. -/
def plus : List Nat → List Nat → List Nat
  | [], f => f
  | a :: e, [] => a :: e
  | a :: e, b :: f => (a + b) :: plus e f

theorem spell_plus (j : Nat) (e f : List Nat) :
    (spell j (plus e f)).Perm (spell j e ++ spell j f) := by
  induction e generalizing j f with
  | nil => exact .refl _
  | cons a e ih =>
    cases f with
    | nil => simp [plus, spell]
    | cons b f =>
      simp only [plus, spell, ← List.replicate_append_replicate, List.append_assoc]
      refine List.Perm.append_left _ (((ih (j + 1) f).append_left _).trans ?_)
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right _

/-- Lexicographic order on exponents and then the degree. -/
def order : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: e, b :: f => if a = b then order e f else if a < b then .lt else .gt

theorem order_eq {e f : List Nat} (h : order e f = .eq) : e = f := by
  induction e generalizing f with
  | nil => cases f <;> simp_all [order]
  | cons a e ih =>
    cases f with
    | nil => simp [order] at h
    | cons b f =>
      simp only [order] at h
      split at h
      · next eq => rw [eq, ih h]
      · split at h <;> cases h

/-- Combine an entry and a tail, given as a function that adds the tail. -/
def place (x : Entry) (add : Poly → Poly) : Poly → Poly
  | [] => x :: add []
  | y :: T => match order (x.degree :: x.exponents) (y.degree :: y.exponents) with
    | .eq => ⟨x.exponents, x.degree, x.coefficient + y.coefficient⟩ :: add T
    | .lt => x :: add (y :: T)
    | .gt => y :: place x add T

/-- Add polynomials. Equal monomials combine when both arguments are sorted. -/
def merge : Poly → Poly → Poly
  | [] => id
  | x :: S => place x (merge S)

section Value

variable {F : List Nat → Rat} {j n : Nat} {ts : List Term}

private theorem value_cons (x : Entry) (S : Poly) : value F j ts n (x :: S) =
    (if x.degree ≤ n then
      x.coefficient * expand F ts (n - x.degree) (spell j x.exponents) else 0) +
        value F j ts n S := by
  simp only [value, List.map_cons, List.sum_cons]

theorem value_append (S T : Poly) :
    value F j ts n (S ++ T) = value F j ts n S + value F j ts n T := by
  induction S with
  | nil => simp [value, Rat.zero_add]
  | cons x S ih => rw [List.cons_append, value_cons, value_cons, ih, Rat.add_assoc]

theorem value_merge (S T : Poly) :
    value F j ts n (merge S T) = value F j ts n S + value F j ts n T := by
  induction S generalizing T with
  | nil => simp [merge, value, Rat.zero_add]
  | cons x S ih =>
    rw [merge]
    induction T with
    | nil => rw [place, value_cons, ih, value_cons, Rat.add_assoc]
    | cons y T ihT =>
      rw [place]
      split
      · next h =>
        obtain ⟨hd, he⟩ := List.cons.inj (order_eq h)
        rw [value_cons, value_cons, value_cons, ih]
        simp only [hd, he]
        split <;> grind
      · rw [value_cons, ih, value_cons (S := S), Rat.add_assoc]
      · rw [value_cons, ihT, value_cons (S := T)]
        grind

end Value

/-! ## Multiplying by an exponential -/

/-- Multiply every entry by one further copy of a term, the `m`-th. Drop
entries whose degree exceeds `top`. -/
def scale (top : Nat) (t : Term) (e : List Nat) (m : Nat) (S : Poly) : Poly :=
  S.filterMap fun x => if x.degree + t.degree ≤ top then
    some ⟨plus e x.exponents, x.degree + t.degree, x.coefficient * (t.weight / (m : Nat))⟩
  else none

/-- Add the terms of the exponential series from the `m`-th on. -/
def raise (top : Nat) (t : Term) (e : List Nat) : Nat → Nat → Poly → Poly
  | 0, _, S => S
  | _, _, [] => []
  | k + 1, m, x :: S =>
    merge (x :: S) (raise top t e k (m + 1) (scale top t e (m + 1) (x :: S)))

section Raise

variable {F : List Nat → Rat} {j n top : Nat} {ts : List Term} {t : Term} {e : List Nat}

/-- The value after multiplying by `i` more copies of a term. -/
private def shifted (F : List Nat → Rat) (j : Nat) (ts : List Term) (n : Nat) (t : Term) (i : Nat)
    (S : Poly) : Rat :=
  (S.map fun x => if x.degree + i * t.degree ≤ n then x.coefficient *
    expand F ts (n - (x.degree + i * t.degree)) (t.copies i ++ spell j x.exponents) else 0).sum

private theorem shifted_scale (hF : Symmetric F) (he : (spell j e).Perm t.cycles) (le : n ≤ top)
    (m i : Nat) (S : Poly) : shifted F j ts n t i (scale top t e m S) =
      t.weight / (m : Nat) * shifted F j ts n t (i + 1) S := by
  induction S with
  | nil => exact (Rat.mul_zero _).symm
  | cons x S ih =>
    have deg : x.degree + (i + 1) * t.degree = x.degree + t.degree + i * t.degree := by
      rw [Nat.succ_mul]; omega
    have tail : shifted F j ts n t (i + 1) (x :: S) =
        (if x.degree + (i + 1) * t.degree ≤ n then x.coefficient *
          expand F ts (n - (x.degree + (i + 1) * t.degree))
            (t.copies (i + 1) ++ spell j x.exponents) else 0) + shifted F j ts n t (i + 1) S := by
      simp only [shifted, List.map_cons, List.sum_cons]
    rw [tail, Rat.mul_add, ← ih]
    simp only [scale, List.filterMap_cons]
    by_cases h : x.degree + t.degree ≤ top
    · simp only [h, ite_true, shifted, List.map_cons, List.sum_cons]
      congr 1
      rw [deg]
      split
      · have p : (t.copies i ++ spell j (plus e x.exponents)).Perm
            (t.copies (i + 1) ++ spell j x.exponents) := by
          rw [Term.copies, Term.copies, List.replicate_succ, List.flatten_cons]
          refine ((spell_plus j e _).append_left _).trans ?_
          rw [← List.append_assoc]
          exact (List.perm_append_comm.trans (he.append_right _)).append_right _
        rw [expand_perm hF ts _ p]
        grind
      · exact (Rat.mul_zero _).symm
    · simp only [h, ite_false]
      rw [ite_eq_right (by omega), Rat.mul_zero, Rat.zero_add]

/-- The coefficient of `i` further copies after `m` copies. -/
private def further (w : Rat) (m : Nat) : Nat → Rat
  | 0 => 1
  | i + 1 => w / (m + 1 : Nat) * further w (m + 1) i

private theorem factorial_ne (m : Nat) : ((CycleSymmetry.factorial m : Nat) : Rat) ≠ 0 := by
  have : 0 < CycleSymmetry.factorial m := by
    induction m with
    | zero => exact Nat.one_pos
    | succ m ih => exact Nat.mul_pos (Nat.succ_pos m) ih
  exact_mod_cast Nat.ne_of_gt this

private theorem further_factorial (w : Rat) (i : Nat) : ∀ m : Nat,
    further w m i * (CycleSymmetry.factorial (m + i) : Nat) =
      w ^ i * (CycleSymmetry.factorial m : Nat) := by
  induction i with
  | zero => intro m; simp [further]
  | succ i ih =>
    intro m
    have h := ih (m + 1)
    have ne : ((m + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    rw [show m + 1 + i = m + (i + 1) by omega,
      show CycleSymmetry.factorial (m + 1) = (m + 1) * CycleSymmetry.factorial m from rfl,
      Rat.natCast_mul] at h
    rw [further, Rat.mul_assoc, h, Rat.pow_succ]
    grind

private theorem further_zero (i : Nat) : further t.weight 0 i = t.coefficient i := by
  have h := further_factorial t.weight i 0
  rw [Nat.zero_add, show CycleSymmetry.factorial 0 = 1 from rfl] at h
  have := factorial_ne i
  rw [Term.coefficient]
  grind

private theorem value_raise_sum (hF : Symmetric F) (he : (spell j e).Perm t.cycles)
    (le : n ≤ top) (k : Nat) : ∀ (m : Nat) (S : Poly),
    value F j ts n (raise top t e k m S) =
      ((List.range (k + 1)).map fun i => further t.weight m i * shifted F j ts n t i S).sum := by
  have here (S : Poly) : shifted F j ts n t 0 S = value F j ts n S := by
    simp only [shifted, value, Nat.zero_mul, Nat.add_zero]
    rfl
  induction k with
  | zero => intro m S; simp [raise, here, further, Rat.add_zero, Rat.one_mul]
  | succ k ih =>
    intro m S
    cases S with
    | nil =>
      refine (sum_eq_zero fun i _ => ?_).symm
      exact Rat.mul_zero _
    | cons x S =>
      rw [raise, value_merge, ih, sum_range_succ (k + 1), here, further, Rat.one_mul]
      congr 1
      refine sum_congr fun i _ => ?_
      rw [shifted_scale hF he le, further]
      grind

/-- Including one exponential removes one term from those that remain. -/
theorem value_raise (hF : Symmetric F) (he : (spell j e).Perm t.cycles) (pos : 0 < t.degree)
    (le : n ≤ top) (S : Poly) :
    value F j ts n (raise top t e top 0 S) = value F j (t :: ts) n S := by
  rw [value_raise_sum hF he le]
  simp only [shifted, ← sum_mul]
  rw [sum_comm, value]
  refine sum_congr fun x _ => ?_
  split
  · next h =>
    rw [expand, ← sum_mul, sum_range (n := n - x.degree + 1) (by omega) _ fun i hi => ?_]
    · refine sum_congr fun i _ => ?_
      rw [further_zero]
      by_cases k : i * t.degree ≤ n - x.degree
      · rw [ite_eq_left (by omega), ite_eq_left k,
          show n - (x.degree + i * t.degree) = n - x.degree - i * t.degree by omega]
        grind
      · rw [ite_eq_right (by omega), ite_eq_right k, Rat.mul_zero, Rat.mul_zero]
    · have : i ≤ i * t.degree := Nat.le_mul_of_pos_right i pos
      rw [ite_eq_right (by omega), Rat.mul_zero]
  · next h =>
    exact sum_eq_zero fun i _ => by rw [ite_eq_right (by omega), Rat.mul_zero]

end Raise

/-! ## Integrating the current length -/

/-- Replace the power of the current length by its moment. -/
def absorb (j : Nat) (x : Entry) : Entry :=
  ⟨x.exponents.tail, x.degree, x.coefficient * (moment j (x.exponents.headD 0) : Nat)⟩

/-- Split entries into consecutive runs with equal powers of the current length. -/
def runs : Poly → List Poly
  | [] => []
  | x :: S => match runs S with
    | (y :: T) :: Ss => if x.exponents.headD 0 = y.exponents.headD 0 then (x :: y :: T) :: Ss
      else [x] :: (y :: T) :: Ss
    | Ss => [x] :: Ss

private theorem runs_flatten (S : Poly) : (runs S).flatten = S := by
  induction S with
  | nil => rfl
  | cons x S ih =>
    rw [runs]
    split
    · next h =>
      rw [h] at ih
      split <;> simpa using ih
    · simpa using ih

/-- Integrate the current length. Each run stays sorted without its power. -/
def integrate (j : Nat) (S : Poly) : Poly :=
  ((runs S).map (·.map (absorb j))).foldr merge []

private theorem spell_ge (j : Nat) (e : List Nat) : ∀ i ∈ spell j e, j ≤ i := by
  induction e generalizing j with
  | nil => exact nofun
  | cons a e ih =>
    intro i hi
    rcases List.mem_append.mp hi with h | h
    · exact Nat.le_of_eq (List.mem_replicate.mp h).2.symm
    · exact Nat.le_of_succ_le (ih (j + 1) i h)

theorem value_integrate {F : List Nat → Rat} (hF : Symmetric F) (hM : Factors F) {j : Nat}
    (pos : 0 < j) {ts : List Term} (free : ∀ t ∈ ts, j ∉ t.cycles) (n : Nat) (S : Poly) :
    value F (j + 1) ts n (integrate j S) = value F j ts n S := by
  have each (S : Poly) : value F (j + 1) ts n (S.map (absorb j)) = value F j ts n S := by
    simp only [value, List.map_map]
    refine sum_congr fun x _ => ?_
    simp only [Function.comp, absorb]
    split
    · cases x.exponents with
      | nil =>
        simp only [List.tail_nil, List.headD_nil, spell, moment]
        grind
      | cons a e =>
        simp only [List.tail_cons, List.headD_cons, spell]
        rw [expand_replicate hF hM pos ts free _ fun h =>
          absurd (spell_ge (j + 1) e j h) (by omega)]
        grind
    · next h => exact ite_eq_right h
  have all (Ss : List Poly) : value F (j + 1) ts n ((Ss.map (·.map (absorb j))).foldr merge []) =
      value F j ts n Ss.flatten := by
    induction Ss with
    | nil => rfl
    | cons S Ss ih =>
      rw [List.map_cons, List.foldr_cons, value_merge, ih, each, List.flatten_cons, value_append]
  rw [integrate, all, runs_flatten]

/-! ## The algorithm -/

/-- Whether a term has cycles and all of them are longer than `j`. -/
def Term.waits (t : Term) (j : Nat) : Bool := !t.cycles.isEmpty && t.cycles.all (j < ·)

theorem Term.waits_iff {t : Term} {j : Nat} :
    t.waits j = true ↔ t.cycles ≠ [] ∧ ∀ i ∈ t.cycles, j < i := by
  simp [Term.waits]

/-- The exponents of the lengths from `j` to the greatest length listed. -/
def exponents (j : Nat) (c : List Nat) : List Nat :=
  (List.range (c.foldr max 0 + 1 - j)).map fun i => c.count (j + i)

private theorem count_spell (i : Nat) : ∀ (n j : Nat) (f : Nat → Nat),
    (spell j ((List.range n).map f)).count i = if j ≤ i ∧ i < j + n then f (i - j) else 0
  | 0, j, f => by
    rw [ite_eq_right (by omega)]
    rfl
  | n + 1, j, f => by
    rw [List.range_succ_eq_map, List.map_cons, spell, List.count_append, List.map_map,
      count_spell i n (j + 1), List.count_replicate]
    simp only [beq_iff_eq, Function.comp]
    by_cases h : j = i
    · subst h
      rw [ite_eq_left (c := j = j) rfl, ite_eq_right (c := j + 1 ≤ j ∧ _) (by omega),
        ite_eq_left (c := j ≤ j ∧ _) (by omega), Nat.sub_self]
      rfl
    · rw [ite_eq_right (c := j = i) h, Nat.zero_add]
      by_cases k : j + 1 ≤ i ∧ i < j + 1 + n
      · rw [ite_eq_left k, ite_eq_left (by omega)]
        congr 1
        omega
      · rw [ite_eq_right k, ite_eq_right (by omega)]

private theorem le_max {c : List Nat} : ∀ i ∈ c, i ≤ c.foldr max 0 := by
  induction c with
  | nil => exact nofun
  | cons a c ih =>
    intro i hi
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hi with rfl | h
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih i h) (Nat.le_max_right ..)

theorem spell_exponents {j : Nat} {c : List Nat} (h : ∀ i ∈ c, j ≤ i) :
    (spell j (exponents j c)).Perm c := by
  rw [List.perm_iff_count]
  intro i
  rw [exponents, count_spell]
  split
  · congr 1
    omega
  · next k =>
    refine (List.count_eq_zero.mpr fun hi => k ⟨h i hi, ?_⟩).symm
    have := le_max i hi
    have := h i hi
    omega

/-- Include each term that does not wait for a longer length, then integrate
the current length. Repeat for the given number of lengths. Return the terms
never included together with the polynomial. -/
def eliminate (top : Nat) : Nat → Nat → List Term → Poly → List Term × Poly
  | 0, _, ts, S => (ts, S)
  | k + 1, j, ts, S =>
    eliminate top k (j + 1) (ts.filter (·.waits j)) (integrate j
      ((ts.filter (!·.waits j)).foldr (fun t S => raise top t (exponents j t.cycles) top 0 S) S))

section Eliminate

variable {F : List Nat → Rat}

private theorem value_perm (hF : Symmetric F) {ts us : List Term} (p : ts.Perm us)
    (pos : ∀ t ∈ us, 0 < t.degree) (j n : Nat) (S : Poly) : value F j ts n S = value F j us n S :=
  sum_congr fun x _ => by rw [expand_terms_perm hF p pos]

private theorem value_include (hF : Symmetric F) {j n top : Nat} (le : n ≤ top) (now : List Term) :
    ∀ (later : List Term), (∀ t ∈ now ++ later, 0 < t.degree) →
    (∀ t ∈ now, ∀ i ∈ t.cycles, j ≤ i) → ∀ S : Poly,
    value F j later n (now.foldr (fun t S => raise top t (exponents j t.cycles) top 0 S) S) =
      value F j (now ++ later) n S := by
  induction now with
  | nil => exact fun _ _ _ _ => rfl
  | cons t now ih =>
    intro later pos low S
    have move : (now ++ t :: later).Perm (t :: now ++ later) := List.perm_middle
    rw [List.foldr_cons, value_raise hF (spell_exponents (low t (List.mem_cons_self ..)))
      (pos t (List.mem_cons_self ..)) le, ih _ (fun s hs => pos s (move.mem_iff.mp hs))
      fun s hs => low s (List.mem_cons_of_mem _ hs)]
    exact value_perm hF move pos j n S

/-- Elimination preserves the paired coefficients. -/
theorem value_eliminate (hF : Symmetric F) (hM : Factors F) {n top : Nat} (le : n ≤ top)
    (k : Nat) : ∀ (j : Nat) (ts : List Term) (S : Poly), 0 < j → (∀ t ∈ ts, 0 < t.degree) →
    (∀ t ∈ ts, ∀ i ∈ t.cycles, j ≤ i) →
    value F (j + k) (eliminate top k j ts S).1 n (eliminate top k j ts S).2 = value F j ts n S := by
  induction k with
  | zero => exact fun _ _ _ _ _ _ => rfl
  | succ k ih =>
    intro j ts S hj pos low
    have later {t : Term} (ht : t ∈ ts.filter (·.waits j)) := List.mem_filter.mp ht
    have perm : (ts.filter (!·.waits j) ++ ts.filter (·.waits j)).Perm ts :=
      List.perm_append_comm.trans (List.filter_append_perm ..)
    rw [eliminate, show j + (k + 1) = j + 1 + k by omega, ih _ _ _ (Nat.succ_pos j)
      (fun t ht => pos t (later ht).1) fun t ht => (Term.waits_iff.mp (later ht).2).2,
      value_integrate hF hM hj fun t ht hi =>
        Nat.lt_irrefl j ((Term.waits_iff.mp (later ht).2).2 j hi),
      value_include hF le _ _ (fun t ht => pos t (perm.mem_iff.mp ht))
        fun t ht => low t (List.mem_filter.mp ht).1]
    exact value_perm hF perm pos j n S

/-- After `k` lengths every term left over has longer cycles. -/
private theorem eliminate_left (top k : Nat) : ∀ (j : Nat) (ts : List Term) (S : Poly),
    ∀ t ∈ (eliminate top (k + 1) j ts S).1,
      t ∈ ts ∧ t.cycles ≠ [] ∧ ∀ i ∈ t.cycles, j + k < i := by
  induction k with
  | zero =>
    intro j ts S t ht
    have := List.mem_filter.mp ht
    exact ⟨this.1, Term.waits_iff.mp this.2⟩
  | succ k ih =>
    intro j ts S t ht
    rw [eliminate] at ht
    obtain ⟨h, ne, all⟩ := ih _ _ _ t ht
    exact ⟨(List.mem_filter.mp h).1, ne, fun i hi => by have := all i hi; omega⟩

end Eliminate

/-! ## The result -/

/-- The moments for exponents of the lengths from `j` on. -/
def moments (j : Nat) : List Nat → Nat
  | [] => 1
  | a :: e => moment j a * moments (j + 1) e

private theorem matched_spell (e : List Nat) : ∀ {j : Nat}, 0 < j →
    matched (spell j e) = (moments j e : Nat) := by
  induction e with
  | nil => intro j _; rw [spell, matched, count_nil]; rfl
  | cons a e ih =>
    intro j hj
    rw [spell, matched_factors hj (fun h => absurd (spell_ge (j + 1) e j h) (by omega)),
      ih (Nat.succ_pos j), moments, Rat.natCast_mul]

/-- The averages with zero through `top` vertices, by elimination. -/
def Kind.series (K : Kind) (top : Nat) : List Rat :=
  let result := (eliminate top (4 * top) 1 (K.terms top) [⟨[], 0, 1⟩]).2
  (List.range (top + 1)).map fun n =>
    (result.map fun x => if x.degree = n then
      x.coefficient * ((moments (4 * top + 1) x.exponents : Nat) : Rat) else (0 : Rat)).sum

/-- **Correctness of the elimination.** It computes the average over all
permutations of the vertices and their slots, for every number of vertices up
to `top` and every slot representation whose character is recorded by `K`. -/
theorem series_exact {D : Type} [Listed D] {K : Kind} {R : Representation D} (h : Records K R)
    (slots : ∀ t ∈ K, t.2 ≠ [] ∧ ∀ i ∈ t.2, 0 < i ∧ i ≤ 4) {top n : Nat} (le : n ≤ top) :
    (K.series top)[n]? = some (average R n []) := by
  have term {t : Term} (ht : t ∈ K.terms top) : t.cycles ≠ [] ∧
      ∀ i ∈ t.cycles, 1 ≤ i ∧ i ≤ 4 * top := by
    obtain ⟨k, hk, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    have hk := List.mem_range.mp hk
    refine ⟨by simpa using (slots s hs).1, fun i hi => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
    have := (slots s hs).2 a ha
    refine ⟨Nat.mul_pos (Nat.succ_pos k) this.1, ?_⟩
    rw [Nat.mul_comm 4]
    exact Nat.mul_le_mul hk this.2
  have none_left : (eliminate top (4 * top) 1 (K.terms top) [⟨[], 0, 1⟩]).1 = [] := by
    match top with
    | 0 => rfl
    | top + 1 =>
      refine List.eq_nil_iff_forall_not_mem.mpr fun t ht => ?_
      obtain ⟨mem, ne, all⟩ := eliminate_left (top + 1) (4 * top + 3) 1 _ _ t ht
      obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ ne
      have := all i hi
      have := ((term mem).2 i hi).2
      omega
  have eq := value_eliminate matched_symmetric matched_factors le (4 * top) 1 (K.terms top)
    [⟨[], 0, 1⟩] Nat.one_pos Kind.terms_pos fun t ht i hi => ((term ht).2 i hi).1
  have start : value matched 1 (K.terms top) n [⟨[], 0, 1⟩] = average R n [] := by
    rw [average_expand h le (.refl _)]
    simp [value, spell, Rat.add_zero, Rat.one_mul]
  rw [Kind.series, List.getElem?_map, List.getElem?_range (by omega), Option.map_some, ← start,
    ← eq, none_left, value]
  refine congrArg some (sum_congr fun x _ => ?_)
  rw [Nat.add_comm (4 * top) 1]
  by_cases k : x.degree = n
  · rw [ite_eq_left k, ite_eq_left (by omega), expand, ite_eq_left (by omega),
      matched_spell _ (by omega)]
  · rw [ite_eq_right k]
    split
    · rw [expand, ite_eq_right (by omega), Rat.mul_zero]
    · rfl

end Canon.QuarticCounts
