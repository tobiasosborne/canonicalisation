import Canon.QuarticCounts.Recurrence

/-!
# Exponentials of vertex cycles

A term `z^degree * weight * p` contributes the cycles of `p` with a power of
`z` equal to the number of vertices it uses. `expand` lists the coefficients of
the product of exponentials of the terms, paired with a function of the cycles.
It is determined by its logarithmic derivative. This identifies `average` with
a sum over the multiplicities of vertex cycles, in any order of the terms.
-/

namespace Canon.QuarticCounts

/-! ## Finite sums of rationals -/

section Sums

variable {ι κ : Type}

private theorem sum_append (xs ys : List Rat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp [Rat.zero_add]
  | cons x xs ih => simp only [List.cons_append, List.sum_cons, ih, Rat.add_assoc]

theorem sum_add (l : List ι) (f g : ι → Rat) :
    (l.map fun i => f i + g i).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp [Rat.add_zero]
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; grind

theorem sum_mul (l : List ι) (a : Rat) (f : ι → Rat) :
    (l.map fun i => a * f i).sum = a * (l.map f).sum := by
  induction l with
  | nil => simp [Rat.mul_zero]
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, Rat.mul_add]

theorem sum_zero (l : List ι) : (l.map fun _ => (0 : Rat)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, Rat.add_zero]

theorem sum_congr {l : List ι} {f g : ι → Rat} (h : ∀ i ∈ l, f i = g i) :
    (l.map f).sum = (l.map g).sum := congrArg List.sum (List.map_congr_left h)

theorem sum_eq_zero {l : List ι} {f : ι → Rat} (h : ∀ i ∈ l, f i = 0) : (l.map f).sum = 0 :=
  (sum_congr h).trans (sum_zero l)

theorem sum_comm (l : List ι) (k : List κ) (f : ι → κ → Rat) :
    (l.map fun i => (k.map fun j => f i j).sum).sum =
      (k.map fun j => (l.map fun i => f i j).sum).sum := by
  induction l with
  | nil => simp [sum_zero]
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, sum_add]

theorem sum_flatMap (l : List ι) (g : ι → List κ) (f : κ → Rat) :
    ((l.flatMap g).map f).sum = (l.map fun i => ((g i).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.flatMap_cons, List.map_append, sum_append, ih, List.map_cons,
      List.sum_cons]

theorem sum_perm {xs ys : List Rat} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; grind
  | trans _ _ a b => exact a.trans b

/-- Extending a range past the support leaves a sum unchanged. -/
theorem sum_range {n k : Nat} (h : n ≤ k) (f : Nat → Rat) (zero : ∀ i, n ≤ i → f i = 0) :
    ((List.range k).map f).sum = ((List.range n).map f).sum := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.range_add, List.map_append, sum_append, List.map_map,
    sum_eq_zero (f := f ∘ (n + ·)) fun i _ => zero _ (Nat.le_add_right ..), Rat.add_zero]

theorem sum_range_succ (n : Nat) (f : Nat → Rat) :
    ((List.range (n + 1)).map f).sum = f 0 + ((List.range n).map fun i => f (i + 1)).sum := by
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  rfl

end Sums

/-! ## Terms and their exponentials -/

/-- A family of vertex cycles with its slot cycles and its weight. -/
structure Term where
  degree : Nat
  weight : Rat
  cycles : List Nat

/-- The coefficient of the `m`-th power in the exponential of a term. -/
def Term.coefficient (t : Term) (m : Nat) : Rat :=
  t.weight ^ m / (CycleSymmetry.factorial m : Nat)

/-- The slot cycles of `m` copies of a term. -/
def Term.copies (t : Term) (m : Nat) : List Nat := (List.replicate m t.cycles).flatten

/-- The coefficient of `z^n` in the product of the exponentials of the terms.
Pair the collected cycles, together with `c`, with the function `F`. -/
def expand (F : List Nat → Rat) : List Term → Nat → List Nat → Rat
  | [], n, c => if n = 0 then F c else 0
  | t :: ts, n, c => ((List.range (n + 1)).map fun m =>
      if m * t.degree ≤ n then
        t.coefficient m * expand F ts (n - m * t.degree) (t.copies m ++ c)
      else 0).sum

/-- A function of the cycles that ignores their order. -/
def Symmetric (F : List Nat → Rat) : Prop := ∀ {c d : List Nat}, c.Perm d → F c = F d

theorem expand_perm {F : List Nat → Rat} (hF : Symmetric F) (ts : List Term) (n : Nat) :
    Symmetric (expand F ts n) := by
  induction ts generalizing n with
  | nil => intro c d p; simp only [expand, hF p]
  | cons t ts ih =>
    intro c d p
    simp only [expand]
    refine sum_congr fun m _ => ?_
    rw [ih _ (p.append_left _)]

theorem Term.coefficient_zero (t : Term) : t.coefficient 0 = 1 := by
  rw [Term.coefficient, Rat.pow_zero]
  exact (by decide +kernel : (1 : Rat) / ((1 : Nat) : Rat) = 1)

theorem Term.coefficient_succ (t : Term) (m : Nat) :
    ((m + 1 : Nat) : Rat) * t.coefficient (m + 1) = t.weight * t.coefficient m := by
  have pos : ∀ m, 0 < CycleSymmetry.factorial m := fun m => by
    induction m with
    | zero => exact Nat.one_pos
    | succ m ih => exact Nat.mul_pos (Nat.succ_pos m) ih
  have h1 : ((CycleSymmetry.factorial m : Nat) : Rat) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (pos m)
  have h2 : ((m + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [Term.coefficient, Term.coefficient, CycleSymmetry.factorial, Rat.natCast_mul, Rat.pow_succ]
  grind

/-- The sum of the derivatives with respect to each term. -/
def derivative (ts : List Term) (A : Nat → List Nat → Rat) (n : Nat) (c : List Nat) : Rat :=
  (ts.map fun t => if t.degree ≤ n then
    t.degree * t.weight * A (n - t.degree) (t.cycles ++ c) else 0).sum

/-- Differentiating the product removes one term at a time. -/
theorem expand_derivative {F : List Nat → Rat} (hF : Symmetric F) (ts : List Term)
    (pos : ∀ t ∈ ts, 0 < t.degree) (n : Nat) (c : List Nat) :
    (n : Rat) * expand F ts n c = derivative ts (expand F ts) n c := by
  induction ts generalizing n c with
  | nil =>
    simp only [expand, derivative, List.map_nil, List.sum_nil]
    split
    · next h => subst h; exact Rat.zero_mul _
    · exact Rat.mul_zero _
  | cons t ts ih =>
    have hr := pos t (List.mem_cons_self ..)
    have ih := ih fun s hs => pos s (List.mem_cons_of_mem _ hs)
    -- Split the degree between the first exponential and the others.
    have split : (n : Rat) * expand F (t :: ts) n c =
        ((List.range (n + 1)).map fun m => if m * t.degree ≤ n then
          (m * t.degree : Nat) * t.coefficient m *
            expand F ts (n - m * t.degree) (t.copies m ++ c) else 0).sum +
        ((List.range (n + 1)).map fun m => if m * t.degree ≤ n then
          t.coefficient m * ((n - m * t.degree : Nat) *
            expand F ts (n - m * t.degree) (t.copies m ++ c)) else 0).sum := by
      rw [expand, ← sum_mul, ← sum_add]
      refine sum_congr fun m _ => ?_
      split
      · next h =>
        have : (n : Rat) = (m * t.degree : Nat) + (n - m * t.degree : Nat) := by
          rw [← Rat.natCast_add, Nat.add_sub_cancel' h]
        rw [this]
        grind
      · grind
    have first : ((List.range (n + 1)).map fun m => if m * t.degree ≤ n then
          (m * t.degree : Nat) * t.coefficient m *
            expand F ts (n - m * t.degree) (t.copies m ++ c) else 0).sum =
        if t.degree ≤ n then
          t.degree * t.weight * expand F (t :: ts) (n - t.degree) (t.cycles ++ c) else 0 := by
      rw [sum_range_succ]
      have zero : (if 0 * t.degree ≤ n then ((0 * t.degree : Nat) : Rat) * t.coefficient 0 *
          expand F ts (n - 0 * t.degree) (t.copies 0 ++ c) else 0) = 0 := by
        rw [ite_eq_left (by omega), Nat.zero_mul]
        show (0 : Rat) * _ * _ = 0
        grind
      rw [zero, Rat.zero_add]
      split
      · next h =>
        rw [expand, ← sum_mul, sum_range (n := n - t.degree + 1) (by omega) _ fun i hi => ?_]
        · refine sum_congr fun m _ => ?_
          have e : (m + 1) * t.degree = m * t.degree + t.degree := Nat.succ_mul ..
          by_cases k : m * t.degree ≤ n - t.degree
          · rw [ite_eq_left (by omega), ite_eq_left k,
              show n - (m + 1) * t.degree = n - t.degree - m * t.degree by omega]
            have p : (t.copies (m + 1) ++ c).Perm (t.copies m ++ (t.cycles ++ c)) := by
              rw [Term.copies, List.replicate_succ, List.flatten_cons, ← List.append_assoc]
              exact List.perm_append_comm.append_right c
            rw [expand_perm hF ts _ p, Rat.natCast_mul]
            have := t.coefficient_succ m
            grind
          · rw [ite_eq_right (by omega), ite_eq_right k, Rat.mul_zero]
        · have : i ≤ i * t.degree := Nat.le_mul_of_pos_right i hr
          have : (i + 1) * t.degree = i * t.degree + t.degree := Nat.succ_mul ..
          rw [ite_eq_right (by omega)]
      · next h =>
        refine sum_eq_zero fun m _ => ite_eq_right ?_
        have : (m + 1) * t.degree = m * t.degree + t.degree := Nat.succ_mul ..
        omega
    have rest : ((List.range (n + 1)).map fun m => if m * t.degree ≤ n then
          t.coefficient m * ((n - m * t.degree : Nat) *
            expand F ts (n - m * t.degree) (t.copies m ++ c)) else 0).sum =
        derivative ts (expand F (t :: ts)) n c := by
      have expandEach (m : Nat) : (if m * t.degree ≤ n then
          t.coefficient m * ((n - m * t.degree : Nat) *
            expand F ts (n - m * t.degree) (t.copies m ++ c)) else 0) =
          (ts.map fun s => if m * t.degree + s.degree ≤ n then
            t.coefficient m * (s.degree * s.weight *
              expand F ts (n - m * t.degree - s.degree) (s.cycles ++ (t.copies m ++ c)))
            else 0).sum := by
        split
        · next h =>
          rw [ih, derivative, ← sum_mul]
          refine sum_congr fun s _ => ?_
          by_cases k : s.degree ≤ n - m * t.degree
          · rw [ite_eq_left k, ite_eq_left (by omega)]
          · rw [ite_eq_right k, ite_eq_right (by omega), Rat.mul_zero]
        · next h =>
          exact (sum_eq_zero fun s _ => ite_eq_right (by omega)).symm
      simp only [expandEach]
      rw [sum_comm, derivative]
      refine sum_congr fun s _ => ?_
      split
      · next h =>
        rw [expand, ← sum_mul, sum_range (n := n - s.degree + 1) (by omega) _ fun i hi => ?_]
        · refine sum_congr fun m _ => ?_
          by_cases k : m * t.degree ≤ n - s.degree
          · have p : (s.cycles ++ (t.copies m ++ c)).Perm (t.copies m ++ (s.cycles ++ c)) := by
              rw [← List.append_assoc, ← List.append_assoc]
              exact List.perm_append_comm.append_right c
            rw [ite_eq_left (by omega), ite_eq_left k, expand_perm hF ts _ p,
              show n - m * t.degree - s.degree = n - s.degree - m * t.degree by omega]
            grind
          · rw [ite_eq_right (by omega), ite_eq_right k, Rat.mul_zero]
        · have : i ≤ i * t.degree := Nat.le_mul_of_pos_right i hr
          rw [ite_eq_right (by omega)]
      · next h =>
        exact sum_eq_zero fun m _ => ite_eq_right (by omega)
    rw [split, first, rest]
    simp only [derivative, List.map_cons, List.sum_cons]

/-- The derivative determines a series up to any chosen degree. -/
theorem expand_unique {F : List Nat → Rat} (hF : Symmetric F) (ts : List Term)
    (pos : ∀ t ∈ ts, 0 < t.degree) (A : Nat → List Nat → Rat) (top : Nat)
    (zero : ∀ c, A 0 c = F c)
    (step : ∀ n, n ≤ top → ∀ c, (n : Rat) * A n c = derivative ts A n c) :
    ∀ n, n ≤ top → ∀ c, A n c = expand F ts n c := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro le c
    by_cases hn : n = 0
    · subst hn
      rw [zero]
      clear step ih zero le
      induction ts generalizing c with
      | nil => rfl
      | cons t ts ih =>
        have := ih (fun s hs => pos s (List.mem_cons_of_mem _ hs)) c
        simp only [expand, Nat.zero_add, List.range_one, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Nat.zero_mul, Nat.le_refl, ite_true, Nat.sub_self]
        rw [show t.copies 0 ++ c = c from rfl, ← this,
          t.coefficient_zero, Rat.one_mul, Rat.add_zero]
    · have ne : (n : Rat) ≠ 0 := by exact_mod_cast hn
      have same : derivative ts A n c = derivative ts (expand F ts) n c := by
        refine sum_congr fun t ht => ?_
        split
        · next h =>
          have := pos t ht
          rw [ih _ (by omega) (by omega)]
        · rfl
      have := (step n le c).trans (same.trans (expand_derivative hF ts pos n c).symm)
      grind

/-! ## Averages as class sums -/

/-- The slot cycles contributed by closed paths of up to `top` vertices. -/
def Kind.terms (K : Kind) (top : Nat) : List Term :=
  (List.range top).flatMap fun k =>
    K.map fun t => ⟨k + 1, (t.1 : Rat) / (24 * (k + 1 : Nat)), t.2.map ((k + 1) * ·)⟩

theorem Kind.terms_pos {K : Kind} {top : Nat} : ∀ t ∈ K.terms top, 0 < t.degree := by
  intro t ht
  obtain ⟨k, _, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht
  exact Nat.succ_pos k

private def swapFirst (a b : Nat) (c : List Nat) :
    Conjugacy (rot (a :: b :: c)) (rot (b :: a :: c)) :=
  (Conjugacy.assoc (turn 1) (turn 1) (rot c)).symm.trans
    (((Conjugacy.comm (turn (a := a) 1) (turn (a := b) 1)).sum (.refl _)).trans
      (Conjugacy.assoc _ _ _))

theorem count_perm {c d : List Nat} (p : c.Perm d) : count c = count d := by
  have : Nonempty (Conjugacy (rot c) (rot d)) := by
    induction p with
    | nil => exact ⟨.refl _⟩
    | cons a _ ih => exact ih.elim fun e => ⟨(Conjugacy.refl (turn (a := a) 1)).sum e⟩
    | swap a b c => exact ⟨swapFirst b a c⟩
    | trans _ _ e f => exact e.elim fun e => f.elim fun f => ⟨e.trans f⟩
  exact this.elim fun e => e.card_fixed

/-- The matching count as a rational function of the cycles. -/
noncomputable def matched (c : List Nat) : Rat := count c

theorem matched_symmetric : Symmetric matched := fun p =>
  congrArg (Int.cast (R := Rat)) (count_perm p)

/-- The average is a sum over multiplicities of vertex cycles, with the terms
listed in any order. -/
theorem average_expand {D : Type} [Listed D] {K : Kind} {R : Representation D} (h : Records K R)
    {top n : Nat} (le : n ≤ top) {ts : List Term} (p : ts.Perm (K.terms top)) (c : List Nat) :
    average R n c = expand matched ts n c := by
  refine expand_unique matched_symmetric ts (fun t ht => Kind.terms_pos t (p.mem_iff.mp ht))
    (average R) top (average_zero R) (fun n le c => ?_) n le c
  rw [average_step h, derivative, sum_perm (p.map _), Kind.terms, sum_flatMap,
    sum_range le _ fun k hk => ?_]
  · refine sum_congr fun k hk => ?_
    have hk := List.mem_range.mp hk
    rw [closing, List.map_map]
    refine sum_congr fun t _ => ?_
    have ne : ((k + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    simp only [Function.comp]
    rw [ite_eq_left (by omega), show n - 1 - k = n - (k + 1) by omega]
    grind
  · rw [List.map_map]
    exact sum_eq_zero fun t _ => ite_eq_right (by show ¬ k + 1 ≤ n; omega)

end Canon.QuarticCounts
