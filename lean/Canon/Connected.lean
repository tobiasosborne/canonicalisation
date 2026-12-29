import Std

/-!
# Recover connected counts from all counts

A list of positive weights gives one degree for each distinct connected basis
element. A monomial is a vector of natural exponents. The executable inverse
works on a prefix of total counts. It never needs the list of weights, or the
exponents, and works even when the number of generators is enormous.
-/

namespace Canon.Connected

abbrev Seq := Nat → Nat

/-! ## Multisets of connected components -/

def weight : List Nat → List Nat → Nat
  | w :: ws, e :: es => w * e + weight ws es
  | _, _ => 0

def Positive (ws : List Nat) : Prop := ∀ w ∈ ws, 0 < w

private def bump : List Nat → List Nat
  | [] => []
  | e :: es => (e + 1) :: es

/-- Each position labels a distinct generator, even if degrees coincide. -/
def monomials : List Nat → Nat → List (List Nat)
  | [], n => if n = 0 then [[]] else []
  | w :: ws, n =>
    let skip := (monomials ws n).map (0 :: ·)
    if 0 < w ∧ w ≤ n then
      skip ++ (monomials (w :: ws) (n - w)).map bump
    else skip
termination_by ws n => ws.length + n
decreasing_by all_goals simp <;> omega

variable {ws : List Nat} {n w : Nat}

theorem mem_monomials (pos : Positive ws) (es : List Nat) :
    es ∈ monomials ws n ↔ es.length = ws.length ∧ weight ws es = n := by
  induction ws, n using monomials.induct generalizing es with
  | case1 => cases es <;> simp [monomials, weight]
  | case2 n hn => cases es <;> simp [monomials, weight, hn, Ne.symm hn]
  | case3 w ws n hw skip take =>
    have tail : Positive ws := (List.forall_mem_cons.mp pos).2
    rw [monomials, ite_eq_left hw, List.mem_append, List.mem_map, List.mem_map]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · simpa [weight] using (skip tail t).mp ht
      · obtain ⟨len, eq⟩ := (take pos t).mp ht
        cases t with
        | nil => simp at len
        | cons e es =>
          simp only [bump, List.length_cons, weight,
            Nat.mul_succ] at *
          omega
    · rintro ⟨len, eq⟩
      cases es with
      | nil => simp at len
      | cons e es =>
        simp only [List.length_cons, weight] at len eq
        cases e with
        | zero => exact .inl ⟨es, (skip tail es).mpr ⟨by omega, by simpa using eq⟩, rfl⟩
        | succ e =>
          apply Or.inr
          refine ⟨e :: es, (take pos _).mpr ⟨len, ?_⟩, rfl⟩
          rw [Nat.mul_succ] at eq
          simp only [weight]
          omega
  | case4 w ws n hw skip =>
    obtain ⟨pw, tail⟩ := List.forall_mem_cons.mp pos
    rw [monomials, ite_eq_right hw, List.mem_map]
    constructor
    · rintro ⟨t, ht, rfl⟩
      simpa [weight] using (skip tail t).mp ht
    · rintro ⟨len, eq⟩
      cases es with
      | nil => simp at len
      | cons e es =>
        simp only [List.length_cons, weight] at len eq
        cases e with
        | zero => exact ⟨es, (skip tail es).mpr ⟨by omega, by simpa using eq⟩, rfl⟩
        | succ e => rw [Nat.mul_succ] at eq; omega

private theorem map_inj {xs : List (List Nat)} {f : List Nat → List Nat}
    (inj : Function.Injective f) (h : xs.Nodup) : (xs.map f).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact List.Pairwise.imp (fun ne eq => ne (inj eq)) h

theorem monomials_nodup (ws : List Nat) (n : Nat) : (monomials ws n).Nodup := by
  have zero : Function.Injective (fun es : List Nat => 0 :: es) :=
    fun _ _ h => (List.cons.inj h).2
  have inc : Function.Injective bump := by
    intro x y e
    cases x <;> cases y <;> simp_all [bump]
  induction ws, n using monomials.induct with
  | case1 => simp [monomials]
  | case2 n hn => simp [monomials, hn]
  | case3 w ws n hw skip take =>
    rw [monomials, ite_eq_left hw]
    refine List.nodup_append.mpr ⟨map_inj zero skip, map_inj inc take, ?_⟩
    intro a ha b hb
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
    cases v <;> simp [bump]
  | case4 w ws n hw skip =>
    rw [monomials, ite_eq_right hw]
    exact map_inj zero skip

/-- Count by enumeration, used only to state the meaning of the inverse. -/
def totals (ws : List Nat) : Seq := fun n => (monomials ws n).length

def shift (w : Nat) (a : Seq) : Seq := fun n => if w ≤ n then a (n - w) else 0

theorem totals_cons (hw : 0 < w) (ws : List Nat) (n : Nat) :
    totals (w :: ws) n = totals ws n + shift w (totals (w :: ws)) n := by
  unfold totals shift
  rw [monomials]
  by_cases h : w ≤ n <;> simp [h, hw]

theorem totals_zero (ws : List Nat) : totals ws 0 = 1 := by
  induction ws with
  | nil => simp [totals, monomials]
  | cons w ws ih =>
    unfold totals at *
    rw [monomials, ite_eq_right (by omega), List.length_map]
    exact ih

/-! ## Finite power series over the natural numbers -/

private theorem sum_congr {l : List Nat} {f g : Seq} (h : ∀ i ∈ l, f i = g i) :
    (l.map f).sum = (l.map g).sum := congrArg List.sum (List.map_congr_left h)

private theorem sum_add (l : List Nat) (f g : Seq) :
    (l.map fun k => f k + g k).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_zero {l : List Nat} {f : Seq} (h : ∀ i ∈ l, f i = 0) :
    (l.map f).sum = 0 := by
  rw [sum_congr h]
  clear h
  induction l <;> simp_all

private theorem truncate {a b : Nat} (le : a ≤ b) (f : Seq)
    (h : ∀ i, a ≤ i → i < b → f i = 0) :
    ((List.range b).map f).sum = ((List.range a).map f).sum := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [List.range_add, List.map_append, List.sum_append, List.map_map]
  have z : ((List.range c).map (f ∘ (a + ·))).sum = 0 := by
    apply sum_zero
    intro i hi
    apply h _ (Nat.le_add_right ..)
    exact Nat.add_lt_add_left (List.mem_range.mp hi) _
  rw [z, Nat.add_zero]

def conv (a b : Seq) : Seq := fun n =>
  ((List.range (n + 1)).map fun k => a k * b (n - k)).sum

private theorem conv_add (a b c : Seq) (n : Nat) :
    conv (fun k => a k + b k) c n = conv a c n + conv b c n := by
  simp only [conv, Nat.add_mul, sum_add]

private theorem conv_add_right (a b c : Seq) (n : Nat) :
    conv a (fun k => b k + c k) n = conv a b n + conv a c n := by
  simp only [conv, Nat.mul_add, sum_add]

private theorem conv_shift_right (a b : Seq) (w n : Nat) :
    conv a (shift w b) n = shift w (conv a b) n := by
  unfold conv shift
  split
  · rw [truncate (a := n - w + 1) (by omega)]
    · apply sum_congr
      intro i hi
      have := List.mem_range.mp hi
      rw [ite_eq_left (by omega), show n - i - w = n - w - i by omega]
    · intro i lo hi
      rw [ite_eq_right (by omega), Nat.mul_zero]
  · apply sum_zero
    intro i _
    rw [ite_eq_right (by omega), Nat.mul_zero]

private theorem conv_shift_left (a b : Seq) (w n : Nat) :
    conv (shift w a) b n = shift w (conv a b) n := by
  unfold conv shift
  split
  · have eq : n + 1 = w + (n - w + 1) := by omega
    rw [eq, List.range_add, List.map_append, List.sum_append, List.map_map]
    have z : ((List.range w).map fun i =>
        (if w ≤ i then a (i - w) else 0) * b (n - i)).sum = 0 := by
      apply sum_zero
      intro i hi
      rw [ite_eq_right (Nat.not_le.mpr (List.mem_range.mp hi)), Nat.zero_mul]
    rw [z, Nat.zero_add]
    apply sum_congr
    intro i _
    simp only [Function.comp_apply, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left,
      Nat.sub_add_eq]
  · apply sum_zero
    intro i hi
    have := List.mem_range.mp hi
    rw [ite_eq_right (by omega), Nat.zero_mul]

/-! ## Logarithmic derivative without division -/

private def spike (w : Nat) : Seq := fun n => if n = 0 then w else 0

private theorem conv_spike (w n : Nat) (a : Seq) : conv (spike w) a n = w * a n := by
  rw [conv, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  have z : ((List.range n).map ((fun k => spike w k * a (n - k)) ∘ Nat.succ)).sum = 0 := by
    apply sum_zero
    intro i _
    simp [spike]
  rw [z]
  simp [spike]

/-- Contribution of one degree-w generator at every positive multiple of w. -/
def multiples (w : Nat) : Seq := fun n => if 0 < n ∧ w ∣ n then w else 0

private theorem multiples_shift (hw : 0 < w) :
    multiples w = shift w (fun k => spike w k + multiples w k) := by
  funext n
  by_cases lt : n < w
  · have no : ¬(0 < n ∧ w ∣ n) := fun h => (Nat.not_le.mpr lt) (Nat.le_of_dvd h.1 h.2)
    simp [multiples, shift, no, (Nat.not_le.mpr lt)]
  have le : w ≤ n := Nat.le_of_not_gt lt
  by_cases e : n = w
  · subst n
    simp [shift, multiples, hw, spike]
  · have hn : 0 < n := by omega
    have hn' : 0 < n - w := by omega
    simp [shift, multiples, spike, le, hn, hn', Nat.ne_of_gt hn',
      Nat.dvd_sub_iff_left le (Nat.dvd_refl w)]

private theorem conv_multiples (hw : 0 < w) (a : Seq) (n : Nat) :
    conv (multiples w) a n =
    shift w (fun k => w * a k + conv (multiples w) a k) n := by
  conv => lhs; rw [multiples_shift hw, conv_shift_left]
  unfold shift
  split
  · simp only [conv_add, conv_spike]
  · rfl

def traces (ws : List Nat) : Seq := fun k => (ws.map fun w => multiples w k).sum

private theorem step (hw : 0 < w) (ws : List Nat) (n : Nat) :
    conv (traces (w :: ws)) (totals (w :: ws)) n =
    conv (traces ws) (totals ws) n +
      shift w (fun k => w * totals (w :: ws) k +
        conv (traces (w :: ws)) (totals (w :: ws)) k) n := by
  have b : traces (w :: ws) = fun k => multiples w k + traces ws k := by
    funext k
    simp [traces]
  have a : conv (traces ws) (totals (w :: ws)) n =
      conv (traces ws) (totals ws) n +
      shift w (conv (traces ws) (totals (w :: ws))) n := by
    conv =>
      lhs
      arg 2
      rw [funext (totals_cons hw ws)]
    rw [conv_add_right, conv_shift_right]
  rw [b, conv_add, conv_multiples hw, a]
  unfold shift
  split
  · simp only [conv_add]; omega
  · omega

/-- The coefficient of degree n of z A'(z) equals that of B(z) A(z). -/
theorem logarithmic_derivative (pos : Positive ws) (n : Nat) :
    n * totals ws n = conv (traces ws) (totals ws) n := by
  induction ws generalizing n with
  | nil =>
    have e : conv (traces []) (totals []) n = 0 := by
      apply sum_zero
      intro i _
      simp [traces]
    rw [e]
    by_cases h : n = 0 <;> simp [h, totals, monomials]
  | cons w ws ih =>
    obtain ⟨hw, tail⟩ := List.forall_mem_cons.mp pos
    induction n using Nat.strongRecOn with
    | ind n lower =>
      rw [step hw, ← ih tail, totals_cons hw ws n, Nat.mul_add]
      unfold shift
      split
      · rename_i h
        dsimp only
        rw [← lower (n - w) (by omega), ← Nat.add_mul, Nat.add_sub_of_le h]
      · simp

/-! ## The triangular system for the inverse -/

/-- The d-th term of the divisor sum at n. The d = 0 term is always zero. -/
private def term (c : Seq) (n d : Nat) : Nat := if d ∣ n then d * c d else 0

def divisorSum (c : Seq) : Seq := fun n => ((List.range (n + 1)).map (term c n)).sum

def smaller (c : Seq) (n : Nat) : Nat := ((List.range (n / 2 + 1)).map (term c n)).sum

def earlier (a b : Seq) (n : Nat) : Nat :=
  ((List.range n).map fun i => b i * a (n - i)).sum

private theorem single (n w : Nat) (f : Seq) :
    ((List.range n).map fun d => if w = d then f d else 0).sum =
      if w < n then f w else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    by_cases h : w = n
    · simp [h]
    · have e : w < n + 1 ↔ w < n := by omega
      simp [h, e]

theorem traces_eq (ws : List Nat) (n : Nat) :
    traces ws n = divisorSum (fun d => ws.count d) n := by
  induction ws with
  | nil =>
    have e : divisorSum (fun d => ([] : List Nat).count d) n = 0 := by
      apply sum_zero
      intro i _
      simp [term]
    rw [e]
    rfl
  | cons w ws ih =>
    have e : term (fun d => (w :: ws).count d) n =
        fun d => (if w = d then (if d ∣ n then d else 0) else 0) +
          term (fun d => ws.count d) n d := by
      funext d
      by_cases hw : w = d <;> by_cases hd : d ∣ n <;>
        simp [term, hw, hd, Nat.mul_add, Nat.add_comm]
    have s : traces (w :: ws) n = multiples w n + traces ws n := rfl
    rw [s, ih]
    unfold divisorSum
    rw [e, sum_add, single]
    congr 1
    by_cases hn : n = 0
    · subst n
      by_cases hw : w = 0 <;> simp [multiples, hw, Nat.lt_one_iff]
    · have pos := Nat.pos_of_ne_zero hn
      by_cases h : w ∣ n
      · have lt := Nat.lt_succ_of_le (Nat.le_of_dvd pos h)
        simp [multiples, h, pos, lt]
      · simp [multiples, h]

private theorem half {d n : Nat} (hd : d ∣ n) (lt : d < n) : d ≤ n / 2 := by
  obtain ⟨k, rfl⟩ := hd
  have two : 2 ≤ k := by
    cases k with
    | zero => simp at lt
    | succ k =>
      cases k with
      | zero => simp at lt
      | succ k => omega
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (Nat.mul_le_mul_left d two)

theorem divisorSum_spec (c : Seq) (hn : 0 < n) :
    divisorSum c n = smaller c n + n * c n := by
  rw [divisorSum, List.range_succ, List.map_append, List.sum_append]
  rw [truncate (a := n / 2 + 1) (by omega)]
  · simp [smaller, term]
  · intro d lo lt
    have nd : ¬d ∣ n := fun hd => by have := half hd lt; omega
    simp [term, nd]

/-- The diagonal coefficient n is positive in every row after the unit. -/
theorem triangular (pos : Positive ws) (hn : 0 < n) :
    n * totals ws n = earlier (totals ws) (traces ws) n +
      (smaller (fun d => ws.count d) n + n * ws.count n) := by
  rw [logarithmic_derivative pos, conv, List.range_succ, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton, Nat.sub_self, totals_zero, Nat.mul_one,
    traces_eq ws n, divisorSum_spec _ hn]
  rfl

/-! ## An executable, checked inverse -/

/-- The intermediate divisor sums and the connected counts, starting at zero. -/
structure Table where
  divisors : Array Nat
  connected : Array Nat
  deriving Repr

def read (xs : Array Nat) : Seq := fun i => xs[i]?.getD 0

def extend (n total before proper : Nat) : Option (Nat × Nat) :=
  let b := n * total - before
  let m := b - proper
  if before ≤ n * total ∧ proper ≤ b ∧ m % n = 0 then some (b, m / n)
  else none

/-- At a positive degree this tests *and solves* the next two equations. -/
theorem extend_iff (hn : 0 < n) (a e p b c : Nat) :
    extend n a e p = some (b, c) ↔ n * a = e + b ∧ b = p + n * c := by
  constructor
  · intro pass
    unfold extend at pass
    dsimp only at pass
    split at pass
    · rename_i h
      have m := Nat.div_add_mod (n * a - e - p) n
      simp only [Option.some.injEq, Prod.mk.injEq] at pass
      rw [← pass.1, ← pass.2]
      omega
    · contradiction
  · rintro ⟨eq, eq'⟩
    unfold extend
    dsimp only
    rw [eq, Nat.add_sub_cancel_left, eq', Nat.add_sub_cancel_left,
      Nat.mul_mod_right, Nat.mul_div_cancel_left _ hn]
    simp

def recover (a : Seq) : Nat → Option Table
  | 0 => if a 0 = 1 then some ⟨#[0], #[0]⟩ else none
  | i + 1 => do
    let t ← recover a i
    let n := i + 1
    let (b, c) ← extend n (a n) (earlier a (read t.divisors) n)
      (smaller (read t.connected) n)
    return ⟨t.divisors.push b, t.connected.push c⟩

private def Equations (a b c : Seq) (i : Nat) : Prop :=
  if i = 0 then a 0 = 1 ∧ b 0 = 0 ∧ c 0 = 0
  else i * a i = earlier a b i + b i ∧ b i = smaller c i + i * c i

private theorem eq_congr {a b c a' b' c' : Seq} {i : Nat}
    (ha : ∀ j ≤ i, a j = a' j) (hb : ∀ j ≤ i, b j = b' j) (hc : ∀ j ≤ i, c j = c' j) :
    Equations a b c i ↔ Equations a' b' c' i := by
  have E : earlier a b i = earlier a' b' i := by
    apply sum_congr
    intro k hk
    have := List.mem_range.mp hk
    rw [ha (i - k) (by omega), hb k (by omega)]
  have S : smaller c i = smaller c' i := by
    apply sum_congr
    intro k hk
    have := List.mem_range.mp hk
    simp only [term, hc k (by omega)]
  unfold Equations
  rw [E, S, ha i (by omega), hb i (by omega), hc i (by omega),
    ha 0 (by omega), hb 0 (by omega), hc 0 (by omega)]

private theorem read_push {xs : Array Nat} {n i : Nat} (s : xs.size = n) (x : Nat) :
    read (xs.push x) i = if i = n then x else read xs i := by
  simp only [read, Array.getElem?_push, s]
  split <;> rfl

private theorem sums_congr {a b b' c c' : Seq} (hn : 0 < n)
    (hb : ∀ i < n, b i = b' i) (hc : ∀ i < n, c i = c' i) :
    earlier a b n = earlier a b' n ∧ smaller c n = smaller c' n := by
  constructor
  · apply sum_congr
    intro i hi
    rw [hb i (List.mem_range.mp hi)]
  · apply sum_congr
    intro i hi
    have := List.mem_range.mp hi
    simp only [term, hc i (by omega)]

private theorem recover_satisfies {a : Seq} {t : Table} (pass : recover a n = some t) :
    t.divisors.size = n + 1 ∧ t.connected.size = n + 1 ∧
    ∀ i ≤ n, Equations a (read t.divisors) (read t.connected) i := by
  induction n generalizing t with
  | zero =>
    rw [recover] at pass
    split at pass
    · rename_i ha
      cases pass
      refine ⟨rfl, rfl, ?_⟩
      intro i hi
      obtain rfl : i = 0 := by omega
      exact ⟨ha, rfl, rfl⟩
    · contradiction
  | succ n ih =>
    rw [recover] at pass
    cases prev : recover a n with
    | none => simp [prev] at pass
    | some u =>
      obtain ⟨sb, sc, eq⟩ := ih prev
      cases add : extend (n + 1) (a (n + 1)) (earlier a (read u.divisors) (n + 1))
          (smaller (read u.connected) (n + 1)) with
      | none => simp [prev, add] at pass
      | some row =>
        obtain ⟨b, c⟩ := row
        simp [prev, add] at pass
        subst t
        refine ⟨by simp [sb], by simp [sc], ?_⟩
        intro i hi
        have eb : ∀ j < n + 1, read (u.divisors.push b) j = read u.divisors j := by
          intro j hj
          rw [read_push sb, ite_eq_right (by omega)]
        have ec : ∀ j < n + 1, read (u.connected.push c) j = read u.connected j := by
          intro j hj
          rw [read_push sc, ite_eq_right (by omega)]
        by_cases e : i = n + 1
        · subst i
          obtain ⟨E, S⟩ := sums_congr (a := a) (Nat.succ_pos n) eb ec
          dsimp only
          rw [Equations, ite_eq_right (Nat.succ_ne_zero _), E, S, read_push sb, read_push sc,
            ite_eq_left rfl, ite_eq_left rfl]
          exact (extend_iff (Nat.succ_pos n) ..).mp add
        · exact (eq_congr (fun _ _ => rfl) (fun j hj => eb j (by omega))
            (fun j hj => ec j (by omega))).mpr (eq i (by omega))

private theorem recover_complete {a b c : Seq} (h : ∀ i ≤ n, Equations a b c i) :
    ∃ t, recover a n = some t ∧ t.divisors.size = n + 1 ∧ t.connected.size = n + 1 ∧
      ∀ i ≤ n, read t.divisors i = b i ∧ read t.connected i = c i := by
  induction n with
  | zero =>
    have e := h 0 (by omega)
    simp only [Equations, ↓reduceIte] at e
    refine ⟨⟨#[0], #[0]⟩, by simp [recover, e.1], rfl, rfl, ?_⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    exact ⟨e.2.1.symm, e.2.2.symm⟩
  | succ n ih =>
    obtain ⟨t, pass, sb, sc, eq⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨E, S⟩ := sums_congr (a := a) (Nat.succ_pos n) (fun j hj => (eq j (by omega)).1)
      (fun j hj => (eq j (by omega)).2)
    have step := h (n + 1) (by omega)
    rw [Equations, ite_eq_right (Nat.succ_ne_zero _)] at step
    have add := (extend_iff (Nat.succ_pos n) ..).mpr step
    refine ⟨⟨t.divisors.push (b (n + 1)), t.connected.push (c (n + 1))⟩,
      by simp [recover, pass, E, S, add], by simp [sb], by simp [sc], ?_⟩
    intro i hi
    dsimp only
    rw [read_push sb, read_push sc]
    split
    · subst i; exact ⟨rfl, rfl⟩
    · exact eq i (by omega)

/-- Turn a finite prefix of counts into a *mathematical* list of weights.
No production checker constructs this list. -/
private def weights (c : Seq) : Nat → List Nat
  | 0 => []
  | i + 1 => List.replicate (c (i + 1)) (i + 1) ++ weights c i

private theorem weights_positive (c : Seq) (n : Nat) : Positive (weights c n) := by
  induction n with
  | zero => simp [Positive, weights]
  | succ n ih =>
    intro d hd
    rw [weights, List.mem_append, List.mem_replicate] at hd
    rcases hd with ⟨_, rfl⟩ | h
    · exact Nat.succ_pos _
    · exact ih d h

private theorem weights_count {c : Seq} (hc : c 0 = 0) (n d : Nat) :
    (weights c n).count d = if d ≤ n then c d else 0 := by
  induction n with
  | zero =>
    by_cases h : d = 0 <;> simp [weights, h, hc]
  | succ n ih =>
    rw [weights, List.count_append, List.count_replicate, ih]
    by_cases h : n + 1 = d
    · subst d; simp [Nat.not_succ_le_self]
    · have e : d ≤ n + 1 ↔ d ≤ n := by omega
      simp [h, e]

private theorem totals_equations (p : Positive ws) (i : Nat) :
    Equations (totals ws) (traces ws) (fun d => ws.count d) i := by
  have cz : ws.count 0 = 0 := List.count_eq_zero.mpr fun h => (Nat.lt_irrefl _) (p _ h)
  rw [Equations]
  split
  · have bz : traces ws 0 = 0 := by
      rw [traces_eq]
      simp [divisorSum, term, List.range_succ]
    exact ⟨totals_zero _, bz, cz⟩
  · rename_i h
    have hi := Nat.pos_of_ne_zero h
    have eq := (traces_eq ws i).trans (divisorSum_spec _ hi)
    exact ⟨by rw [eq]; exact triangular p hi, eq⟩

/-- Coincident connected data force coincident totals and divisor sums. -/
private theorem determined {a b c a' b' c' : Seq}
    (h : ∀ i ≤ n, Equations a b c i) (h' : ∀ i ≤ n, Equations a' b' c' i)
    (hc : ∀ i ≤ n, c i = c' i) :
    ∀ i ≤ n, a i = a' i ∧ b i = b' i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have e := h i hi
    have e' := h' i hi
    unfold Equations at e e'
    by_cases z : i = 0
    · subst i
      simp only [↓reduceIte] at e e'
      omega
    rw [ite_eq_right z] at e e'
    have ip := Nat.pos_of_ne_zero z
    have bEq : b i = b' i := by
      have s : smaller c i = smaller c' i := by
        apply sum_congr
        intro j hj
        have := List.mem_range.mp hj
        simp only [term, hc j (by omega)]
      rw [e.2, e'.2, s, hc i hi]
    have prev : earlier a b i = earlier a' b' i := by
      apply sum_congr
      intro j hj
      have lt := List.mem_range.mp hj
      by_cases jz : j = 0
      · subst j
        have e0 := h 0 (by omega)
        have e0' := h' 0 (by omega)
        simp only [Equations, ↓reduceIte] at e0 e0'
        simp [e0.2.1, e0'.2.1]
      · rw [(ih _ lt (by omega)).2, (ih (i - j) (by omega) (by omega)).1]
    exact ⟨Nat.eq_of_mul_eq_mul_left ip (by rw [e.1, e'.1, bEq, prev]), bEq⟩

/-- Mathematical contract of the verifier. -/
def Realises (a c : Seq) (n : Nat) : Prop :=
  ∃ ws, Positive ws ∧ ∀ i ≤ n, totals ws i = a i ∧ ws.count i = c i

/-- Successful inversion yields the complete multiset interpretation. -/
theorem recover_sound {a : Seq} {t : Table} (pass : recover a n = some t) :
    Realises a (read t.connected) n := by
  obtain ⟨_, _, eq⟩ := recover_satisfies pass
  have z := eq 0 (by omega)
  simp only [Equations, ↓reduceIte] at z
  let ws := weights (read t.connected) n
  have p := weights_positive (read t.connected) n
  have count : ∀ i ≤ n, ws.count i = read t.connected i := by
    intro i hi
    exact (weights_count z.2.2 n i).trans (ite_eq_left hi)
  have same := determined (fun i (_ : i ≤ n) => totals_equations p i) eq count
  exact ⟨ws, p, fun i hi => ⟨(same i hi).1, count i hi⟩⟩

/-- All valid prefixes pass both nonnegativity tests and exact division. -/
theorem recover_realises {a c : Seq} (h : Realises a c n) :
    ∃ t, recover a n = some t ∧ ∀ i ≤ n, read t.connected i = c i := by
  obtain ⟨ws, p, h⟩ := h
  have eq : ∀ i ≤ n, Equations a (traces ws) c i := by
    intro i hi
    exact (eq_congr (fun j hj => (h j (by omega)).1) (fun _ _ => rfl)
      (fun j hj => (h j (by omega)).2)).mp (totals_equations p i)
  obtain ⟨t, pass, _, _, same⟩ := recover_complete eq
  exact ⟨t, pass, fun i hi => (same i hi).2⟩

theorem unique {a c c' : Seq} (h : Realises a c n) (h' : Realises a c' n) :
    ∀ i ≤ n, c i = c' i := by
  obtain ⟨t, ht, eq⟩ := recover_realises h
  obtain ⟨u, hu, eq'⟩ := recover_realises h'
  rw [ht] at hu
  cases hu
  exact fun i hi => (eq i hi).symm.trans (eq' i hi)

def check (a c : Seq) (n : Nat) : Bool :=
  match recover a n with
  | none => false
  | some t => (List.range (n + 1)).all fun i => read t.connected i == c i

theorem check_iff (a c : Seq) (n : Nat) : check a c n = true ↔ Realises a c n := by
  constructor
  · intro pass
    unfold check at pass
    cases h : recover a n with
    | none => simp [h] at pass
    | some t =>
      simp only [h, List.all_eq_true, List.mem_range, beq_iff_eq] at pass
      obtain ⟨ws, p, eq⟩ := recover_sound h
      exact ⟨ws, p, fun i hi => ⟨(eq i hi).1, (eq i hi).2.trans (pass i (by omega))⟩⟩
  · intro h
    obtain ⟨t, ht, eq⟩ := recover_realises h
    simp only [check, ht, List.all_eq_true, List.mem_range, beq_iff_eq]
    exact fun i hi => eq i (by omega)

/-! ## Small certificates for evaluation by the kernel

The auxiliary divisor column lets the kernel check independent rows instead
of reducing nested array updates. The witness is dispensable. Successful
inversion always supplies one, and a bad one cannot prove a wrong answer.
-/

/-- A column of decimal literals, extended by zeros for convenience. -/
def column : List Nat → Seq
  | [] => fun _ => 0
  | x :: xs => fun i => Nat.casesOn (motive := fun _ => Nat) i x (column xs)

private def sumBelow (f : Seq) : Seq :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k s => s + f k)

private theorem sumBelow_eq (f : Seq) (n : Nat) :
    sumBelow f n = ((List.range n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ← ih]
    rfl

private def row (a b c : Seq) (n : Nat) : Bool :=
  if n == 0 then a 0 == 1 && b 0 == 0 && c 0 == 0
  else (n * a n == sumBelow (fun i => b i * a (n - i)) n + b n) &&
    (b n == sumBelow (fun i => if n % i == 0 then i * c i else 0) (n / 2 + 1) + n * c n)

def certificate (a b c : Seq) : Nat → Bool :=
  Nat.rec (motive := fun _ => Bool) (row a b c 0) (fun k v => v && row a b c (k + 1))

private theorem row_iff (a b c : Seq) (n : Nat) :
    row a b c n = true ↔ Equations a b c n := by
  simp only [row, Equations, beq_iff_eq, sumBelow_eq,
    earlier, smaller]
  unfold term
  split <;> simp [and_assoc, Nat.dvd_iff_mod_eq_zero]

private theorem certificate_iff (a b c : Seq) (n : Nat) :
    certificate a b c n = true ↔ ∀ i ≤ n, Equations a b c i := by
  induction n with
  | zero =>
    change row a b c 0 = true ↔ _
    simp [row_iff]
  | succ n ih =>
    change (certificate a b c n && row a b c (n + 1)) = true ↔ _
    rw [Bool.and_eq_true, ih, row_iff]
    constructor
    · rintro ⟨prev, last⟩ i hi
      by_cases e : i = n + 1
      · exact e.symm ▸ last
      · exact prev i (by omega)
    · exact fun h => ⟨fun i hi => h i (by omega), h _ (by omega)⟩

theorem certificate_sound {a b c : Seq} (h : certificate a b c n = true) :
    Realises a c n := by
  obtain ⟨t, ht, _, _, same⟩ := recover_complete ((certificate_iff ..).mp h)
  obtain ⟨ws, p, eq⟩ := recover_sound ht
  exact ⟨ws, p, fun i hi => ⟨(eq i hi).1, (eq i hi).2.trans (same i hi).2⟩⟩

theorem has_certificate (a c : Seq) (n : Nat) :
    (∃ b, certificate a b c n = true) ↔ Realises a c n := by
  constructor
  · exact fun ⟨_, h⟩ => certificate_sound h
  · rintro ⟨ws, p, h⟩
    refine ⟨traces ws, (certificate_iff ..).mpr ?_⟩
    intro i hi
    exact (eq_congr (fun j hj => (h j (by omega)).1) (fun _ _ => rfl)
      (fun j hj => (h j (by omega)).2)).mp (totals_equations p i)

namespace Examples

theorem scalar : Realises (column [1,1,3,7,20]) (column [0,1,2,4,10]) 4 := by
  apply (check_iff ..).mp
  decide +kernel

theorem curvature : Realises (column [1,1,3,8,26]) (column [0,1,2,5,15]) 4 := by
  apply certificate_sound (b := column [0,1,5,16,65])
  decide +kernel

/-- Monomials in two degree-one generators already give three in degree two. -/
theorem impossible : ¬ Realises (column [1,2,2]) (column [0,2,0]) 2 := by
  rw [← check_iff]
  decide +kernel

theorem rejects_inexact : extend 3 2 0 1 = none := by decide +kernel

end Examples
end Canon.Connected
