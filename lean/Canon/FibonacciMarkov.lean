import Canon.FibonacciStrands

/-!
The Markov trace and the link invariant of a closed braid. The trace weights a
path by the dimension of its total charge. It is cyclic, a new strand multiplies
it by d, and a new strand with one crossing multiplies it by θ^{±1}. After the
framing correction it is constant on Markov classes for every strand number, and
it satisfies the skein relation of the Jones polynomial at t = z.
-/

namespace Canon.Fibonacci
open Lean.Grind Charge
variable {K : Type} [CommRing K] {z : K}

/-! ### The trace -/

def trace (z : K) {n : Nat} (A : Matrix K n) : K :=
  sum n fun p => dimension z (last p) * A p p

theorem trace_comm {n : Nat} {A : Matrix K n} (a : Supported A) (B : Matrix K n) :
    trace z (mul A B) = trace z (mul B A) := by
  calc trace z (mul A B)
      = sum n fun p => sum n fun q => dimension z (last p) * (A p q * B q p) :=
        sum_congr fun p => (sum_mul _ _).symm
    _ = sum n fun q => sum n fun p => dimension z (last p) * (A p q * B q p) := sum_comm _
    _ = sum n fun q => sum n fun p => dimension z (last q) * (B q p * A p q) := by
        refine sum_congr fun q => sum_congr fun p => ?_
        by_cases h : last p = last q
        · rw [h]; grind
        · rw [a p q fun k => h k.2.2]; grind
    _ = _ := sum_congr fun q => sum_mul _ _

/-- An idle strand contributes d. -/
theorem trace_widen (h : Fifth z) {n : Nat} (A : Matrix K n) :
    trace z (widen A) = dimension z tau * trace z A := by
  have r := h.root
  rw [trace, trace, ← sum_mul (K := K)]
  change sum n _ = sum n _
  refine sum_congr fun p => ?_
  simp only [widen, last_pair]
  cases last p <;> simp [fuse, dimension] <;> grind

/-- Closing the last strand of a crossing gives the twist. -/
theorem partial_trace (h : Fifth z) (x y : Charge) (m : y ∈ fuse x tau) :
    dimension z one * entry (parameter z) (braid z) x y y one +
      dimension z tau * entry (parameter z) (braid z) x y y tau =
        twist z tau * dimension z y := by
  rw [entry_value h]
  have k := h.power
  unfold Fifth at h
  cases x <;> cases y <;> simp [fuse] at m <;>
    simp [value, dimension, twist, parameter] <;> grind

/-- An operator on the last interior label sees only the diagonal of A. -/
theorem trace_act (E : Charge → Charge → Charge → Charge → K) (e : Local E) (n : Nat) (c : K)
    (partialTrace : ∀ x y, y ∈ fuse x tau →
      dimension z one * E x y y one + dimension z tau * E x y y tau = c * dimension z y)
    {A : Matrix K (n+1)} (a : Supported A) :
    trace z (mul (widen A) (act n E)) = c * trace z A := by
  have diagonal (p : Path n) (y w : Charge) :
      mul (widen A) (act n E) ((p,y),w) ((p,y),w) = A (p,y) (p,y) * E (last p) y y w := by
    let f (r : Path n) : K := A (p,y) (r,y) * E (last p) y y w
    calc sum n _ = sum n fun r => if p = r then f r else 0 := by
          refine sum_congr fun r => ?_
          by_cases h : p = r
          · subst h
            have off (u : Charge) (ne : y ≠ u) : A (p,y) (p,u) = 0 := a _ _ fun k => ne k.2.2
            by_cases l : A (p,y) (p,y) = 0
            · cases y <;> simp [act, widen, f, l, off] <;> grind
            · have m : Legal p ∧ y ∈ fuse (last p) tau :=
                (Classical.byContradiction fun m => l (a _ _ fun k => m k.1))
              have o := e (last p) y y w
              cases y <;> cases w <;> simp [act, widen, f, off, last_pair, m.1] <;> grind
          · have : r ≠ p := fun k => h k.symm
            simp [act, h, this]; grind
      _ = _ := sum_delta p f
  have step (p : Path n) (y : Charge) :
      dimension z one * (A (p,y) (p,y) * E (last p) y y one) +
        dimension z tau * (A (p,y) (p,y) * E (last p) y y tau) =
          c * (dimension z y * A (p,y) (p,y)) := by
    by_cases l : A (p,y) (p,y) = 0
    · rw [l]; grind
    · have m : Legal p ∧ y ∈ fuse (last p) tau :=
        (Classical.byContradiction fun m => l (a _ _ fun k => m k.1))
      have := partialTrace (last p) y m.2
      grind
  calc trace z (mul (widen A) (act n E))
      = sum n fun p => (dimension z one * (A (p,one) (p,one) * E (last p) one one one) +
            dimension z tau * (A (p,one) (p,one) * E (last p) one one tau)) +
          (dimension z one * (A (p,tau) (p,tau) * E (last p) tau tau one) +
            dimension z tau * (A (p,tau) (p,tau) * E (last p) tau tau tau)) := by
        simp only [← diagonal]; rfl
    _ = sum n fun p => c * (dimension z one * A (p,one) (p,one) +
          dimension z tau * A (p,tau) (p,tau)) := by
        refine sum_congr fun p => ?_
        have := step p one
        have := step p tau
        grind
    _ = _ := sum_mul _ _

theorem trace_cross (h : Fifth z) {n : Nat} {A : Matrix K (n+1)} (a : Supported A) :
    trace z (mul (widen A) (cross z n)) = twist z tau * trace z A :=
  trace_act _ (entry_local _ _) n _ (partial_trace h) a

theorem dimension_mirror (h : Fifth z) (c : Charge) :
    dimension (z*z*z*z) c = dimension z c := by
  cases c <;> simp [dimension, parameter_mirror h]

theorem trace_uncross (h : Fifth z) {n : Nat} {A : Matrix K (n+1)} (a : Supported A) :
    trace z (mul (widen A) (uncross z n)) = z*z * trace z A := by
  refine trace_act _ (entry_local _ _) n _ (fun x y m => ?_) a
  have k := partial_trace h.mirror x y m
  have e : twist (z*z*z*z) tau = z*z := by have := h.power; simp only [twist]; grind
  simpa only [dimension_mirror h, parameter_mirror h, e] using k

/-! ### Words -/

/-- The letter (i, true) crosses strands i and i + 1, counted from zero. The
letter (i, false) is its inverse. -/
abbrev Word := List (Nat × Bool)

/-- All crossings fit on n strands. -/
def Valid (n : Nat) (w : Word) : Prop := ∀ g ∈ w, g.1 + 1 < n

/-- The matrix of one letter. A letter that does not fit gives the identity. -/
def gen (z : K) : (n : Nat) → Nat × Bool → Matrix K n
  | 0, _ => unit 0
  | 1, _ => unit 1
  | n+2, g => if g.1 = n then (if g.2 then cross z n else uncross z n) else widen (gen z (n+1) g)

def eval (z : K) (n : Nat) (w : Word) : Matrix K n := w.foldr (fun g A => mul (gen z n g) A) (unit n)

theorem gen_supported : (n : Nat) → (g : Nat × Bool) → Supported (gen z n g)
  | 0, _ => unit_supported 0
  | 1, _ => unit_supported 1
  | n+2, g => by
    simp only [gen]
    split
    · split
      · exact cross_supported n
      · exact uncross_supported n
    · exact (gen_supported (n+1) g).widen

theorem eval_supported (n : Nat) (w : Word) : Supported (eval z n w) := by
  induction w with
  | nil => exact unit_supported n
  | cons g w ih => exact (gen_supported n g).mul ih

theorem eval_append (n : Nat) (u v : Word) :
    eval z n (u ++ v) = mul (eval z n u) (eval z n v) := by
  induction u with
  | nil => exact (unit_mul (eval_supported n v)).symm
  | cons g u ih =>
    change mul _ (eval z n (u ++ v)) = mul (mul _ (eval z n u)) _
    rw [ih, mul_assoc']

/-- A word on n strands acts in the same way when a strand is added. -/
theorem eval_widen (n : Nat) (w : Word) (h : Valid n w) :
    eval z (n+1) w = widen (eval z n w) := by
  induction w with
  | nil => exact (widen_unit n).symm
  | cons g w ih =>
    change mul (gen z (n+1) g) (eval z (n+1) w) = widen (mul (gen z n g) (eval z n w))
    have m := h g (List.mem_cons_self ..)
    rw [widen_mul (gen_supported n g), ih fun k l => h k (List.mem_cons_of_mem _ l)]
    match n, m with
    | n+1, m =>
      have : g.1 ≠ n := by omega
      simp only [gen, ite_eq_right this]

theorem gen_cancel (h : Fifth z) : (n i : Nat) → (b : Bool) →
    mul (gen z n (i,b)) (gen z n (i,!b)) = unit n
  | 0, _, _ => unit_mul (unit_supported 0)
  | 1, _, _ => unit_mul (unit_supported 1)
  | n+2, i, b => by
    simp only [gen]
    split
    · cases b
      · exact uncross_cross h n
      · exact cross_uncross h n
    · rw [← widen_mul (gen_supported _ _), gen_cancel h (n+1) i b, widen_unit]

theorem gen_invalid : (n : Nat) → (g : Nat × Bool) → n ≤ g.1 + 1 → gen z n g = unit n
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | n+2, g, h => by
    have : g.1 ≠ n := by omega
    rw [gen, ite_eq_right this, gen_invalid (n+1) g (by omega), widen_unit]

theorem gen_far : (n i j : Nat) → (b c : Bool) → i + 2 ≤ j →
    mul (gen z n (j,c)) (gen z n (i,b)) = mul (gen z n (i,b)) (gen z n (j,c))
  | 0, _, _, _, _, _ => rfl
  | 1, _, _, _, _, _ => rfl
  | n+2, i, j, b, c, h => by
    by_cases k : j = n
    · subst k
      obtain ⟨m,rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
      have h1 : i ≠ m + 2 := by omega
      have h2 : i ≠ m + 1 := by omega
      have e : gen z (m+2+2) (i,b) = widen (widen (gen z (m+2) (i,b))) := by
        rw [gen, ite_eq_right h1, gen, ite_eq_right h2]
      rw [e]
      cases c
      · simpa [gen, cross, uncross] using far (m+2) (entry_local _ _) (gen_supported (m+2) (i,b))
      · simpa [gen, cross, uncross] using far (m+2) (entry_local _ _) (gen_supported (m+2) (i,b))
    · by_cases l : i = n
      · rw [gen_invalid (n+2) (j,c) (by simp only; omega), unit_mul (gen_supported _ _),
          mul_unit (gen_supported _ _)]
      · simp only [gen, ite_eq_right k, ite_eq_right l]
        rw [← widen_mul (gen_supported _ _), ← widen_mul (gen_supported _ _),
          gen_far (n+1) i j b c h]

theorem gen_braid (h : Fifth z) : (n i : Nat) → i + 2 < n →
    mul (mul (gen z n (i,true)) (gen z n (i+1,true))) (gen z n (i,true)) =
      mul (mul (gen z n (i+1,true)) (gen z n (i,true))) (gen z n (i+1,true))
  | n+3, i, m => by
    by_cases k : i = n
    · subst k
      simpa [gen] using yang_baxter h i
    · have k1 : i ≠ n + 1 := by omega
      have k2 : i + 1 ≠ n + 1 := by omega
      have e (g : Nat × Bool) (ne : g.1 ≠ n + 1) :
          gen z (n+3) g = widen (gen z (n+2) g) := by rw [gen, ite_eq_right ne]
      rw [e _ k1, e _ k2, ← widen_mul (gen_supported _ _), ← widen_mul (gen_supported _ _),
        ← widen_mul ((gen_supported _ _).mul (gen_supported _ _)),
        ← widen_mul ((gen_supported _ _).mul (gen_supported _ _)),
        gen_braid h (n+2) i (by omega)]

/-! ### Links -/

/-- The factor θ^{-w} for a word of writhe w. -/
def framing (z : K) (w : Word) : K :=
  w.foldr (fun g acc => (if g.2 then z*z else z*z*z) * acc) 1

theorem framing_append (u v : Word) : framing z (u ++ v) = framing z u * framing z v := by
  induction u with
  | nil => simp [framing]; grind
  | cons g u ih =>
    change _ * framing z (u ++ v) = _ * framing z u * _
    rw [ih]; grind

/-- The framing-corrected trace of the closure of w on n strands. -/
def closure (z : K) (n : Nat) (w : Word) : K := framing z w * trace z (eval z n w)

/-- The braid relations and the two Markov moves. -/
inductive Step : Nat → Word → Nat → Word → Prop
  | cancel (n : Nat) (u v : Word) (i : Nat) (b : Bool) :
      Step n (u ++ ([(i,b),(i,!b)] ++ v)) n (u ++ v)
  | far (n : Nat) (u v : Word) {i j : Nat} (b c : Bool) (h : i + 2 ≤ j) :
      Step n (u ++ ([(j,c),(i,b)] ++ v)) n (u ++ ([(i,b),(j,c)] ++ v))
  | braid {n : Nat} (u v : Word) {i : Nat} (h : i + 2 < n) :
      Step n (u ++ ([(i,true),(i+1,true),(i,true)] ++ v))
        n (u ++ ([(i+1,true),(i,true),(i+1,true)] ++ v))
  | conjugate (n : Nat) (u v : Word) : Step n (u ++ v) n (v ++ u)
  | stabilise {n : Nat} (w : Word) (b : Bool) (h : Valid (n+1) w) :
      Step (n+1) w (n+2) (w ++ [(n,b)])

/-- The equivalence relation generated by the steps. -/
inductive Markov : Nat → Word → Nat → Word → Prop
  | step {m n : Nat} {u v : Word} : Step m u n v → Markov m u n v
  | refl (n : Nat) (w : Word) : Markov n w n w
  | symm {m n : Nat} {u v : Word} : Markov m u n v → Markov n v m u
  | trans {l m n : Nat} {u v w : Word} : Markov l u m v → Markov m v n w → Markov l u n w

/-- Replacing a factor by one with the same matrix and writhe changes nothing. -/
theorem closure_replace (n : Nat) (u v : Word) {s t : Word} (m : eval z n s = eval z n t)
    (f : framing z s = framing z t) :
    closure z n (u ++ (s ++ v)) = closure z n (u ++ (t ++ v)) := by
  simp only [closure, framing_append, eval_append, m, f]

theorem eval_single (n : Nat) (g : Nat × Bool) : eval z n [g] = gen z n g :=
  mul_unit (gen_supported n g)

theorem eval_pair (n : Nat) (f g : Nat × Bool) :
    eval z n [f,g] = mul (gen z n f) (gen z n g) :=
  congrArg (mul _) (eval_single n g)

theorem eval_triple (n : Nat) (e f g : Nat × Bool) :
    eval z n [e,f,g] = mul (mul (gen z n e) (gen z n f)) (gen z n g) :=
  (congrArg (mul _) (eval_pair n f g)).trans (mul_assoc' _ _ _).symm

theorem closure_step (h : Fifth z) {m n : Nat} {u v : Word} (k : Step m u n v) :
    closure z m u = closure z n v := by
  have p := h.power
  cases k with
  | cancel _ u v i b =>
    refine closure_replace m u v (t := []) ?_ ?_
    · rw [eval_pair, gen_cancel h]; rfl
    · cases b <;> simp [framing] <;> grind
  | far _ u v b c far =>
    refine closure_replace m u v ?_ ?_
    · rw [eval_pair, eval_pair, gen_far m _ _ b c far]
    · simp [framing]; grind
  | braid u v fits =>
    refine closure_replace m u v ?_ ?_
    · rw [eval_triple, eval_triple, gen_braid h m _ fits]
    · simp [framing]
  | conjugate _ u v =>
    simp only [closure, framing_append, eval_append]
    rw [trace_comm (eval_supported m u), CommRing.mul_comm (framing z u)]
  | stabilise _ b valid =>
    rename_i n
    simp only [closure, framing_append, eval_append]
    rw [eval_widen _ _ valid, eval_single]
    cases b
    · have := trace_uncross h (eval_supported (z := z) (n+1) u)
      simp [gen, framing, this]; grind
    · have := trace_cross h (eval_supported (z := z) (n+1) u)
      simp [gen, framing, this, twist]; grind

/-- The invariant depends only on the Markov class, for every number of strands. -/
theorem closure_markov (h : Fifth z) {m n : Nat} {u v : Word} (k : Markov m u n v) :
    closure z m u = closure z n v := by
  induction k with
  | step k => exact closure_step h k
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

/-- A strand without crossings contributes d. -/
theorem closure_split (h : Fifth z) {n : Nat} {w : Word} (valid : Valid n w) :
    closure z (n+1) w = dimension z tau * closure z n w := by
  simp only [closure]
  rw [eval_widen n w valid, trace_widen h]
  grind

theorem closure_unknot (z : K) : closure z 1 [] = dimension z tau := by
  simp [closure, framing, eval, trace, sum, unit, Legal, last, fuse, dimension]
  grind

theorem trace_linear {n : Nat} (A B C : Matrix K n) (c d : K)
    (e : ∀ p q, A p q - c * B p q = d * C p q) :
    trace z A - c * trace z B = d * trace z C := by
  have : trace z A = trace z B * c + d * trace z C := by
    rw [CommRing.mul_comm, trace, trace, trace, ← sum_mul (K := K), ← sum_mul (K := K), ← sum_add]
    refine sum_congr fun p => ?_
    have := e p p
    grind
  grind

theorem gen_skein (h : Fifth z) : (n i : Nat) → i + 1 < n → (p q : Path n) →
    gen z n (i,true) p q - z*z*z * gen z n (i,false) p q = (z*z - z) * unit n p q
  | n+2, i, m, p, q => by
    by_cases k : i = n
    · subst k
      simpa [gen] using skein h i p q
    · have := gen_skein h (n+1) i (by omega) p.1 q.1
      rw [← widen_unit]
      simp only [gen, ite_eq_right k, widen]
      split
      · exact this
      · grind

/-- The skein relation t⁻¹ V(L₊) - t V(L₋) = (√t - 1/√t) V(L₀) at t = z, √t = z³. -/
theorem closure_skein (h : Fifth z) {n i : Nat} (fits : i + 1 < n) (u v : Word) :
    z*z*z*z * closure z n (u ++ ([(i,true)] ++ v)) - z * closure z n (u ++ ([(i,false)] ++ v)) =
      (z*z*z - z*z) * closure z n (u ++ v) := by
  have p := h.power
  have rotate (s : Word) : closure z n (u ++ (s ++ v)) =
      framing z s * framing z (v ++ u) * trace z (mul (eval z n s) (eval z n (v ++ u))) := by
    rw [closure_step h (.conjugate n u (s ++ v)), List.append_assoc, closure, framing_append,
      eval_append]
  have empty := rotate []
  rw [List.nil_append] at empty
  rw [rotate, rotate, empty, eval_single, eval_single]
  have key := trace_linear (z := z) (mul (gen z n (i,true)) (eval z n (v ++ u)))
    (mul (gen z n (i,false)) (eval z n (v ++ u))) (mul (unit n) (eval z n (v ++ u)))
    (z*z*z) (z*z - z) fun p q => by
      have (f g : Path n → K) (c : K) :
          sum n f - c * sum n g = sum n fun r => f r + (-c) * g r := by
        rw [sum_add, sum_mul]; grind
      simp only [mul]
      rw [this, ← sum_mul (K := K)]
      refine sum_congr fun r => ?_
      have := gen_skein h n i fits p r
      grind
  change _ - _ = _ * (framing z [] * _ * trace z (mul (unit n) _))
  simp [framing] at key ⊢
  grind

/-- The invariant of the mirror image belongs to the mirror braiding. -/
theorem closure_mirror (h : Fifth z) (n : Nat) (w : Word) :
    closure z n (w.map fun g => (g.1,!g.2)) = closure (z*z*z*z) n w := by
  have p := h.power
  have e : z*z*z*z*(z*z*z*z)*(z*z*z*z)*(z*z*z*z) = z := by grind
  have g : (n : Nat) → (i : Nat) → (b : Bool) → gen z n (i,!b) = gen (z*z*z*z) n (i,b) := by
    intro n i b
    induction n with
    | zero => rfl
    | succ n ih =>
      cases n with
      | zero => rfl
      | succ n =>
        simp only [gen]
        split
        · cases b <;> simp [cross, uncross, parameter_mirror h, e]
        · rw [ih]
  have f (w : Word) : framing z (w.map fun g => (g.1,!g.2)) = framing (z*z*z*z) w := by
    induction w with
    | nil => rfl
    | cons l w ih =>
      change _ * framing z (w.map _) = _ * framing _ w
      rw [ih]
      obtain ⟨i,b⟩ := l
      cases b <;> simp <;> grind
  have m : eval z n (w.map fun g => (g.1,!g.2)) = eval (z*z*z*z) n w := by
    induction w with
    | nil => rfl
    | cons l w ih =>
      change mul (gen z n (l.1,!l.2)) (eval z n (w.map _)) = mul (gen _ n l) (eval _ n w)
      rw [ih, g]
  have t (A : Matrix K n) : trace z A = trace (z*z*z*z) A := by
    simp only [trace, dimension_mirror h]
  simp only [closure, m, f, t]

/-! ### Two knots -/

/-- The trefoil has V(t) = t + t³ - t⁴. -/
theorem trefoil (h : Fifth z) : closure z 2 [(0,true),(0,true),(0,true)] =
    dimension z tau * (z + z*z*z - z*z*z*z) := by
  have p := h.power
  have r := h.root
  have fits : 0 + 1 < 2 := by decide
  have c0 : closure z 2 [] = dimension z tau * dimension z tau := by
    rw [closure_split h (w := []) (by simp [Valid]), closure_unknot]
  have c1 : closure z 2 [(0,true)] = dimension z tau := by
    exact (closure_step h (.stabilise (n := 0) [] true (by simp [Valid]))).symm.trans
      (closure_unknot z)
  have s2 := closure_skein h fits [] [(0,true)]
  have s3 := closure_skein h fits [] [(0,true),(0,true)]
  have k2 := closure_step h (.cancel 2 [] [] 0 false)
  have k3 := closure_step h (.cancel 2 [] [(0,true)] 0 false)
  simp only [List.nil_append, List.cons_append, List.append_nil, Bool.not_false] at s2 s3 k2 k3
  rw [k2, c0, c1] at s2
  rw [k3, c1] at s3
  simp only [dimension, parameter] at *
  unfold Fifth at h
  grind

/-- The figure eight knot has V(t) = t⁻² - t⁻¹ + 1 - t + t². -/
theorem figure_eight (h : Fifth z) :
    closure z 3 [(0,true),(1,false),(0,true),(1,false)] =
      dimension z tau * (z*z*z - z*z*z*z + 1 - z + z*z) := by
  have p := h.power
  have hopf : z*z*z*z * closure z 2 [(0,true),(0,true)] =
      z * (dimension z tau * dimension z tau) + (z*z*z - z*z) * dimension z tau := by
    have s2 := closure_skein h (n := 2) (i := 0) (by decide) [] [(0,true)]
    have k2 := closure_step h (.cancel 2 [] [] 0 false)
    have c0 := closure_split h (n := 1) (w := []) (by simp [Valid])
    have c1 := closure_step h (.stabilise (n := 0) [] true (by simp [Valid]))
    simp only [List.nil_append, List.cons_append, List.append_nil, Bool.not_false] at s2 k2 c1
    rw [k2, c0, ← c1, closure_unknot] at s2
    grind
  -- The change of one crossing gives the unknot.
  have plus : closure z 3 [(0,true),(1,false),(0,true),(1,true)] = dimension z tau := by
    have e1 := closure_step h (.cancel 3 [(0,true),(1,false),(0,true),(1,true)] [] 0 true)
    have e2 := closure_step h (.braid (n := 3) [(0,true),(1,false)] [(0,false)] (i := 0) (by decide))
    have e3 := closure_step h (.cancel 3 [(0,true)] [(0,true),(1,true),(0,false)] 1 false)
    have e4 := closure_step h (.conjugate 3 [(0,true),(0,true),(1,true)] [(0,false)])
    have e5 := closure_step h (.cancel 3 [] [(0,true),(1,true)] 0 false)
    have e6 := closure_step h (.stabilise (n := 1) [(0,true)] true (by simp [Valid]))
    have e7 := closure_step h (.stabilise (n := 0) [] true (by simp [Valid]))
    simp only [List.nil_append, List.cons_append, List.append_nil, Bool.not_false,
      Bool.not_true] at e1 e2 e3 e4 e5 e6 e7
    rw [← e1, e2, e3, e4, e5, ← e6, ← e7, closure_unknot]
  -- Smoothing it gives the Hopf link.
  have smooth : closure z 3 [(0,true),(1,false),(0,true)] = closure z 2 [(0,true),(0,true)] := by
    have e1 := closure_step h (.conjugate 3 [(0,true),(1,false)] [(0,true)])
    have e2 := closure_step h (.stabilise (n := 1) [(0,true),(0,true)] false (by simp [Valid]))
    simp only [List.cons_append, List.nil_append] at e1 e2
    rw [e1, ← e2]
  have s := closure_skein h (n := 3) (i := 1) (by decide) [(0,true),(1,false),(0,true)] []
  simp only [List.cons_append, List.nil_append, List.append_nil] at s
  rw [plus, smooth] at s
  clear plus smooth
  generalize closure z 3 [(0,true),(1,false),(0,true),(1,false)] = x at *
  generalize closure z 2 [(0,true),(0,true)] = y at *
  have hd : dimension z tau = 1 + z + z*z*z*z := by simp only [dimension, parameter]; grind
  generalize dimension z tau = d at *
  have cancel (c : K) : c = z * (z*z*z*z * c) := by clear s hopf; grind
  have hy : y = z*z * (d * d) + (z*z*z*z - z*z*z) * d := by
    rw [cancel y, hopf]; clear s hopf hd p cancel; grind
  have hx : x = z*z*z * d - (z*z - z) * y := by
    have : z * x = z*z*z*z * d - (z*z*z - z*z) * y := by clear hopf hy hd p cancel; grind
    rw [cancel x]
    clear hopf hy s hd cancel
    grind
  rw [hx, hy]
  clear s hopf hx hy cancel
  unfold Fifth at h
  have square : d * d = d + 1 := by rw [hd]; grind
  have : z*z*z*z = d - 1 - z := by rw [hd]; grind
  grind

end Canon.Fibonacci
