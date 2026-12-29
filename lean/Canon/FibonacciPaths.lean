import Canon.FibonacciModular

/-!
Braid matrices on fusion paths with any number of strands.

Fuse n copies of τ from the left. A path (x₁, …, xₙ) starts at x₀ = 1 and has
xᵢ₊₁ ∈ xᵢ τ. A matrix is indexed by all sequences and vanishes outside the
paths. This module has the matrix algebra, the inclusion that adds a strand and
operators that change one or two interior labels.
-/

namespace Canon.Fibonacci
open Lean.Grind Charge
variable {K : Type} [CommRing K]

/-! ### Paths, sums and matrices -/

def Path : Nat → Type
  | 0 => Unit
  | n+1 => Path n × Charge

instance pathEq : (n : Nat) → DecidableEq (Path n)
  | 0 => fun _ _ => .isTrue rfl
  | n+1 => @instDecidableEqProd _ _ (pathEq n) _

theorem pair_eq {n : Nat} (p q : Path n) (x y : Charge) :
    @Eq (Path (n+1)) (p,x) (q,y) ↔ p = q ∧ x = y := Prod.mk.injEq _ _ _ _ ▸ Iff.rfl

/-- The total charge of a path. -/
def last : {n : Nat} → Path n → Charge
  | 0, _ => one
  | _+1, p => p.2

theorem last_pair {n : Nat} (p : Path n) (x : Charge) : @last (n+1) (p,x) = x := rfl

def Legal : {n : Nat} → Path n → Prop
  | 0, _ => True
  | _+1, p => Legal p.1 ∧ p.2 ∈ fuse (last p.1) tau

instance legalDec : {n : Nat} → (p : Path n) → Decidable (Legal p)
  | 0, _ => .isTrue trivial
  | _+1, p => @instDecidableAnd _ _ (legalDec p.1) _

/-- The sum over all sequences of n labels. -/
def sum : (n : Nat) → (Path n → K) → K
  | 0, f => f ()
  | n+1, f => sum n fun p => f (p,one) + f (p,tau)

theorem sum_congr {n : Nat} {f g : Path n → K} (h : ∀ p, f p = g p) : sum n f = sum n g :=
  congrArg _ (funext h)

theorem sum_zero (n : Nat) : sum n (fun _ => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, ← ih]; exact sum_congr fun _ => by grind

theorem sum_add {n : Nat} (f g : Path n → K) :
    sum n (fun p => f p + g p) = sum n f + sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, sum, sum, ← ih]; exact sum_congr fun _ => by grind

theorem sum_mul {n : Nat} (c : K) (f : Path n → K) :
    sum n (fun p => c * f p) = c * sum n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, sum, ← ih]; exact sum_congr fun _ => by grind

theorem sum_comm {m n : Nat} (f : Path m → Path n → K) :
    sum m (fun p => sum n (f p)) = sum n fun q => sum m fun p => f p q := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sum, sum_congr (fun p => (sum_add (f (p,one)) (f (p,tau))).symm), ih]
    rfl

theorem sum_delta {n : Nat} (p : Path n) (f : Path n → K) :
    sum n (fun q => if p = q then f q else 0) = f p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨p,x⟩ := p
    rw [sum, ← ih p fun q => f (q,x)]
    refine sum_congr fun q => ?_
    simp only [pair_eq]
    by_cases h : p = q <;> cases x <;> simp [h] <;> grind

abbrev Matrix (K : Type) (n : Nat) := Path n → Path n → K

def mul {n : Nat} (A B : Matrix K n) : Matrix K n := fun p q => sum n fun r => A p r * B r q

/-- The identity on paths. -/
def unit (n : Nat) : Matrix K n := fun p q => if p = q ∧ Legal p then 1 else 0

theorem mul_assoc' {n : Nat} (A B C : Matrix K n) : mul (mul A B) C = mul A (mul B C) := by
  funext p q
  calc sum n (fun r => sum n (fun s => A p s * B s r) * C r q)
      = sum n fun r => sum n fun s => A p s * (B s r * C r q) := by
        refine sum_congr fun r => ?_
        rw [CommRing.mul_comm, ← sum_mul]
        exact sum_congr fun s => by grind
    _ = sum n fun s => sum n fun r => A p s * (B s r * C r q) := sum_comm _
    _ = _ := sum_congr fun s => sum_mul _ _

/-- A preserves the total charge and vanishes outside the paths. -/
def Supported {n : Nat} (A : Matrix K n) : Prop :=
  ∀ p q, ¬(Legal p ∧ Legal q ∧ last p = last q) → A p q = 0

theorem unit_supported (n : Nat) : Supported (unit (K := K) n) := by
  intro p q h
  simp only [unit]
  split
  · rename_i k; obtain ⟨rfl,k⟩ := k; exact absurd ⟨k,k,rfl⟩ h
  · rfl

theorem Supported.mul {n : Nat} {A B : Matrix K n} (a : Supported A) (b : Supported B) :
    Supported (mul A B) := by
  intro p q h
  rw [Fibonacci.mul, ← sum_zero n]
  refine sum_congr fun r => ?_
  by_cases k : Legal p ∧ Legal r ∧ last p = last r
  · rw [b r q fun l => h ⟨k.1, l.2.1, k.2.2.trans l.2.2⟩]; grind
  · rw [a p r k]; grind

theorem unit_mul {n : Nat} {A : Matrix K n} (a : Supported A) : mul (unit n) A = A := by
  funext p q
  rw [← sum_delta p fun r => A r q]
  refine sum_congr fun r => ?_
  by_cases h : p = r
  · subst h
    by_cases l : Legal p
    · simp [unit, l]; grind
    · rw [a p q fun k => l k.1]; simp; grind
  · simp [unit, h]; grind

theorem mul_unit {n : Nat} {A : Matrix K n} (a : Supported A) : mul A (unit n) = A := by
  funext p q
  rw [← sum_delta q fun r => A p r]
  refine sum_congr fun r => ?_
  by_cases h : q = r
  · subst h
    by_cases l : Legal q
    · simp [unit, l]; grind
    · rw [a p q fun k => l k.2.1]; simp; grind
  · have : r ≠ q := fun k => h k.symm
    simp [unit, h, this]; grind

/-! ### Adding a strand -/

/-- Add a strand on the right which A does not touch. -/
def widen {n : Nat} (A : Matrix K n) : Matrix K (n+1) := fun p q =>
  if p.2 = q.2 ∧ p.2 ∈ fuse (last p.1) tau then A p.1 q.1 else 0

theorem Supported.widen {n : Nat} {A : Matrix K n} (a : Supported A) :
    Supported (widen A) := by
  rintro ⟨p,x⟩ ⟨q,y⟩ h
  simp only [Fibonacci.widen]
  split
  · rename_i k
    apply a
    intro l
    apply h
    obtain ⟨rfl,k⟩ := k
    exact ⟨⟨l.1,k⟩, ⟨l.2.1, l.2.2 ▸ k⟩, rfl⟩
  · rfl

theorem widen_unit (n : Nat) : widen (unit (K := K) n) = unit (n+1) := by
  funext ⟨p,x⟩ ⟨q,y⟩
  simp only [widen, unit, pair_eq, Legal]
  by_cases h1 : p = q <;> by_cases h2 : x = y <;> by_cases h3 : Legal p <;>
    by_cases h4 : x ∈ fuse (last p) tau <;> simp [h1, h2, h3, h4] <;> simp_all

theorem widen_mul {n : Nat} {A : Matrix K n} (a : Supported A) (B : Matrix K n) :
    widen (mul A B) = mul (widen A) (widen B) := by
  funext ⟨p,x⟩ ⟨q,y⟩
  simp only [widen, mul, sum]
  by_cases h : x = y ∧ x ∈ fuse (last p) tau
  · obtain ⟨rfl,h⟩ := h
    rw [ite_eq_left ⟨rfl,h⟩]
    refine sum_congr fun r => ?_
    by_cases l : last p = last r
    · cases x <;> simp [← l, h] <;> grind
    · rw [a p r fun k => l k.2.2]; simp; grind
  · rw [ite_eq_right h]
    refine (sum_zero n).symm.trans (sum_congr fun r => ?_)
    by_cases l : last p = last r
    · by_cases k : x ∈ fuse (last p) tau
      · have ne : x ≠ y := fun e => h ⟨e,k⟩
        cases x <;> cases y <;> simp at ne ⊢ <;> grind
      · simp [k]; grind
    · rw [a p r fun k => l k.2.2]
      simp; grind

/-! ### Crossings -/

/-- F · R · F⁻¹ for x τ τ → w. The block of F equals its inverse. -/
def entry (a : K) (R : Crossing K) (x y y' w : Charge) : K :=
  if y ∈ fuse x tau ∧ w ∈ fuse y tau ∧ y' ∈ fuse x tau ∧ w ∈ fuse y' tau then
    (fuse tau tau).foldr (fun f acc =>
      if w ∈ fuse x f then
        table a x tau tau w y f * (R tau tau f * table a x tau tau w f y') + acc
      else acc) 0
  else 0

/-- The projection onto the labels between x and w. -/
def between (x y y' w : Charge) : K :=
  if y = y' ∧ y ∈ fuse x tau ∧ w ∈ fuse y tau then 1 else 0

/-- Replace the last interior label of a path. -/
def act (n : Nat) (E : Charge → Charge → Charge → Charge → K) : Matrix K (n+2) := fun p q =>
  if p.1.1 = q.1.1 ∧ p.2 = q.2 ∧ Legal p.1.1 then E (last p.1.1) p.1.2 q.1.2 p.2 else 0

/-- Replace the last two interior labels of a path. -/
def actTwo (n : Nat) (E : Charge → Charge × Charge → Charge × Charge → Charge → K) :
    Matrix K (n+3) := fun p q =>
  if p.1.1.1 = q.1.1.1 ∧ p.2 = q.2 ∧ Legal p.1.1.1 then
    E (last p.1.1.1) (p.1.1.2,p.1.2) (q.1.1.2,q.1.2) p.2 else 0

theorem act_mul (n : Nat) (E G : Charge → Charge → Charge → Charge → K) :
    mul (act n E) (act n G) = act n fun x y y' w =>
      E x y one w * G x one y' w + E x y tau w * G x tau y' w := by
  funext ⟨⟨p,x⟩,w⟩ ⟨⟨q,y⟩,w'⟩
  let f (r : Path n) : K := if r = q ∧ w = w' ∧ Legal p then
    E (last p) x one w * G (last p) one y w + E (last p) x tau w * G (last p) tau y w else 0
  calc sum n _ = sum n fun r => if p = r then f r else 0 := by
        refine sum_congr fun r => ?_
        by_cases h : p = r
        · subst h
          cases w <;> cases w' <;> by_cases k : p = q <;> by_cases l : Legal p <;>
            simp [act, f, k, l] <;> grind
        · simp [act, h]; grind
    _ = _ := sum_delta p f

theorem actTwo_mul (n : Nat) (E G : Charge → Charge × Charge → Charge × Charge → Charge → K) :
    mul (actTwo n E) (actTwo n G) = actTwo n fun x u v w =>
      E x u (one,one) w * G x (one,one) v w + E x u (one,tau) w * G x (one,tau) v w +
        (E x u (tau,one) w * G x (tau,one) v w + E x u (tau,tau) w * G x (tau,tau) v w) := by
  funext ⟨⟨⟨p,x⟩,y⟩,w⟩ ⟨⟨⟨q,x'⟩,y'⟩,w'⟩
  let f (r : Path n) : K := if r = q ∧ w = w' ∧ Legal p then
    E (last p) (x,y) (one,one) w * G (last p) (one,one) (x',y') w +
        E (last p) (x,y) (one,tau) w * G (last p) (one,tau) (x',y') w +
      (E (last p) (x,y) (tau,one) w * G (last p) (tau,one) (x',y') w +
        E (last p) (x,y) (tau,tau) w * G (last p) (tau,tau) (x',y') w) else 0
  calc sum n _ = sum n fun r => if p = r then f r else 0 := by
        refine sum_congr fun r => ?_
        by_cases h : p = r
        · subst h
          cases w <;> cases w' <;> by_cases k : p = q <;> by_cases l : Legal p <;>
            simp [actTwo, f, k, l] <;> grind
        · simp [actTwo, h]; grind
    _ = _ := sum_delta p f

theorem unit_act (n : Nat) : unit (n+2) = act (K := K) n between := by
  funext ⟨⟨p,x⟩,w⟩ ⟨⟨q,y⟩,w'⟩
  have e : @Eq (Path (n+2)) ((p,x),w) ((q,y),w') ↔ (p = q ∧ x = y) ∧ w = w' :=
    (pair_eq (n := n+1) (p,x) (q,y) w w').trans (and_congr (pair_eq _ _ _ _) Iff.rfl)
  simp only [unit, act, e, Legal, between, last_pair]
  by_cases h : p = q <;> by_cases k : x = y <;> by_cases l : w = w' <;>
    by_cases m : Legal p <;> simp [h, k, l, m] <;> simp_all

/-- Vanishing outside the legal labels. -/
def Local (E : Charge → Charge → Charge → Charge → K) : Prop :=
  ∀ x y y' w, ¬(y ∈ fuse x tau ∧ w ∈ fuse y tau ∧ y' ∈ fuse x tau ∧ w ∈ fuse y' tau) →
    E x y y' w = 0

theorem Local.supported {E : Charge → Charge → Charge → Charge → K} (e : Local E) (n : Nat) :
    Supported (act n E) := by
  rintro ⟨⟨p,x⟩,w⟩ ⟨⟨q,y⟩,w'⟩ h
  simp only [act]
  split
  · rename_i k
    obtain ⟨rfl,rfl,k⟩ := k
    apply e
    intro m
    exact h ⟨⟨⟨k,m.1⟩,m.2.1⟩, ⟨⟨k,m.2.2.1⟩,m.2.2.2⟩, rfl⟩
  · rfl

theorem entry_local (a : K) (R : Crossing K) : Local (entry a R) := by
  intro x y y' w h
  simp only [entry, ite_eq_right h]

/-- Two crossings without a common strand commute. -/
theorem far (n : Nat) {E : Charge → Charge → Charge → Charge → K} (e : Local E)
    {A : Matrix K n} (a : Supported A) :
    mul (act n E) (widen (widen A)) = mul (widen (widen A)) (act n E) := by
  funext ⟨⟨p,x⟩,w⟩ ⟨⟨q,y⟩,w'⟩
  let f (r : Path n) : K := if w = w' then A r q * E (last p) x y w else 0
  let g (r : Path n) : K := if w = w' then A p r * E (last p) x y w else 0
  have left : mul (act n E) (widen (widen A)) ((p,x),w) ((q,y),w') = f p := by
    calc sum n _ = sum n fun r => if p = r then f r else 0 := by
          refine sum_congr fun r => ?_
          by_cases h : p = r
          · subst h
            by_cases k : A p q = 0
            · simp [widen, f, k]; grind
            · have l : Legal p ∧ Legal q ∧ last p = last q :=
                Classical.byContradiction fun l => k (a p q l)
              have o := e (last p) x y w
              cases y <;> cases w <;> cases w' <;>
                simp [act, widen, f, last_pair, l.1] <;> grind
          · simp [act, h]; grind
      _ = _ := sum_delta p f
  have right : mul (widen (widen A)) (act n E) ((p,x),w) ((q,y),w') = g q := by
    calc sum n _ = sum n fun r => if q = r then g r else 0 := by
          refine sum_congr fun r => ?_
          by_cases h : q = r
          · subst h
            by_cases k : A p q = 0
            · simp [widen, g, k]; grind
            · have l : Legal p ∧ Legal q ∧ last p = last q :=
                Classical.byContradiction fun l => k (a p q l)
              have o := e (last p) x y w
              cases x <;> cases w <;> cases w' <;>
                simp [act, widen, g, last_pair, l.2.1, l.2.2] <;> grind
          · have : r ≠ q := fun k => h k.symm
            simp [act, h, this]; grind
      _ = _ := sum_delta q g
  rw [left, right]

/-- The crossing of the last two strands as an operator on three interior labels. -/
theorem act_succ (n : Nat) (E : Charge → Charge → Charge → Charge → K) :
    act (n+1) E = actTwo n fun x u v w =>
      if u.1 = v.1 ∧ u.1 ∈ fuse x tau then E u.1 u.2 v.2 w else 0 := by
  funext ⟨⟨⟨p,x⟩,y⟩,w⟩ ⟨⟨⟨q,x'⟩,y'⟩,w'⟩
  simp only [act, actTwo, pair_eq, Legal, last_pair]
  by_cases h : p = q <;> by_cases k : x = x' <;> by_cases l : w = w' <;>
    by_cases m : Legal p <;> simp [h, k, l, m] <;> simp_all

theorem widen_act (n : Nat) (E : Charge → Charge → Charge → Charge → K) :
    widen (act n E) = actTwo n fun x u v w =>
      if u.2 = v.2 ∧ w ∈ fuse u.2 tau then E x u.1 v.1 u.2 else 0 := by
  funext ⟨⟨⟨p,x⟩,y⟩,w⟩ ⟨⟨⟨q,x'⟩,y'⟩,w'⟩
  simp only [act, actTwo, widen]
  by_cases h : p = q <;> by_cases k : y = y' <;> by_cases l : w = w' <;>
    by_cases m : Legal p <;> simp [h, k, l, m] <;> simp_all <;> exact rfl

end Canon.Fibonacci
