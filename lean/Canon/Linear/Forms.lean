import Canon.QuarticCheck.Linear

/-!
# Rational equations as sparse linear forms

Columns are natural numbers. The width is a property of a particular
system. A row is a sum, so reordering, repeated keys and explicit zeros
are harmless. The span below is the least algebraic span of the given
rows, defined independently of both elimination and semantic entailment.
-/
namespace Canon.Linear
open QuarticCheck

abbrev Row := List (Nat × Rat)
abbrev Values := Nat → Rat
abbrev Form := Values → Rat

def eval (r : Row) (f : Values) := lsum r fun t => t.2 * f t.1

@[simp] theorem eval_nil (f : Values) : eval [] f = 0 := rfl
@[simp] theorem eval_cons (t : Nat × Rat) (r : Row) (f : Values) :
    eval (t :: r) f = t.2 * f t.1 + eval r f := rfl

theorem eval_append (r s : Row) (f : Values) :
    eval (r ++ s) f = eval r f + eval s f := lsum_append _ _ _

theorem eval_congr {r : Row} {f g : Values}
    (h : ∀ t ∈ r, f t.1 = g t.1) : eval r f = eval r g :=
  lsum_congr fun t ht => congrArg (t.2 * ·) (h t ht)

theorem eval_zero {r : Row} {f : Values}
    (h : ∀ t ∈ r, f t.1 = 0) : eval r f = 0 :=
  lsum_eq_zero fun t ht => by rw [h t ht]; grind

def unit (i : Nat) : Values := fun j => if i = j then 1 else 0
def coeff (r : Row) (i : Nat) := eval r (unit i)

theorem eval_sum {r : Row} {l : List Nat} (nd : l.Nodup)
    (cover : ∀ t ∈ r, t.1 ∈ l) (f : Values) :
    eval r f = lsum l fun i => coeff r i * f i := by
  calc
    eval r f = lsum r fun t => lsum l fun i => t.2 * unit i t.1 * f i := by
      refine lsum_congr fun t ht => ?_
      rw [lsum_single nd (cover t ht) fun i _ ne => by simp [unit, ne]]
      simp [unit]
    _ = _ := by
      rw [lsum_comm]
      refine lsum_congr fun i _ => ?_
      rw [Rat.mul_comm (coeff r i), coeff, eval, ← lsum_mul]
      exact lsum_congr fun t _ => Rat.mul_comm _ _

theorem coeff_ext {r s : Row} (h : ∀ i, coeff r i = coeff s i) : eval r = eval s := by
  let cols := 0 :: (r.map Prod.fst ++ s.map Prod.fst)
  let l := List.range (cols.max (by simp [cols]) + 1)
  have incl (i : Nat) (hi : i ∈ r.map Prod.fst ++ s.map Prod.fst) : i ∈ l := by
    exact List.mem_range.mpr (Nat.lt_succ_of_le (List.le_max_of_mem (l := cols)
      (List.mem_cons_of_mem _ hi)))
  have hr : ∀ t ∈ r, t.1 ∈ l := fun t ht => by
    apply incl; rw [List.mem_append]
    exact .inl (List.mem_map_of_mem ht)
  have hs : ∀ t ∈ s, t.1 ∈ l := fun t ht => by
    apply incl; rw [List.mem_append]
    exact .inr (List.mem_map_of_mem ht)
  funext f
  rw [eval_sum List.nodup_range hr, eval_sum List.nodup_range hs]
  simp only [h]

def scale (q : Rat) (r : Row) := r.map fun t => (t.1, q * t.2)

theorem eval_scale (q : Rat) (r : Row) (f : Values) : eval (scale q r) f = q * eval r f := by
  rw [scale, eval, lsum_map, eval, ← lsum_mul]
  exact lsum_congr fun _ _ => Rat.mul_assoc _ _ _

/-- Finite rational linear combinations. The ambient type is the space
of functions on assignments, so linearity of the value of a row and
the algebra of scalars suffice. No choice of a matrix basis is built in. -/
inductive Span (S : List Row) : Form → Prop
  | row {r} : r ∈ S → Span S (eval r)
  | zero : Span S fun _ => 0
  | add {a b} : Span S a → Span S b → Span S fun f => a f + b f
  | smul (q : Rat) {a} : Span S a → Span S fun f => q * a f

def Models (S : List Row) (f : Values) := ∀ r ∈ S, eval r f = 0
def Equivalent (S : List Row) (r s : Row) := Span S fun f => eval r f - eval s f

variable {S : List Row} {a b : Form}

theorem Span.subspace (S : List Row) : Subspace (Span S) :=
  ⟨.zero, .add, .smul⟩

theorem Span.sub (ha : Span S a) (hb : Span S b) :
    Span S fun f => a f - b f := by
  have h := ha.add (hb.smul (-1))
  simpa only [Rat.neg_mul, Rat.one_mul, Rat.sub_eq_add_neg] using h

theorem Span.vanish (ha : Span S a) {f : Values} (h : Models S f) : a f = 0 := by
  induction ha with
  | row mem => exact h _ mem
  | zero => rfl
  | add _ _ ih jh => simp only [ih, jh]; grind
  | smul _ _ ih => simp only [ih]; grind

theorem Span.of_rows {D : List Row} (inc : ∀ r ∈ S, Span D (eval r))
    (h : Span S a) : Span D a := by
  induction h with
  | row mem => exact inc _ mem
  | zero => exact .zero
  | add _ _ ih jh => exact .add ih jh
  | smul q _ ih => exact .smul q ih

/-- Substitution in a finite row costs only the relations on its support. -/
theorem Span.replace {r : Row} {u : Values → Values}
    (h : ∀ t ∈ r, Span S fun f => f t.1 - u f t.1) :
    Span S fun f => eval r f - eval r (u f) := by
  induction r with
  | nil => simpa only [eval_nil, Rat.sub_self] using (Span.zero (S := S))
  | cons t r ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp h
    refine Eq.mp (congrArg (Span S) ?_) ((head.smul t.2).add (ih tail))
    funext f
    simp only [eval_cons]
    grind

/-- Every derivable relation admits a finite expression using the original
rows. Even an empty system has a representation for the zero form. -/
def combination (l : List (Row × Rat)) (f : Values) :=
  lsum l fun t => t.2 * eval t.1 f

theorem Span.combination_iff : Span S a ↔
    ∃ l : List (Row × Rat), (∀ t ∈ l, t.1 ∈ S) ∧ a = combination l := by
  constructor
  · intro h
    induction h with
    | @row r mem =>
      exact ⟨[(r,1)], by simp [mem], funext fun f => by simp [combination, Rat.add_zero]⟩
    | zero => exact ⟨[], by simp, rfl⟩
    | add _ _ ih jh =>
      obtain ⟨l, hl, rfl⟩ := ih
      obtain ⟨m, hm, rfl⟩ := jh
      exact ⟨l ++ m, fun t ht => (List.mem_append.mp ht).elim (hl _) (hm _),
        funext fun _ => (lsum_append _ _ _).symm⟩
    | smul q _ ih =>
      obtain ⟨l, hl, rfl⟩ := ih
      refine ⟨l.map (fun t => (t.1, q * t.2)), ?_, funext fun f => ?_⟩
      · intro t h
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
        exact hl u hu
      · simp only [combination, lsum_map, ← lsum_mul]
        exact lsum_congr fun _ _ => (Rat.mul_assoc _ _ _).symm
  · rintro ⟨l, mem, rfl⟩
    exact (Span.subspace S).sum l Prod.snd (b := fun t => eval t.1)
      fun t ht => .row (mem t ht)

end Canon.Linear
