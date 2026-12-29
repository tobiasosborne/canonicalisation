import Canon.Linear.Generators
import Canon.Quartic.OrdinaryModular

/-!
# Sparse residue witnesses

A stored row is the residue of an actual member of the rational span
evaluated at specified probes. Only the probes, not the entire row, have
to be integral. Arithmetic on sparse rows preserves this interpretation.
-/
namespace Canon.Linear.Residues
open QuarticCheck

abbrev Vec := Entries Int
abbrev Order := Std.HashMap Nat Nat

def entry (v : Vec) (j : Nat) := lsum v fun t => if j = t.1 then t.2 else 0
@[simp] theorem entry_nil (j : Nat) : entry [] j = 0 := rfl
@[simp] theorem entry_cons (t : Nat × Int) (v : Vec) (j : Nat) :
    entry (t :: v) j = (if j = t.1 then t.2 else 0) + entry v j := rfl

theorem entry_keep (i : Nat) (a : Int) (v : Vec) (j : Nat) :
    entry (keep i a v) j = (if j = i then a else 0) + entry v j := by
  unfold keep; split <;> simp_all

variable {m : Int} {a b c d : Int}

theorem plus (h : a % m = b % m) (k : c % m = d % m) : (a + c) % m = (b + d) % m := by
  rw [Int.add_emod, h, k, ← Int.add_emod]

theorem times (q : Int) (h : a % m = b % m) : q * a % m = q * b % m := by
  rw [Int.mul_emod, h, ← Int.mul_emod]

def add (m : Int) (a b : Vec) := merge (fun x y => (x + y) % m) a b

def mul (m q : Int) : Vec → Vec
  | [] => []
  | t :: ts => keep t.1 (q * t.2 % m) (mul m q ts)

theorem entry_add (m : Int) (r s : Vec) (j : Nat) :
    entry (add m r s) j % m = (entry r j + entry s j) % m := by
  unfold add
  induction r, s using merge.induct with
  | case1 => rw [merge, entry_nil, Int.zero_add]
  | case2 => rw [merge, entry_nil, Int.add_zero]
  | case3 _ _ _ _ lt ih =>
    rw [merge, ite_eq_left lt, entry_cons, entry_cons, Int.add_assoc]
    exact plus rfl ih
  | case4 t _ u _ ge lt ih =>
    rw [merge, ite_eq_right ge, ite_eq_left lt, entry_cons]
    refine (plus rfl ih).trans ?_
    rw [entry_cons u, Int.add_left_comm]
  | case5 t r u s ge le ih =>
    have e : t.1 = u.1 := by omega
    rw [merge, ite_eq_right ge, ite_eq_right le, entry_keep, entry_cons t, entry_cons u, e]
    by_cases h : j = u.1
    · subst j; simp only [↓reduceIte]
      refine (plus (Int.emod_emod _ _) ih).trans ?_
      congr 1; omega
    · simp only [h, ↓reduceIte, Int.zero_add, ih]

theorem entry_mul (m q : Int) (r : Vec) (j : Nat) :
    entry (mul m q r) j % m = (q * entry r j) % m := by
  induction r with
  | nil => simp [mul]
  | cons t r ih =>
    rw [mul, entry_keep, entry_cons, Int.mul_add]
    refine plus ?_ ih
    split <;> simp

/-- The order map is a computational convenience. Even if several
columns were assigned the same number this proof would still be sound. -/
def probe (o : Order) (j : Nat) (i : Nat) : Rat := if o[i]? = some j then 1 else 0

def Shadow (S : List Row) (o : Order) (m : Int) (v : Vec) :=
  ∃ w, Span S w ∧ ∀ j, ∃ z : Int, w (probe o j) = (z : Rat) ∧ z % m = entry v j % m

variable {S D : List Row} {o : Order} {v u : Vec}

theorem Shadow.weaken (sub : S ⊆ D) (h : Shadow S o m v) : Shadow D o m v := by
  obtain ⟨w, hw, e⟩ := h
  exact ⟨w, hw.of_rows (fun _ hr => .row (sub hr)), e⟩

theorem Shadow.add (h : Shadow S o m v) (k : Shadow S o m u) :
    Shadow S o m (Residues.add m v u) := by
  obtain ⟨w, hw, e⟩ := h
  obtain ⟨x, hx, f⟩ := k
  refine ⟨_, hw.add hx, fun j => ?_⟩
  obtain ⟨y,hy,a⟩ := e j
  obtain ⟨z,hz,b⟩ := f j
  exact ⟨y + z, by simp only [hy,hz,Rat.intCast_add], (plus a b).trans (entry_add ..).symm⟩

theorem Shadow.mul (q : Int) (h : Shadow S o m v) :
    Shadow S o m (Residues.mul m q v) := by
  obtain ⟨w, hw, e⟩ := h
  refine ⟨_, hw.smul (q : Rat), fun j => ?_⟩
  obtain ⟨y,hy,a⟩ := e j
  exact ⟨q * y, by simp only [hy,Rat.intCast_mul], (times q a).trans (entry_mul ..).symm⟩

def clear (r : Row) : Rat := ((r.foldl (fun d t => Nat.lcm d t.2.den) 1 : Nat) : Rat)

def integral (q : Rat) (r : Row) : Bool :=
  r.all fun t => q * t.2 == ((q * t.2).num : Rat)

def pack (o : Order) (m : Int) (q : Rat) : Row → Vec
  | [] => []
  | t :: ts =>
    match o[t.1]? with
    | none => pack o m q ts
    | some i => keep i ((q * t.2).num % m) (pack o m q ts)

theorem packed {q : Rat} {r : Row} (ok : integral q r) (j : Nat) :
    ∃ z : Int, q * eval r (probe o j) = (z : Rat) ∧ z % m = entry (pack o m q r) j % m := by
  induction r with
  | nil => exact ⟨0, Rat.mul_zero _, rfl⟩
  | cons t r ih =>
    obtain ⟨e, tail⟩ := List.forall_mem_cons.mp (List.all_eq_true.mp ok)
    obtain ⟨z,hz,eq⟩ := ih (List.all_eq_true.mpr tail)
    have h := eq_of_beq e
    rw [eval_cons, Rat.mul_add, hz, ← Rat.mul_assoc, h]
    cases a : o[t.1]? with
    | none =>
      exact ⟨z, by simp [probe, a]; grind, by simpa [pack, a] using eq⟩
    | some i =>
      rw [pack, a, entry_keep]
      by_cases ji : j = i
      · subst i
        exact ⟨(q * t.2).num + z, by simp [probe,a,Rat.intCast_add],
          by rw [ite_eq_left rfl]; exact plus (Int.emod_emod ..).symm eq⟩
      · exact ⟨z, by simp [probe,a,Ne.symm ji]; grind, by simpa [ji] using eq⟩

def prepare (o : Order) (m : Int) (r : Row) : Option Vec :=
  let q := clear r
  if integral q r then some ((pack o m q r).mergeSort fun t u => t.1 ≤ u.1)
  else none

theorem prepared {r : Row} (mem : r ∈ S) (ok : prepare o m r = some v) : Shadow S o m v := by
  simp only [prepare] at ok
  split at ok
  · rename_i h
    obtain rfl := Option.some.inj ok
    refine ⟨_, (Span.row mem).smul (clear r), fun j => ?_⟩
    obtain ⟨z,hz,e⟩ := packed (o := o) (m := m) h j
    refine ⟨z,hz, e.trans ?_⟩
    unfold entry
    rw [lsum_perm (List.mergeSort_perm _ _)]
  · contradiction

end Canon.Linear.Residues
