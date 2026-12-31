import Rules

/-! Reverse flow in the reduction DAG. Pending polynomial weights are
accumulated, including repeated edges. A closed slot cannot be reopened. -/
set_option autoImplicit false
namespace Cert
open Lean.Grind
attribute [local instance] Ring.intCast

/-- Structural order keeps the checker reducible in the kernel.
The planner may use hashing independently. -/
def coordinates (i : Node) : List Int := [i.s,i.a,i.b,i.c,i.h,i.u,i.v]
instance : Ord Node := ⟨compareOn coordinates⟩
instance : Std.TransOrd Node := inferInstanceAs (Std.TransCmp (compareOn coordinates))
instance : Std.LawfulEqOrd Node where
  eq_of_compare {i j} h := by
    have eq : coordinates i = coordinates j := Std.LawfulEqOrd.eq_of_compare h
    cases i; cases j; simp [coordinates] at eq; simp [eq]; omega

abbrev Table := Std.TreeMap Node (Option P)
def read (m : Table) (i : Node) := m[i]?.getD (some [])

def credit (m : Table) (i : Node) (p : P) : Option Table :=
  let j := orient i
  match read m j with
  | none => none
  | some q => some (m.insert j (some (P.add p q)))

def distribute (t : P) : List Edge → Table → Option Table
  | [], m => some m
  | (p,i) :: xs, m =>
    if (P.trim p).isEmpty then distribute t xs m
    else match credit m i (P.mul p t) with
      | none => none
      | some m' => distribute t xs m'

def step (i : Node) (m : Table) : Option Table :=
  if master i then none
  else match m[i]?, rule i with
    | some (some p), some r =>
      let t := P.quotient p r.pivot
      if P.divides p r.pivot t then distribute t r.rhs (m.insert i none) else none
    | _, _ => none

def run : List Node → Table → Option Table
  | [], m => some m
  | i :: is, m => match step i m with
    | none => none
    | some m' => run is m'

def settled (i : Node) : Option P → Bool
  | none => true
  | some p => master i && (P.trim p).isEmpty

variable {K : Type} [Field K] (d : K) (J : Family K)

def worth (i : Node) : Option P → K
  | none => 0
  | some p => P.ev d p * atNode J i

def total : List (Node × Option P) → K
  | [] => 0
  | (i,x) :: xs => worth d J i x + total xs

def value (m : Table) := total d J m.toList

theorem total_perm {xs ys} (h : List.Perm xs ys) : total d J xs = total d J ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => cases x; simp only [total, ih]
  | swap x y _ => cases x; cases y; simp only [total]; grind
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem update_value (m : Table) (i : Node) (v : Option P) :
    value d J (m.insert i v) + worth d J i (read m i) = value d J m + worth d J i v := by
  unfold read value
  rw [total_perm _ _ Std.TreeMap.toList_insert_perm, total]
  cases h : m[i]? with
  | none =>
    have keep : m.toList.filter (fun x => decide ¬(i == x.1) = true) = m.toList := by
      apply List.filter_eq_self.mpr
      rintro ⟨j,q⟩ hj
      have ne : i ≠ j := by
        intro e
        subst j
        rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some, h] at hj
        contradiction
      simp [ne]
    rw [keep]
    simp only [Option.getD, worth, P.ev, Semiring.zero_mul]
    grind
  | some w =>
    have same : (m.insert i w).Equiv m := by
      apply Std.TreeMap.Equiv.of_forall_constGet?_eq
      intro j
      rw [Std.TreeMap.getElem?_insert]
      split
      · rename_i e
        have e := Std.LawfulEqOrd.eq_of_compare e
        exact e ▸ h.symm
      · rfl
    have old := total_perm d J (Std.TreeMap.equiv_iff_toList_perm.mp same)
    rw [total_perm _ _ Std.TreeMap.toList_insert_perm, total] at old
    simp only [Option.getD]
    grind

variable {d J} {G : Gamma K} {m m' : Table}

theorem credit_value (sym : Symmetry J) {i : Node} {p : P}
    (ok : credit m i p = some m') :
    value d J m' = value d J m + P.ev d p * atNode J i := by
  unfold credit at ok
  dsimp only at ok
  split at ok
  · contradiction
  · rename_i q look
    cases ok
    have eq := update_value d J m (orient i) (some (P.add p q))
    rw [look, worth, worth, P.ev_add, orient_eq sym] at eq
    grind

theorem distribute_value (sym : Symmetry J) (t : P) (xs : List Edge)
    (ok : distribute t xs m = some m') :
    value d J m' = value d J m + P.ev d t * linear d J xs := by
  induction xs generalizing m with
  | nil =>
    cases ok
    simp only [linear, Semiring.mul_zero, Semiring.add_zero]
  | cons x xs ih =>
    obtain ⟨p,i⟩ := x
    rw [distribute] at ok
    rw [linear]
    split at ok
    · rename_i hz
      have eq := ih ok
      rw [List.isEmpty_iff] at hz
      have z := (P.ev_trim d p).symm
      rw [hz, P.ev] at z
      grind
    · split at ok
      · contradiction
      · rename_i k cr
        have eq := credit_value (d := d) sym cr
        rw [P.ev_mul] at eq
        rw [ih ok, eq]
        grind

theorem step_value (g : P.Generic d) (laws : Laws d J G) (i : Node)
    (ok : step i m = some m') : value d J m' = value d J m := by
  unfold step at ok
  split at ok
  · contradiction
  split at ok
  · rename_i p r lookup use
    dsimp only at ok
    split at ok
    · rename_i check
      have eq := rule_valid laws use
      unfold Valid at eq
      have div := (P.divides_sound d g check).2
      have rem := update_value d J m i none
      simp only [read, lookup, Option.getD, worth] at rem
      rw [distribute_value laws.sym _ _ ok, ← eq]
      grind
    · contradiction
  · contradiction

theorem run_value (g : P.Generic d) (laws : Laws d J G) (is : List Node)
    (ok : run is m = some m') : value d J m' = value d J m := by
  induction is generalizing m with
  | nil => cases ok; rfl
  | cons i is ih =>
    rw [run] at ok
    split at ok
    · contradiction
    · rename_i _ st
      exact (ih ok).trans (step_value g laws i st)

theorem final_value (d : K) (J : Family K) (ok : m.toList.all (fun x => settled x.1 x.2) = true) : value d J m = 0 := by
  unfold value
  generalize m.toList = xs at *
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i,p⟩ := x
    simp only [List.all_cons, Bool.and_eq_true] at ok
    rw [total, ih ok.2]
    cases p with
    | none => simp only [worth, Semiring.add_zero]
    | some p =>
      have hz := ok.1
      simp only [settled, Bool.and_eq_true, List.isEmpty_iff] at hz
      rw [worth, ← P.ev_trim, hz.2, P.ev, Semiring.zero_mul, Semiring.add_zero]

end Cert
