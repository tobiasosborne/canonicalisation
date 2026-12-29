import Canon.Linear.Forms
import Canon.Quartic.Coordinates

/-!
# The two inclusions in a quotient certificate

A table specifies the image of each pivot column in terms of earlier,
free columns. Every assignment on the other columns extends to a model.
Conversely all the displayed substitutions have to follow from the
original equations. We keep these two proof obligations separate.
-/
namespace Canon.Linear
open QuarticCheck

abbrev Table := Std.HashMap Nat Row

def image (T : Table) (i : Nat) : Row := T[i]?.getD [(i, 1)]
def lift (T : Table) (f : Values) (i : Nat) := eval (image T i) f
def defect (T : Table) (i : Nat) (f : Values) := f i - lift T f i

def pivots (n : Nat) (T : Table) := (List.range n).filter fun i => T[i]?.isSome
def free (n : Nat) (T : Table) := (List.range n).filter fun i => T[i]?.isNone
def Bounded (n : Nat) (r : Row) := ∀ t ∈ r, t.1 < n

variable {n : Nat} {T U : Table} {S D : List Row} {i j : Nat} {r s : Row}

theorem mem_pivots : i ∈ pivots n T ↔ i < n ∧ T[i]? ≠ none := by simp [pivots]
theorem mem_free : i ∈ free n T ↔ i < n ∧ T[i]? = none := by simp [free]

theorem rank_nullity (n : Nat) (T : Table) : (pivots n T).length + (free n T).length = n := by
  let p := fun i : Nat => T[i]?.isSome
  have h := List.filter_append_perm p (List.range n)
  have e : (fun i : Nat => !p i) = (fun i : Nat => T[i]?.isNone) := by
    funext i; simp [p]
  simpa only [pivots, free, List.length_append, List.length_range, e, p] using h.length_eq

theorem lift_free (h : T[i]? = none) (f : Values) : lift T f i = f i := by
  simp [lift, image, h, Rat.add_zero]

theorem lift_pivot (h : T[i]? = some r) (f : Values) : lift T f i = eval r f := by
  simp [lift, image, h]

def Reduced (n : Nat) (T : Table) :=
  ∀ i r, T[i]? = some r → i < n ∧ ∀ t ∈ r, t.1 < i ∧ T[t.1]? = none

theorem Reduced.pivot (h : Reduced n T) (hi : T[i]? ≠ none) : i ∈ pivots n T := by
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hi
  exact mem_pivots.mpr ⟨(h i r hr).1, hi⟩

theorem Reduced.away (h : Reduced n T) (hi : T[i]? ≠ none) : lift T (unit i) = fun _ => 0 := by
  funext j
  cases e : T[j]? with
  | none =>
    rw [lift_free e]
    exact ite_eq_right fun (eq : i = j) => hi (eq.symm ▸ e)
  | some r =>
    rw [lift_pivot e]
    exact eval_zero fun t ht => ite_eq_right fun (eq : i = t.1) => hi (eq.symm ▸ ((h _ _ e).2 t ht).2)

theorem Reduced.defect_unit (h : Reduced n T) (hi : T[i]? ≠ none) (j : Nat) :
    defect T j (unit i) = if i = j then 1 else 0 := by
  simp [defect, h.away hi, unit]; grind

/-- Independently checkable upper and lower bounds. -/
structure Exact (n : Nat) (S : List Row) (T : Table) : Prop where
  shape : Reduced n T
  models : ∀ f, Models S (lift T f)
  derived : ∀ i, Span S (defect T i)

namespace Exact

theorem fixed (h : Exact n S T) {f : Values} (hf : Models S f) : lift T f = f := by
  funext i
  have e : f i - lift T f i = 0 := (h.derived i).vanish hf
  grind

/-- Equality in the *generated* span, for arbitrary inputs, including
ones that are neither sorted nor collected. -/
theorem equivalent (h : Exact n S T) (r s : Row) :
    Equivalent S r s ↔ ∀ f, eval r (lift T f) = eval s (lift T f) := by
  constructor
  · intro e f
    have z : eval r (lift T f) - eval s (lift T f) = 0 := Span.vanish e (h.models f)
    grind
  · intro e
    have a := Span.replace (S := S) (r := r) (u := lift T) fun t _ => h.derived t.1
    have b := Span.replace (S := S) (r := s) (u := lift T) fun t _ => h.derived t.1
    refine Eq.mp (congrArg (Span S) ?_) (a.sub b)
    funext f
    rw [e]; grind

theorem consequence (h : Exact n S T) (r s : Row) :
    Equivalent S r s ↔ ∀ f, Models S f → eval r f = eval s f := by
  rw [h.equivalent]
  constructor
  · intro e f hf
    simpa only [h.fixed hf] using e f
  · exact fun e f => e _ (h.models f)

/-- A combination of free columns cannot vanish unless every coefficient
does. This works over any finite set of free columns. -/
theorem independent (h : Exact n S T) (hr : ∀ t ∈ r, T[t.1]? = none)
    (e : Span S (eval r)) (i : Nat) : coeff r i = 0 :=
  (eval_congr (r := r) (f := unit i) (g := lift T (unit i)) fun t ht =>
    (lift_free (hr t ht) _).symm).trans (e.vanish (h.models _))

/-- The order on columns also determines which columns disappear.
A purported extra pivot is seen by the other table's unit model. -/
theorem pivot_unique {m : Nat} (h : Exact n S T) (k : Exact m D U)
    (inc : ∀ a, Span S a → Span D a) (hi : T[i]? ≠ none) : U[i]? ≠ none := by
  intro free_i
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hi
  let f := lift U (unit i)
  have z : f i - lift T f i = 0 := (inc _ (h.derived i)).vanish (k.models _)
  have one : f i = 1 := by unfold f; rw [lift_free free_i]; simp [unit]
  have zero : eval r f = 0 := by
    refine eval_zero fun t ht => ?_
    have lt := ((h.shape _ _ hr).2 t ht).1
    unfold f
    cases e : U[t.1]? with
    | none => rw [lift_free e]; exact ite_eq_right (by omega)
    | some s =>
      rw [lift_pivot e]
      exact eval_zero fun v hv => ite_eq_right (by
        have := ((k.shape _ _ e).2 v hv).1
        omega)
  rw [one, lift_pivot hr, zero] at z
  grind

theorem canonical (h : Exact n S T) (k : Exact n D U)
    (same : ∀ a, Span S a ↔ Span D a) : lift T = lift U := by
  funext f i
  have model : Models S (lift U f) := fun _ hr =>
    ((same _).mp (.row hr)).vanish (k.models f)
  have agrees (j : Nat) (hj : T[j]? = none) : lift U f j = f j := by
    apply lift_free
    exact Classical.byContradiction fun hj' =>
      k.pivot_unique h (fun a => (same a).mpr) hj' hj
  cases e : T[i]? with
  | none => rw [lift_free e, agrees i e]
  | some r =>
    conv => rhs; rw [← h.fixed model]
    rw [lift_pivot e, lift_pivot e]
    exact eval_congr fun t ht => (agrees t.1 ((h.shape i r e).2 t ht).2).symm

end Exact
end Canon.Linear
