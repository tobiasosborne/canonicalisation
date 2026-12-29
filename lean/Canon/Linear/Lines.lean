import Canon.Linear.Descent

/-!
# Scalar lines with equations across orbits

Representatives with a nontrivial loop are deleted. The other
representatives receive distinct column names. A list of extra
identities needs no closure under the group and may couple any sites.
-/
namespace Canon.Linear

open Coefficients Composition Chain Skeleton

universe u v
variable {G : Type u} {X : Type v} {K : Group G} {A : RightAction K X} {H : G → Prop}
  (L : Line A H Rat) (C : Section A H)

/-- The dependency on the action and character is explicit. No arbitrary
quotient by candidate stabilisers or unchecked choice of sign. -/
structure Columns where
  code : Site C → Option Nat
  dead : ∀ c, code c = none ↔ L.blocked c.val
  unique : ∀ c d i, code c = some i → code d = some i → c = d

def weight (q : Rat) (x : Term L.fibres) : Term L.fibres := ⟨x.1, q * x.2⟩

namespace Columns
variable {L C} (B : Columns L C)

def encode (t : AtSite L.fibres C) : Row :=
  match B.code t.1 with
  | none => []
  | some i => [(i,t.2)]

theorem linear : LinearOn (send C) B.encode (weight L) := by
  intro q t g
  obtain ⟨x,a⟩ := t
  cases h : B.code (centre C x) <;>
    simp [encode, send, weight, h, Line.fibres] <;> grind

/-- The coefficient of a named column is exactly the sum in the scalar
line at that site, including every transport weight. -/
theorem coordinate [DecidableEq (Site C)] {c : Site C} {i : Nat} (hc : B.code c = some i)
    (x : List (AtSite L.fibres C)) :
    coeff (project B.encode x) i =
      Coefficients.read id (x.flatMap (pick C (F := L.fibres) c)) := by
  induction x with
  | nil => rfl
  | cons t x ih =>
    obtain ⟨d,a⟩ := t
    unfold coeff project at ih ⊢
    rw [List.flatMap_cons, eval_append, ih, List.flatMap_cons, read_append]
    by_cases h : d = c
    · subst d; simp [pick, encode, hc, unit, Coefficients.read]
    · cases e : B.code d with
      | none => simp [pick, encode, e, h, Coefficients.read]
      | some j =>
        have ne : i ≠ j := fun eq => h (B.unique d c j e (eq ▸ hc))
        simp [pick, encode, e, h, Coefficients.read, unit, ne, Rat.add_zero]

theorem unused {i : Nat} (absent : ¬∃ c, B.code c = some i) (x : List (AtSite L.fibres C)) :
    coeff (project B.encode x) i = 0 := by
  refine eval_zero fun t ht => ?_
  obtain ⟨a, _, mem⟩ := List.mem_flatMap.mp ht
  cases e : B.code a.1 with
  | none => simp [encode, e] at mem
  | some j =>
    have ne : i ≠ j := fun eq => absent ⟨_, eq.symm ▸ e⟩
    simp [encode, e] at mem
    subst t
    simp [unit, ne]

def transport (x : List (Term L.fibres)) := project B.encode (x.map (send C))

theorem original (S : IsSubgroup K H) (x y : List (Term L.fibres)) :
    (whole L.equations).Equal x y ↔ eval (B.transport x) = eval (B.transport y) := by
  classical
  rw [L.equal_iff C S]
  constructor
  · intro h
    apply coeff_ext
    intro i
    by_cases used : ∃ c, B.code c = some i
    · obtain ⟨c,hc⟩ := used
      have live : ¬ L.blocked c.val := fun e => by have := (B.dead c).mpr e; grind
      rw [transport, transport, B.coordinate hc, B.coordinate hc]
      exact (h c).resolve_left live
    · rw [transport, transport, B.unused used, B.unused used]
  · intro e c
    cases hc : B.code c with
    | none => exact .inl ((B.dead c).mp hc)
    | some i =>
      right
      rw [Line.sumAt, Line.sumAt, ← B.coordinate hc, ← B.coordinate hc, coeff, coeff]
      exact congrFun e (unit i)

/-- The same coordinates on the reduced presentation. The path chosen
at a representative may itself be a nonidentity loop. -/
theorem faithful (S : IsSubgroup K H) : Faithful (reduced L.equations C) B.encode := by
  intro x y
  have trip (z : List (AtSite L.fibres C)) :
      eval (project B.encode z) = eval (B.transport (z.map (forget C))) := by
    -- Apply the scalar criterion on the site sublists directly.
    classical
    have e := round_trip_site L.equations C z
    apply coeff_ext
    intro i
    unfold transport
    by_cases used : ∃ c, B.code c = some i
    · obtain ⟨c,hc⟩ := used
      have live : ¬ L.blocked c.val := fun h => by have := (B.dead c).mpr h; grind
      rw [B.coordinate hc, B.coordinate hc]
      exact (L.survive C c live _ _).mp (e.expand _ (pick_rule L.equations C c))
    · rw [B.unused used, B.unused used]
  rw [trip x, trip y, ← B.original S]
  constructor
  · exact Presentation.Equal.map _ (forget_rule L.equations C)
  · intro h
    exact (round_trip_site L.equations C x).trans
      ((h.map _ (send_rule L.equations C S)).trans (round_trip_site L.equations C y).symm)

theorem mixed_iff (S : IsSubgroup K H) (D : List (List (Term L.fibres)))
    {n : Nat} {T : Table} (ok : Exact n (D.map B.transport) T) (x y : List (Term L.fibres)) :
    ((whole L.equations).impose (homogeneous (weight L) D)).Equal x y ↔
      ∀ i, coeff (normal T (B.transport x)) i = coeff (normal T (B.transport y)) i :=
  mixed L.equations C S B.encode (B.faithful S) _ B.linear D ok x y

end Columns
end Canon.Linear
