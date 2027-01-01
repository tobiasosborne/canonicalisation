import Flow

/-! Binding the original unsorted list and the three claimed rational
functions. The only hint is a schedule and a nonzero common scale. -/
set_option autoImplicit false
namespace Cert
open Lean.Grind
attribute [local instance] Ring.intCast

structure Fraction where
  num : P
  den : P
  deriving Repr

abbrev Term := Fraction × Node

structure Claim where
  count : Nat
  t : Fraction
  m : Fraction
  n : Fraction
  deriving Repr

def Claim.terms (c : Claim) : List Term := [(c.t,T), (c.m,M), (c.n,N)]

/-- Large lists reuse a small number of different denominators. -/
abbrev Quotients := Std.TreeMap P P

def prepare (scale : P) (xs : List Term) : Quotients :=
  xs.foldl (fun (q : Quotients) x =>
    let b := x.1.den
    if q.contains b then q else q.insert b (P.quotient scale b)) ∅

def load (q : Quotients) (sign : Int) : List Term → Table → Option Table
  | [], m => some m
  | (x,i) :: xs, m =>
    if i.s ≠ 0 ∨ x.num = [] ∨ x.den = [] then none
    else match q[x.den]? with
      | none => none
      | some t => match credit m i (P.mul (P.scale sign x.num) t) with
        | none => none
        | some m' => load q sign xs m'

def replay (scale : P) (steps : List Node) (xs : List Term) (c : Claim) : Bool :=
  if scale.trim.isEmpty || c.count != xs.length then false
  else
    let q := prepare scale (c.terms ++ xs)
    if !q.toList.all (fun x => P.divides scale x.1 x.2) then false
    else match load q (-1) c.terms ∅ with
      | none => false
      | some init => match load q 1 xs init with
        | none => false
        | some start => match run steps start with
          | none => false
          | some finish => finish.toList.all (fun x => settled x.1 x.2)

variable {K : Type} [Field K] (d : K) (J : Family K)

def summed : List Term → K
  | [] => 0
  | (x,i) :: xs => P.ev d x.num / P.ev d x.den * atNode J i + summed xs

variable {d J} {scale : P} {q : Quotients}

theorem load_value (g : P.Generic d)
    (checked : q.toList.all (fun x => P.divides scale x.1 x.2) = true) (sign : Int) (xs : List Term) {m m' : Table}
    (ok : load q sign xs m = some m') :
    value d J m' = value d J m + P.ev d scale * ↑sign * summed d (pull J) xs := by
  induction xs generalizing m with
  | nil =>
    cases ok
    simp only [summed, Semiring.mul_zero, Semiring.add_zero]
  | cons x xs ih =>
    obtain ⟨x,i⟩ := x
    rw [load] at ok
    split at ok
    · contradiction
    split at ok
    · contradiction
    rename_i t lookup
    have mem := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr lookup
    have exactDiv := List.all_eq_true.mp checked _ mem
    obtain ⟨nz, div⟩ := P.divides_sound d g exactDiv
    change P.ev d x.den * P.ev d t = P.ev d scale at div
    have weight : P.ev d x.num * P.ev d t =
        P.ev d scale * (P.ev d x.num / P.ev d x.den) := by
      rw [← div, Field.div_eq_mul_inv]
      have inv := Field.mul_inv_cancel nz
      grind
    split at ok
    · contradiction
    · rename_i _ cr
      rw [ih ok, credit_value cr, P.ev_mul, P.ev_scale, summed]
      grind

theorem terminals (d : K) (J : Family K) (steps : List Node) (c : Claim) :
    summed d (pull (forward d J steps)) c.terms = summed d J c.terms := by
  have fix : ∀ i, master i = true → orient i = i →
      atNode (pull (forward d J steps)) i = atNode J i := by
    intro i hm h
    change atNode (forward d J steps) (orient i) = _
    rw [h, forward_master steps i hm]
  simp only [Claim.terms, summed, fix T (by decide) (by decide),
    fix M (by decide) (by decide), fix N (by decide) (by decide)]

theorem replay_result (g : P.Generic d) (J : Family K)
    {steps : List Node} {xs : List Term} {c : Claim} (ok : replay scale steps xs c = true) :
    c.count = xs.length ∧
    (∃ start finish, run steps start = some finish) ∧
    summed d (pull (forward d J steps)) xs = summed d J c.terms := by
  unfold replay at ok
  split at ok
  · contradiction
  rename_i h
  simp only [Bool.or_eq_true, List.isEmpty_iff, bne_iff_ne, _root_.not_or, not_not] at h
  dsimp only at ok
  split at ok
  · contradiction
  rename_i checked
  simp only [Bool.not_eq_true', Bool.not_eq_false] at checked
  split at ok
  · contradiction
  rename_i init cOk
  split at ok
  · contradiction
  rename_i start inputOk
  split at ok
  · contradiction
  rename_i finish flowOk
  refine ⟨h.2, ⟨start, finish, flowOk⟩, cancel (g scale h.1) ?_⟩
  have eq := final_value d J ok
  rw [run_value g steps flowOk, load_value g checked 1 xs inputOk,
      load_value g checked (-1) c.terms cOk, terminals] at eq
  have empty : value d (forward d J steps) ∅ = 0 := rfl
  rw [empty, Ring.intCast_neg, Ring.intCast_one] at eq
  grind

/-- No analytic hypotheses: forward substitution on the actual rows
gives the claimed answer for *every* assignment of the terminal values.
Taking the three coordinate assignments isolates each rational weight. -/
theorem replay_channels (g : P.Generic d) (J : Family K)
    {steps : List Node} {xs : List Term} {c : Claim} (ok : replay scale steps xs c = true) :
    summed d (pull (forward d J steps)) xs = summed d J c.terms :=
  (replay_result g J ok).2.2

/-- Acceptance binds every input occurrence and the three named output
channels. No row, lookup or weight is a hypothesis of this theorem. -/
theorem replay_sound {G : Gamma K} (g : P.Generic d) (laws : Laws d J G)
    {steps : List Node} {xs : List Term} {c : Claim} (ok : replay scale steps xs c = true) :
    c.count = xs.length ∧ summed d J xs = summed d J c.terms := by
  obtain ⟨count, ⟨_,_,flowOk⟩, eq⟩ := replay_result g J ok
  rw [forward_eq g laws steps flowOk, pull_eq laws.sym] at eq
  exact ⟨count,eq⟩

end Cert
