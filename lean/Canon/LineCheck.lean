import Canon.ScalarLine
import Canon.Quartic.Coordinates
import Canon.QuarticCheck.Count
import Canon.Turn

/-!
# Scalar equations on a graph

A vertex either names a parent edge or is a root. At a root an optional
edge exhibits inconsistent transport anywhere in that component. Checking
this forest suffices to classify *every* solution of the original system.
The phase action may be purely formal, or multiplication in a field.
-/

namespace Canon.LineCheck

open Lean.Grind

structure Edge (n : Nat) (P : Type) where
  src : Fin n
  dst : Fin n
  shift : P
  deriving Repr, DecidableEq

structure Node (n : Nat) (P : Type) where
  root : Fin n
  depth : Nat
  phase : P
  witness : Option Nat
  deriving Repr, DecidableEq

abbrev Forest (n : Nat) (P : Type) := Fin n → Node n P

variable {n : Nat} {P V : Type} [IntModule P]
  {E : Array (Edge n P)} {t : Forest n P}

def lookup (E : Array (Edge n P)) (t : Forest n P) (i : Fin n) : Option (Edge n P) :=
  (t i).witness.bind fun k => E[k]?

abbrev Fits (t : Forest n P) (e : Edge n P) : Prop :=
  (t e.dst).phase = (t e.src).phase + e.shift

abbrev Parent (t : Forest n P) (i : Fin n) (e : Edge n P) : Prop :=
  Fits t e ∧ ((e.src = i ∧ (t e.dst).depth + 1 = (t i).depth) ∨
    (e.dst = i ∧ (t e.src).depth + 1 = (t i).depth))

abbrev Bad (t : Forest n P) (i : Fin n) (e : Edge n P) : Prop :=
  (t e.src).root = i ∧ ¬Fits t e

abbrev Good (t : Forest n P) (e : Edge n P) : Prop :=
  (t e.src).root = (t e.dst).root ∧
    ((t (t e.src).root).witness ≠ none ∨ Fits t e)

def Local (E : Array (Edge n P)) (t : Forest n P) (i : Fin n) : Prop :=
  (t i).root ≤ i ∧ (t (t i).root).root = (t i).root ∧
  if (t i).root = i then
    (t i).depth = 0 ∧ (t i).phase = 0 ∧
    ((t i).witness = none ∨ ∃ e, lookup E t i = some e ∧ Bad t i e)
  else
    ∃ e, lookup E t i = some e ∧ Parent t i e

structure Valid (E : Array (Edge n P)) (t : Forest n P) : Prop where
  vertex : ∀ i, Local E t i
  edge : ∀ e ∈ E, Good t e

def checkNode [DecidableEq P] (E : Array (Edge n P)) (t : Forest n P) (i : Fin n) : Bool :=
  decide ((t i).root ≤ i) && (decide ((t (t i).root).root = (t i).root) &&
    if (t i).root = i then
      decide ((t i).depth = 0) && (decide ((t i).phase = 0) &&
        (decide ((t i).witness = none) || (lookup E t i).any (fun e => decide (Bad t i e))))
    else (lookup E t i).any (fun e => decide (Parent t i e)))

/-- The caller supplies the graph independently of the untrusted forest. -/
def check [DecidableEq P] (E : Array (Edge n P)) (t : Forest n P) : Bool :=
  (List.finRange n).all (checkNode E t) && E.all (fun e => decide (Good t e))

theorem checkNode_iff [DecidableEq P] (i : Fin n) :
    checkNode E t i = true ↔ Local E t i := by
  unfold checkNode Local
  split <;> simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Option.any_eq_true]

theorem check_iff [DecidableEq P] : check E t = true ↔ Valid E t := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, checkNode_iff,
    true_implies, Array.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨v, e⟩
    refine ⟨v, fun a ha => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp ha
    exact e i hi
  · exact fun h => ⟨h.vertex, fun i hi => h.edge _ (Array.getElem_mem hi)⟩

omit [IntModule P] in
theorem lookup_mem {i : Fin n} {e : Edge n P} (h : lookup E t i = some e) : e ∈ E := by
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp h
  exact Array.mem_of_getElem? eq

/-- A root with no obstruction. -/
abbrev Live (t : Forest n P) (i : Fin n) : Prop :=
  (t i).root = i ∧ (t i).witness = none

def roots (t : Forest n P) : List (Fin n) :=
  (List.finRange n).filter fun i => decide (Live t i)

omit [IntModule P] in
theorem mem_roots {i : Fin n} : i ∈ roots t ↔ Live t i := by
  simp [roots, List.mem_finRange]

/-- A free action away from a distinguished zero. -/
structure Scale (P V : Type) [IntModule P] [Zero V] where
  act : P → V → V
  one : ∀ v, act 0 v = v
  add : ∀ p q v, act (p+q) v = act q (act p v)
  zero : ∀ p, act p 0 = 0
  separate : ∀ p q v, act p v = act q v → p = q ∨ v = 0

variable [Zero V] (L : Scale P V)

def Solutions (E : Array (Edge n P)) (v : Fin n → V) : Prop :=
  ∀ e ∈ E, v e.dst = L.act e.shift (v e.src)

theorem Scale.cancel {p : P} {u v : V} (h : L.act p u = L.act p v) : u = v := by
  have eq := congrArg (L.act (-p)) h
  rw [← L.add, ← L.add, show p + -p = 0 by grind, L.one, L.one] at eq
  exact eq

namespace Valid
variable (h : Valid E t)
include h

theorem idempotent (i : Fin n) : (t (t i).root).root = (t i).root :=
  (h.vertex i).2.1

theorem anchor {i : Fin n} (r : (t i).root = i) :
    (t i).depth = 0 ∧ (t i).phase = 0 ∧
    ((t i).witness = none ∨ ∃ e, lookup E t i = some e ∧ Bad t i e) := by
  simpa only [ite_eq_left r] using (h.vertex i).2.2

theorem child {i : Fin n} (r : (t i).root ≠ i) :
    ∃ e ∈ E, Parent t i e := by
  have v := (h.vertex i).2.2
  rw [ite_eq_right r] at v
  obtain ⟨e, he, hp⟩ := v
  exact ⟨e, lookup_mem he, hp⟩

/-- All solutions, including zero solutions, propagate along the tree. -/
theorem along {v : Fin n → V} (sol : Solutions L E v) (i : Fin n) :
    v i = L.act (t i).phase (v (t i).root) := by
  induction d : (t i).depth using Nat.strongRecOn generalizing i with
  | ind d ih =>
    by_cases root : (t i).root = i
    · rw [root, (h.anchor root).2.1, L.one]
    obtain ⟨e, he, fit, parent⟩ := h.child root
    have same := (h.edge e he).1
    have law := sol e he
    unfold Fits at fit
    rcases parent with ⟨rfl, lt⟩ | ⟨rfl, lt⟩
    · apply L.cancel (p := e.shift)
      rw [← law, ih (t e.dst).depth (by omega) e.dst rfl, fit, same, L.add]
    · rw [law, ih (t e.src).depth (by omega) e.src rfl, fit, same, L.add]

theorem killed {v : Fin n → V} (sol : Solutions L E v) {r : Fin n}
    (root : (t r).root = r) (bad : (t r).witness ≠ none) : v r = 0 := by
  obtain ⟨e, hit, eq, conflict⟩ := (h.anchor root).2.2.resolve_left bad
  have he := lookup_mem hit
  have law := sol e he
  rw [h.along L sol e.dst, h.along L sol e.src, ← (h.edge e he).1, eq, ← L.add] at law
  exact (L.separate _ _ _ law).resolve_left conflict

/-- Recover a vector from free root values only. -/
def extend (t : Forest n P) (q : {i // Live t i} → V) (i : Fin n) : V :=
  if ok : Live t (t i).root then L.act (t i).phase (q ⟨(t i).root, ok⟩) else 0

theorem sound (q : {i // Live t i} → V) : Solutions L E (extend L t q) := by
  intro e he
  obtain ⟨same, ok⟩ := h.edge e he
  unfold extend
  simp only [← same]
  split
  next live =>
    have fit : (t e.dst).phase = (t e.src).phase + e.shift :=
      ok.resolve_left (fun bad => bad live.2)
    rw [fit, L.add]
  next => rw [L.zero]

theorem free (q : {i // Live t i} → V) (r : {i // Live t i}) :
    extend L t q r.val = q r := by
  have eq := r.property.1
  have live : Live t (t r.val).root := eq.symm ▸ r.property
  rw [extend, dite_eq_left live, (h.anchor eq).2.1, L.one]
  exact congrArg q (Subtype.ext eq)

/-- Extension and restriction are inverse, with no arbitrary pivot choices. -/
theorem unique {v : Fin n → V} (sol : Solutions L E v)
    {q : {i // Live t i} → V} (reads : ∀ i, v i.val = q i) : v = extend L t q := by
  funext i
  rw [h.along L sol i, extend]
  split
  next live => rw [reads ⟨_, live⟩]
  next absent =>
    have bad : (t (t i).root).witness ≠ none := fun ok => absent ⟨h.idempotent i, ok⟩
    rw [h.killed L sol (h.idempotent i) bad, L.zero]

end Valid

/-! ## Exact interpretation without any field assumption -/

inductive Value (P : Type) where
  | zero
  | unit (phase : P)
  deriving DecidableEq, Repr

instance : Zero (Value P) := ⟨.zero⟩

def formal (P : Type) [IntModule P] : Scale P (Value P) where
  act p v := match v with
    | .zero => .zero
    | .unit q => .unit (q+p)
  one v := by
    cases v with
    | zero => rfl
    | unit a => exact congrArg Value.unit (show a + 0 = a by grind)
  add p q v := by
    cases v with
    | zero => rfl
    | unit a => exact congrArg Value.unit (show a + (p+q) = a+p+q by grind)
  zero _ := rfl
  separate p q v h := by
    cases v with
    | zero => exact Or.inr rfl
    | unit r =>
      change Value.unit (r+p) = Value.unit (r+q) at h
      grind

/-- Absence of a live root is equivalent to being zero in every formal
solution. The converse constructs a nonzero value, without using a complex
embedding of the group of turns. -/
theorem forced [DecidableEq P] (ok : check E t) (i : Fin n) :
    (∀ v, Solutions (formal P) E v → v i = 0) ↔ ¬Live t (t i).root := by
  have h := check_iff.mp ok
  constructor
  · intro z live
    have eq := z _ (h.sound (formal P) fun _ => .unit 0)
    rw [Valid.extend, dite_eq_left live] at eq
    change Value.unit (0+(t i).phase) = Value.zero at eq
    contradiction
  · intro absent v sol
    have bad : (t (t i).root).witness ≠ none := fun p => absent ⟨h.idempotent i, p⟩
    rw [h.along _ sol, h.killed _ sol (h.idempotent i) bad, Scale.zero]

/-! ## A basis over a field with faithful phase character -/

structure Character (P R : Type) [IntModule P] [Field R] where
  weight : P → R
  one : weight 0 = 1
  add : ∀ p q, weight (p+q) = weight p * weight q
  faithful : Function.Injective weight

variable {R : Type} [Field R] (χ : Character P R)

def Character.scale : Scale P R where
  act p v := χ.weight p * v
  one v := by rw [χ.one]; grind
  add p q v := by rw [χ.add]; grind
  zero p := by grind
  separate p q v eq := by
    by_cases zero : v = 0
    · exact .inr zero
    have inv := Field.mul_inv_cancel zero
    left
    apply χ.faithful
    change χ.weight p * v = χ.weight q * v at eq
    calc
      _ = χ.weight p * (v * v⁻¹) := by rw [inv]; grind
      _ = χ.weight q * (v * v⁻¹) := by grind
      _ = _ := by rw [inv]; grind

open Quartic.Compact QuarticCheck

theorem subspace (E : Array (Edge n P)) : Subspace (Solutions χ.scale E) where
  zero := fun e _ => (χ.scale.zero e.shift).symm
  add {f g} a b e he := by
    simp only [a e he, b e he, Character.scale]
    grind
  smul q {f} a e he := by
    simp only [a e he, Character.scale]
    grind

theorem coordinates [DecidableEq P] (ok : check E t) :
    Coordinates (Solutions χ.scale E) (fun i : {i // Live t i} => fun v => v i.val) := by
  have h := check_iff.mp ok
  intro q
  exact ⟨_, h.sound χ.scale q, h.free χ.scale q, fun _ sol => h.unique χ.scale sol⟩

/-- The reported number of free roots is the exact dimension, witnessed by
a basis of solutions and independence. -/
theorem dimension [DecidableEq P] (ok : check E t) :
    HasDim (Solutions χ.scale E) (roots t).length := by
  have size := QuarticCheck.Size.listed (P := Live t)
    ((List.nodup_finRange n).filter (fun i => decide (Live t i))) (fun _ => mem_roots)
  obtain ⟨xs, dis, all, len⟩ := QuarticCheck.Size.enumerate size
  change xs.length = (roots t).length at len
  rw [← len]
  exact (coordinates χ ok).dim (subspace χ E) (fun _ => ⟨fun _ _ => rfl,
    fun _ _ => rfl⟩) dis all

/-! ## Kernel examples -/

open Torus (Turn)

private def edge (p : Turn) : Edge 2 Turn := ⟨0, 1, p⟩
private def pair (w : Option Nat) : Forest 2 Turn :=
  fun i => if i = 0 then ⟨0, 0, 0, w⟩ else ⟨0, 1, Turn.minus, some 0⟩

theorem pair_survives : check #[edge Turn.minus] (pair none) = true ∧
    roots (pair none) = [0] := by decide +kernel

theorem pair_killed : check #[edge Turn.minus, edge 0] (pair (some 1)) = true ∧
    roots (pair (some 1)) = [] := by decide +kernel

theorem lying : check #[edge Turn.minus] (pair (some 0)) = false ∧
    check #[edge Turn.minus, edge 0] (pair none) = false := by decide +kernel

end Canon.LineCheck
