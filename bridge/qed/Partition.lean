import Canon.QEDChords.Replay
import Canon.Tokens
import Diagram

/-!
# From the library's circles to a weighted sum over its representatives

`Canon.QEDChords.Replay` proves that an accepted stream lists every directed
circle with named photons once. `Labelled.reuse` regroups a sum. Here a
Boolean check on a list of words, a list of moves and a list of weighted
representatives supplies what the second theorem needs from the first.

The integrand is an arbitrary function `f`. That it takes one value on each
class is a hypothesis of every theorem that mentions it.
-/

set_option autoImplicit false

namespace Bridge
open Canon Canon.QEDGraph Canon.QEDChords

attribute [local instance] Lean.Grind.Semiring.natCast

section Sum
variable {R : Type} [Lean.Grind.CommRing R]
open Labelled (total)

theorem total_map {β γ : Type} (f : β → R) (g : γ → β) (l : List γ) :
    total f (l.map g) = total (fun x => f (g x)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, total, ih]

theorem total_congr {β : Type} {f g : β → R} {l : List β} (h : ∀ x ∈ l, f x = g x) :
    total f l = total g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [total, total, h a (by simp), ih fun x hx => h x (by simp [hx])]

theorem total_one {β : Type} (l : List β) : total (fun _ => (1:R)) l = (l.length : R) := by
  induction l with
  | nil => simp only [total, List.length_nil]; grind
  | cons a l ih => rw [total, ih, List.length_cons]; grind

theorem total_mul {β : Type} (a : R) (f : β → R) (l : List β) :
    total (fun x => a * f x) l = a * total f l := by
  induction l with
  | nil => simp only [total]; grind
  | cons x l ih => rw [total, total, ih]; grind

end Sum

section Orbits

variable {α : Type} [DecidableEq α]

/-- The distinct images of `x`. -/
def orbit (moves : List (α → α)) (x : α) : List α := (moves.map (· x)).eraseDups

theorem mem_orbit {moves : List (α → α)} {x y : α} :
    y ∈ orbit moves x ↔ ∃ m ∈ moves, m x = y := by
  simp [orbit, List.mem_eraseDups]

/-- A representative, the size of its class and the number of moves fixing it. -/
structure Class (α : Type) where
  rep : α
  weight : Nat
  fixers : Nat

/-- The classes are exactly the orbits, with the stated sizes and stabilisers. -/
structure Exact (moves : List (α → α)) (xs : List α) (cs : List (Class α)) : Prop where
  distinct : xs.Nodup
  cover : (cs.flatMap fun c => orbit moves c.rep).Perm xs
  here : ∀ c ∈ cs, c.rep ∈ orbit moves c.rep
  closed : ∀ c ∈ cs, ∀ x ∈ orbit moves c.rep, ∀ m ∈ moves, m x ∈ orbit moves c.rep
  weight : ∀ c ∈ cs, c.weight = (orbit moves c.rep).length
  fixers : ∀ c ∈ cs, c.fixers = (moves.filter fun m => m c.rep = c.rep).length
  index : ∀ c ∈ cs, c.weight * c.fixers = moves.length

def exact (moves : List (α → α)) (xs : List α) (cs : List (Class α)) : Bool :=
  decide xs.Nodup && decide ((cs.flatMap fun c => orbit moves c.rep).Perm xs) &&
  cs.all fun c =>
    let o := orbit moves c.rep
    decide (c.rep ∈ o) && (o.all fun x => moves.all fun m => decide (m x ∈ o)) &&
    decide (c.weight = o.length) &&
    decide (c.fixers = (moves.filter fun m => m c.rep = c.rep).length) &&
    decide (c.weight * c.fixers = moves.length)

variable {moves : List (α → α)} {xs : List α} {cs : List (Class α)}

theorem exact_iff : exact moves xs cs = true ↔ Exact moves xs cs := by
  simp only [exact, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    exact ⟨a, b, fun c hc => (h c hc).1.1.1.1, fun c hc => (h c hc).1.1.1.2,
      fun c hc => (h c hc).1.1.2, fun c hc => (h c hc).1.2, fun c hc => (h c hc).2⟩
  · rintro ⟨a, b, c, d, e, f, g⟩
    exact ⟨⟨a, b⟩, fun x hx => ⟨⟨⟨⟨c x hx, d x hx⟩, e x hx⟩, f x hx⟩, g x hx⟩⟩

/-- Any number of moves, in any order. -/
inductive Linked (moves : List (α → α)) (x : α) : α → Prop
  | refl : Linked moves x x
  | step {y : α} {m : α → α} : Linked moves x y → m ∈ moves → Linked moves x (m y)

namespace Exact

variable (h : Exact moves xs cs)
include h

/-- A class holds everything its representative can be moved to, and no more. -/
theorem linked {c : Class α} (hc : c ∈ cs) {x : α} :
    Linked moves c.rep x ↔ x ∈ orbit moves c.rep := by
  constructor
  · intro l
    induction l with
    | refl => exact h.here c hc
    | step _ hm ih => exact h.closed c hc _ ih _ hm
  · intro hx
    obtain ⟨m, hm, rfl⟩ := mem_orbit.mp hx
    exact .step .refl hm

theorem mem (x : α) : x ∈ xs ↔ ∃ c ∈ cs, x ∈ orbit moves c.rep := by
  rw [← h.cover.mem_iff, List.mem_flatMap]

/-- No object can be moved into two classes, so none was split. -/
theorem separate : cs.Pairwise fun a b =>
    ∀ x, ¬ (Linked moves a.rep x ∧ Linked moves b.rep x) := by
  have nd := h.cover.nodup_iff.mpr h.distinct
  rw [List.Nodup, List.pairwise_flatMap] at nd
  refine nd.2.imp_of_mem fun {a b} ha hb ne x ⟨p, q⟩ => ?_
  exact ne x ((h.linked ha).mp p) x ((h.linked hb).mp q) rfl

/-- The weights add up to the number of objects. -/
theorem mass : (cs.map Class.weight).sum = xs.length := by
  rw [← h.cover.length_eq, List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left h.weight)

end Exact

/-- Invariance under each single move gives one value on each class. -/
theorem constant_of_invariant {β : Type} (h : Exact moves xs cs) (f : α → β)
    (invariant : ∀ x ∈ xs, ∀ m ∈ moves, f (m x) = f x) :
    ∀ c ∈ cs, ∀ x ∈ orbit moves c.rep, f x = f c.rep := by
  intro c hc x hx
  obtain ⟨m, hm, rfl⟩ := mem_orbit.mp hx
  exact invariant _ ((h.mem _).mpr ⟨c, hc, h.here c hc⟩) m hm

section Sum
variable {R : Type} [Lean.Grind.CommRing R]
open Labelled (total)

/-- A function with one value on each class is summed by evaluating it once
per class and multiplying by the class size. -/
theorem weighted_sum (h : Exact moves xs cs) (f : α → R)
    (constant : ∀ c ∈ cs, ∀ x ∈ orbit moves c.rep, f x = f c.rep) :
    total f xs = total (fun c => (c.weight : R) * f c.rep) cs := by
  have e := Labelled.reuse f xs (cs.map fun c => (c.rep, orbit moves c.rep))
    (by rw [List.flatMap_map]; exact h.cover)
    (by
      intro g hg
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
      exact constant c hc)
  rw [e, total_map]
  exact total_congr fun c hc => by rw [total_one, h.weight c hc]

end Sum
end Orbits

/-! ## Words and diagrams -/

/- Use the library's `Canon.Word`, a list of letters. Letters below `P` are
external photons. Larger letters name the internal photons and occur twice
each. The word is read along the arrows. -/

/-- Start at photon zero and name the internal photons as they appear. -/
def normal (P : Nat) (w : Word) : Word :=
  let i := w.idxOf 0
  let r := w.drop i ++ w.take i
  let inner := (r.filter (P ≤ ·)).eraseDups
  r.map fun a => if a < P then a else P + inner.idxOf a

/-- The library's table of a word. -/
def table (P : Nat) (w : Word) : Graph :=
  ring (w.length - 1) (w.mapIdx fun i a =>
    if a < P then w.length + a
    else ((List.range w.length).find? fun j => j != i && w[j]? == some a).getD i)

/-- Rename external photon `j` to `names[j]` and, if asked, reverse every arrow. -/
structure Move where
  reverse : Bool
  names : List Nat
  deriving DecidableEq, Repr

/-- The move on a diagram itself. Vertices and internal photons stay in place. -/
def Move.graph (m : Move) (g : Graph) : Graph :=
  ⟨[], if m.reverse then inverse g.next else g.next, g.photon.map fun x =>
    if x < g.size then x else g.size + m.names.getD (x - g.size) (x - g.size)⟩

/-- The same move on a word. -/
def Move.act (P : Nat) (m : Move) (w : Word) : Word :=
  normal P ((if m.reverse then w.reverse else w).map fun a => m.names.getD a a)

def acts (P : Nat) (moves : List Move) : List (Word → Word) := moves.map (Move.act P)

/-- On every representative, moving the diagram and then asking the library for
its normal form gives the table of the moved word. -/
def exhibited (P : Nat) (moves : List Move) (cs : List (Class Word)) : Bool :=
  cs.all fun c => moves.all fun m =>
    let g := m.graph (table P c.rep)
    diagram g && decide (least g = table P (m.act P c.rep))

/-- Everything the replay establishes about its four lists. Here `n` and `p`
count the vertices and the named photons other than photon zero. -/
structure Accepted (n p : Nat) (rows : List QEDBatch.Row) (words : List Word)
    (moves : List Move) (cs : List (Class Word)) : Prop where
  library : Replay.Complete n p rows
  bijection : (words.map (table (p+1))).Perm (rows.map QEDBatch.Row.input)
  partition : Exact (acts (p+1) moves) words cs
  moved : ∀ c ∈ cs, ∀ m ∈ moves, Diagram (m.graph (table (p+1) c.rep)) ∧
    least (m.graph (table (p+1) c.rep)) = table (p+1) (m.act (p+1) c.rep)

/-- The library's own replay, run on the same rows. -/
def complete (n p : Nat) (rows : List QEDBatch.Row) : Bool :=
  match QEDBatch.run (Replay.test n p) ∅ rows with
  | some t => t.size == (QEDCounts.photons n p).toNat
  | none => false

def accept (n p : Nat) (rows : List QEDBatch.Row) (words : List Word)
    (moves : List Move) (cs : List (Class Word)) : Bool :=
  complete n p rows &&
  decide ((words.map (table (p+1))).Perm (rows.map QEDBatch.Row.input)) &&
  exact (acts (p+1) moves) words cs && exhibited (p+1) moves cs

variable {n p : Nat} {rows : List QEDBatch.Row} {words : List Word}
  {moves : List Move} {cs : List (Class Word)}

theorem accepted (ok : accept n p rows words moves cs = true) :
    Accepted n p rows words moves cs := by
  simp only [accept, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨a, b⟩, c⟩, e⟩ := ok
  refine ⟨?_, b, exact_iff.mp c, ?_⟩
  rotate_left
  · simpa only [exhibited, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      diagram_iff] using e
  unfold complete at a
  split at a
  · rename_i t run
    exact Replay.accepted run (by simpa using a)
  · cases a

namespace Accepted

variable (a : Accepted n p rows words moves cs)
include a

theorem perm : (words.map (table (p+1))).Perm (tables n p) := a.bijection.trans a.library.1

/-- Every rooted diagram of the library is the table of exactly one word. -/
theorem unique_word {g : Graph} (hg : Rooted g n p) :
    ∃ w ∈ words, table (p+1) w = g ∧ ∀ v ∈ words, table (p+1) v = g → v = w := by
  obtain ⟨w, hw, e⟩ := List.mem_map.mp (a.perm.mem_iff.mpr (mem_tables.mpr hg))
  refine ⟨w, hw, e, fun v hv q => ?_⟩
  have nd := a.perm.nodup_iff.mpr (tables_nodup n p)
  rw [List.Nodup, List.pairwise_map] at nd
  exact List.Pairwise.forall_of_forall_of_flip
    (R := fun x y => table (p+1) x = table (p+1) y → x = y) (fun _ _ _ => rfl)
    (nd.imp fun h q => absurd q h) (nd.imp fun h q => absurd q.symm h) hv hw (q.trans e.symm)

theorem rooted {w : Word} (hw : w ∈ words) : Rooted (table (p+1) w) n p :=
  mem_tables.mp (a.perm.mem_iff.mp (List.mem_map_of_mem hw))

/-- A class in the library's own terms. It holds the diagrams isomorphic, with
external names and arrows respected, to a moved copy of its representative. -/
theorem class_iff {c : Class Word} (hc : c ∈ cs) {w : Word} (hw : w ∈ words) :
    w ∈ orbit (acts (p+1) moves) c.rep ↔
      ∃ m ∈ moves, Same (m.graph (table (p+1) c.rep)) (table (p+1) w) := by
  have shape := (a.rooted hw).single.diagram
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := mem_orbit.mp h
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
    obtain ⟨d, e⟩ := a.moved c hc m hm
    exact ⟨m, hm, (least_eq_iff d shape).mp (e.trans (a.rooted hw).least_eq.symm)⟩
  · rintro ⟨m, hm, same⟩
    obtain ⟨d, e⟩ := a.moved c hc m hm
    have image : m.act (p+1) c.rep ∈ orbit (acts (p+1) moves) c.rep :=
      mem_orbit.mpr ⟨_, List.mem_map_of_mem hm, rfl⟩
    have eq := e.symm.trans (((least_eq_iff d shape).mpr same).trans (a.rooted hw).least_eq)
    obtain ⟨v, _, _, unique⟩ := a.unique_word (a.rooted hw)
    rw [unique w hw rfl, ← unique _ ((a.partition.mem _).mpr ⟨c, hc, image⟩) eq]
    exact image

section Sum
variable {R : Type} [Lean.Grind.CommRing R]
open Labelled (total)

/-- The sum over the library's complete set of diagrams needs one value per
representative. `constant` is the only thing asked of the integrand. -/
theorem labelled_sum (f : Graph → R)
    (constant : ∀ c ∈ cs, ∀ w ∈ orbit (acts (p+1) moves) c.rep,
      f (table (p+1) w) = f (table (p+1) c.rep)) :
    total f (tables n p) = total (fun c => (c.weight : R) * f (table (p+1) c.rep)) cs := by
  rw [← Labelled.permute f a.perm, total_map]
  exact weighted_sum a.partition (fun w => f (table (p+1) w)) constant

/-- The hypothesis stated on diagrams. The integrand does not depend on the
numbering of the vertices, and the listed moves preserve it. -/
theorem invariant_sum (f : Graph → R) (numbering : ∀ g h, Same g h → f g = f h)
    (invariant : ∀ g, Rooted g n p → ∀ m ∈ moves, f (m.graph g) = f g) :
    total f (tables n p) = total (fun c => (c.weight : R) * f (table (p+1) c.rep)) cs := by
  refine a.labelled_sum f fun c hc w hw => ?_
  obtain ⟨m, hm, same⟩ := (a.class_iff hc ((a.partition.mem w).mpr ⟨c, hc, hw⟩)).mp hw
  rw [← numbering _ _ same]
  exact invariant _ (a.rooted ((a.partition.mem _).mpr ⟨c, hc, a.partition.here c hc⟩)) m hm

/-- The sign of the closed electron loop, as the library reports it. -/
def sign (g : Graph) : R := if (classify g).negative then -1 else 1

/-- The physical sign is minus one on every diagram. It leaves the sum as one
common factor and never distinguishes two members of a class. -/
theorem signed_sum (f : Graph → R)
    (constant : ∀ c ∈ cs, ∀ w ∈ orbit (acts (p+1) moves) c.rep,
      f (table (p+1) w) = f (table (p+1) c.rep)) :
    total (fun g => sign g * f g) (tables n p) =
      -total (fun c => (c.weight : R) * f (table (p+1) c.rep)) cs := by
  rw [← a.labelled_sum f constant, total_congr (g := fun g => -1 * f g), total_mul]
  · grind
  · intro g hg
    have r := mem_tables.mp hg
    have neg : (classify g).negative = true := by
      rw [r.single.classification (by rw [r.labels_count]; omega)]
    simp only [sign, neg, ite_true]

end Sum
end Accepted

/-! ## Small cases decided by the kernel -/

/-- Two photons and one internal photon. Exchanging the names or reversing the
arrows gives the same two classes. -/
def small : List Word := [[0,1,2,2],[0,2,1,2],[0,2,2,1]]

theorem small_orbits :
    exact (acts 2 [⟨false,[0,1]⟩,⟨true,[0,1]⟩]) small
      [⟨[0,1,2,2],2,1⟩,⟨[0,2,1,2],1,2⟩] = true := by decide +kernel

/-- The same total with the unit moved, a class cut in two and a class lost. -/
theorem small_rejected :
    let m := acts 2 [⟨false,[0,1]⟩,⟨true,[0,1]⟩]
    exact m small [⟨[0,1,2,2],1,2⟩,⟨[0,2,1,2],2,1⟩] = false ∧
    exact m small [⟨[0,1,2,2],1,1⟩,⟨[0,2,1,2],1,2⟩,⟨[0,2,2,1],1,1⟩] = false ∧
    exact m small [⟨[0,1,2,2],3,1⟩] = false := by decide +kernel

/-- Blind weighting needs the hypothesis. This function changes along a move. -/
theorem constant_needed :
    let f : Word → Int := fun w => if w = [0,2,2,1] then 1 else 0
    Labelled.total f small ≠
      Labelled.total (fun c : Class Word => (c.weight : Int) * f c.rep)
        [⟨[0,1,2,2],2,1⟩,⟨[0,2,1,2],1,2⟩] := by decide +kernel

/-! ## Axioms -/

/-- info: 'Bridge.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms accepted

/-- info: 'Bridge.Exact.separate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Exact.separate

/-- info: 'Bridge.Accepted.unique_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Accepted.unique_word

/-- info: 'Bridge.Accepted.class_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Accepted.class_iff

/-- info: 'Bridge.Accepted.invariant_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Accepted.invariant_sum

/-- info: 'Bridge.Accepted.signed_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Accepted.signed_sum

end Bridge
