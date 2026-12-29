import Canon.LineCheck

/-!
# Existence and canonicity of scalar certificates

Choose the least vertex in each undirected component. Shortest paths supply
parent edges, then a single failed equation suffices at each inconsistent
root. This existence argument does not assume the graph is connected, any
weights generate a finite subgroup, or the producer used a particular tree.
-/

namespace Canon.LineCheck
open Lean.Grind

variable {n : Nat} {P : Type} [IntModule P] {E : Array (Edge n P)}
  {x y z : Fin n} {d : Nat}

structure Step (n : Nat) (P : Type) where
  via : Nat
  prior : Fin n
  delta : P

/-- A step points towards the root. Its phase carries the value back out. -/
def Link (E : Array (Edge n P)) (x : Fin n) (s : Step n P) : Prop :=
  ∃ e, E[s.via]? = some e ∧
    ((e.src = s.prior ∧ e.dst = x ∧ s.delta = e.shift) ∨
    (e.src = x ∧ e.dst = s.prior ∧ s.delta = -e.shift))

theorem Link.reverse {s : Step n P} (l : Link E x s) :
    Link E s.prior ⟨s.via, x, -s.delta⟩ := by
  obtain ⟨e, he, h⟩ := l
  exact ⟨e, he, by simp only; grind⟩

inductive Route (E : Array (Edge n P)) : Fin n → Fin n → Nat → Prop
  | here (x : Fin n) : Route E x x 0
  | more {x y : Fin n} {d : Nat} {s : Step n P} : Link E x s → Route E s.prior y d → Route E x y (d+1)

private theorem minimum (p : Nat → Prop) (h : ∃ k, p k) :
    ∃ k, p k ∧ ∀ j, p j → k ≤ j := by
  obtain ⟨k, hk⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases small : ∃ j, j < k ∧ p j
    · obtain ⟨j, lt, hj⟩ := small
      exact ih j lt hj
    exact ⟨k, hk, fun j hj => Nat.le_of_not_gt (fun lt => small ⟨j, lt, hj⟩)⟩

private theorem least (E : Array (Edge n P)) (x : Fin n) :
    ∃ r, (∃ d, Route E x r d) ∧ ∀ y d, Route E x y d → r ≤ y := by
  obtain ⟨_, ⟨r, d, p, rfl⟩, h⟩ := minimum
    (fun k => ∃ (y : Fin n) (d : Nat), Route E x y d ∧ y.val = k) ⟨_, x, 0, .here x, rfl⟩
  exact ⟨r, ⟨d,p⟩, fun y k q => h y.val ⟨y,k,q,rfl⟩⟩

/-- An undirected spanning forest. This is the data before accumulating
phases and testing chords. -/
structure Tree (E : Array (Edge n P)) where
  base : Fin n → Fin n
  depth : Fin n → Nat
  step : Fin n → Step n P
  le : ∀ i, base i ≤ i
  fixed : ∀ i, base (base i) = base i
  constant : ∀ e ∈ E, base e.src = base e.dst
  anchor : ∀ i, base i = i → depth i = 0
  descends : ∀ i, base i ≠ i → Link E i (step i) ∧ depth (step i).prior + 1 = depth i

theorem tree (E : Array (Edge n P)) : Nonempty (Tree E) := by
  classical
  let r (i : Fin n) := (least E i).choose
  have min (i) := (least E i).choose_spec
  have small (i) : r i ≤ i := (min i).2 i 0 (.here i)
  have same (i) (s : Step n P) (l : Link E i s) : r i = r s.prior := by
    obtain ⟨_, a⟩ := (min i).1
    obtain ⟨_, b⟩ := (min s.prior).1
    exact Fin.le_antisymm ((min i).2 _ _ (.more l b))
      ((min s.prior).2 _ _ (.more l.reverse a))
  have along (i j k) (p : Route E i j k) : r i = r j := by
    induction p with
    | here _ => rfl
    | more l _ ih => exact (same _ _ l).trans ih
  have fixed (i) : r (r i) = r i := by
    obtain ⟨_, p⟩ := (min i).1
    exact (along _ _ _ p).symm
  have shortest (i) := minimum (Route E i (r i)) (min i).1
  let dist (i) := (shortest i).choose
  have path (i) : Route E i (r i) (dist i) := (shortest i).choose_spec.1
  have bound (i k) : Route E i (r i) k → dist i ≤ k := (shortest i).choose_spec.2 k
  have step (i : Fin n) : ∃ s : Step n P, r i ≠ i →
      Link E i s ∧ dist s.prior + 1 = dist i := by
    by_cases hi : r i = i
    · exact ⟨⟨0,i,0⟩, fun h => False.elim (h hi)⟩
    have split : ∀ (j : Fin n) (k : Nat), Route E i j k → j ≠ i →
        ∃ (s : Step n P) (d : Nat), Link E i s ∧ Route E s.prior j d ∧ d+1 = k := by
      intro j k p ne
      cases p with
      | here => exact False.elim (ne rfl)
      | more a b => exact ⟨_, _, a, b, rfl⟩
    obtain ⟨s, k, l, tail, eq⟩ := split _ _ (path i) hi
    have link := same _ _ l
    have lower := bound s.prior k (link ▸ tail)
    have upper := bound i (dist s.prior+1) (.more l (by rw [link]; exact path _))
    exact ⟨s, fun _ => ⟨l, by omega⟩⟩
  refine ⟨r, dist, fun i => (step i).choose, small, fixed, ?_, ?_, fun i => (step i).choose_spec⟩
  · intro e he
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp he
    exact same _ ⟨k,E[k].dst,-E[k].shift⟩
      ⟨_, Array.getElem?_eq_getElem hk, .inr ⟨rfl,rfl,rfl⟩⟩
  · intro i hi
    exact Nat.eq_zero_of_le_zero (bound i 0 (by rw [hi]; exact .here i))

namespace Tree
variable (T : Tree E) [DecidableEq P]

/-- Integrate potentials for as many steps as needed by each parent chain. -/
def follow : Nat → Fin n → P
  | 0, _ => 0
  | d+1, i => follow d (T.step i).prior + (T.step i).delta

def phase (i : Fin n) : P := T.follow (T.depth i) i

def fails (i : Fin n) (e : Edge n P) : Bool :=
  decide (T.base e.src = i ∧ T.phase e.dst ≠ T.phase e.src + e.shift)

/-- A reference constructor given any oriented tree. The fast producer
tests all chords together, so no search per root is needed. -/
def label (i : Fin n) : Node n P where
  root := T.base i
  depth := T.depth i
  phase := T.phase i
  witness := if T.base i = i then E.findIdx? (T.fails i) else some (T.step i).via

theorem built : Valid E T.label := by
  constructor
  · intro i
    refine ⟨T.le i, T.fixed i, ?_⟩
    by_cases root : T.base i = i
    · rw [ite_eq_left (show (T.label i).root = i from root)]
      refine ⟨T.anchor i root, show T.follow (T.depth i) i = 0 by rw [T.anchor i root, follow], ?_⟩
      have eq : (T.label i).witness = E.findIdx? (T.fails i) := by simp [label, root]
      rw [eq]
      cases hit : E.findIdx? (T.fails i) with
      | none => exact Or.inl rfl
      | some k =>
        obtain ⟨hk, bad, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hit
        right
        refine ⟨E[k], ?_, of_decide_eq_true bad⟩
        rw [lookup, eq, hit]
        exact Array.getElem?_eq_getElem hk
    · rw [ite_eq_right (show (T.label i).root ≠ i from root)]
      obtain ⟨⟨e, he, dir⟩, dep⟩ := T.descends i root
      refine ⟨e, by simpa only [lookup, label, ite_eq_right root, Option.bind_some] using he, ?_⟩
      have step : T.phase i = T.phase (T.step i).prior + (T.step i).delta := by
        unfold phase
        rw [← dep, follow]
      change (T.phase e.dst = T.phase e.src + e.shift) ∧
        ((e.src = i ∧ T.depth e.dst + 1 = T.depth i) ∨ (e.dst = i ∧ T.depth e.src + 1 = T.depth i))
      grind
  · intro e he
    have same := T.constant e he
    refine ⟨same, ?_⟩
    by_cases w : (T.label (T.label e.src).root).witness = none
    · right
      have empty : E.findIdx? (T.fails (T.base e.src)) = none := by
        simpa only [label, T.fixed, ite_true] using w
      have ok := Array.findIdx?_eq_none_iff.mp empty e he
      simpa [fails, Fits, label] using ok
    · exact .inl w

end Tree

/-- Every graph over exact decidable phases has an accepted certificate. -/
theorem complete [DecidableEq P] (E : Array (Edge n P)) : ∃ t, check E t := by
  obtain ⟨T⟩ := tree E
  exact ⟨_, check_iff.mpr T.built⟩

namespace Valid
variable {t u : Forest n P}

/-- Every component-invariant function factors through the submitted root. -/
theorem descend (h : Valid E t) {Y : Type} (f : Fin n → Y)
    (inv : ∀ e ∈ E, f e.src = f e.dst) (i : Fin n) : f i = f (t i).root := by
  induction d : (t i).depth using Nat.strongRecOn generalizing i with
  | ind d ih =>
    by_cases root : (t i).root = i
    · rw [root]
    obtain ⟨e, he, _, parent⟩ := h.child root
    have same := (h.edge e he).1
    rcases parent with ⟨rfl, lt⟩ | ⟨rfl, lt⟩
    · rw [inv e he, ih (t e.dst).depth (by omega) e.dst rfl, same]
    · rw [← inv e he, ih (t e.src).depth (by omega) e.src rfl, same]

theorem root_le (h : Valid E t) (k : Valid E u) (i : Fin n) :
    (t i).root ≤ (u i).root := by
  have eq := k.descend (fun j => (t j).root) (fun e he => (h.edge e he).1) i
  exact eq.symm ▸ (h.vertex (u i).root).1

theorem same_root (h : Valid E t) (k : Valid E u) (i : Fin n) :
    (t i).root = (u i).root := Fin.le_antisymm (h.root_le k i) (k.root_le h i)

end Valid

/-- Either a named free coordinate with its potential, or forced zero. -/
def normal (t : Forest n P) (i : Fin n) : Option (Fin n × P) :=
  if Live t (t i).root then some ((t i).root, (t i).phase) else none

/-- Choice of tree and conflicting chord cannot affect an answer. -/
theorem canonical [DecidableEq P] {t u : Forest n P} (a : check E t) (b : check E u)
    (i : Fin n) : normal t i = normal u i := by
  have h := check_iff.mp a
  have k := check_iff.mp b
  have rootsEq := h.same_root k i
  have agree : ¬ Live t (t i).root ↔ ¬ Live u (u i).root :=
    (forced a i).symm.trans (forced b i)
  by_cases live : Live t (t i).root
  · have also : Live u (u i).root := Classical.byContradiction fun p => (agree.mpr p) live
    let q : {r // Live t r} → Value P := fun _ => .unit 0
    have s := h.sound (formal P) q
    have f : Valid.extend (formal P) t q (t i).root = Value.unit 0 :=
      h.free _ q ⟨_, live⟩
    have eq := (h.along _ s i).symm.trans (k.along _ s i)
    rw [← rootsEq, f] at eq
    change Value.unit (0+(t i).phase) = Value.unit (0+(u i).phase) at eq
    have ph : (t i).phase = (u i).phase := by grind
    rw [normal, normal, ite_eq_left live, ite_eq_left also, rootsEq, ph]
  · rw [normal, normal, ite_eq_right live, ite_eq_right (agree.mp live)]

end Canon.LineCheck
