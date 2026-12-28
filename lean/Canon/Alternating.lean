import Std

/-!
# Alternating cycles of two coloured matchings

A wire carries one partner of each colour. The partners may coincide.
Each cycle records the first return under a left step followed by a right
step. Its two rows of wires give the even and odd positions of the tour.

* `decompose_spec` proves disjointness and coverage for the computed cycles.
* `Cycle.alternating` identifies both partners in the standard coordinates.
* `isomorphic_iff` classifies arbitrary decompositions up to permutation.
* `profile_eq_iff` and `profile_range` classify by sorted lists of positive parts.
-/

namespace Canon.Alternating

structure Matchings (α : Type) where
  L : α → α
  R : α → α
  LL : ∀ x, L (L x) = x
  RR : ∀ x, R (R x) = x
  L_ne : ∀ x, L x ≠ x
  R_ne : ∀ x, R x ≠ x

variable {α β : Type} {P : Matchings α} {Q : Matchings β} {x y : α}

/-- Iterate the two-step permutation, starting at an even position. -/
def Matchings.walk (P : Matchings α) (a : α) : Nat → α
  | 0 => a
  | i + 1 => P.R (P.L (P.walk a i))

namespace Matchings

theorem walk_add (P : Matchings α) (a : α) (i j : Nat) :
    P.walk a (i + j) = P.walk (P.walk a i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ, walk, ih, walk]

theorem L_inj (P : Matchings α) : Function.Injective P.L := by
  intro a b h
  exact (P.LL a).symm.trans ((congrArg P.L h).trans (P.LL b))

theorem R_inj (P : Matchings α) : Function.Injective P.R := by
  intro a b h
  exact (P.RR a).symm.trans ((congrArg P.R h).trans (P.RR b))

theorem walk_inj (P : Matchings α) (i : Nat) :
    Function.Injective (fun a => P.walk a i) := by
  induction i with
  | zero => exact fun _ _ h => h
  | succ i ih => exact fun _ _ h => ih (P.L_inj (P.R_inj h))

/-- The opposite row traverses the same indices backwards. -/
theorem reverse_walk (P : Matchings α) (a : α) (i : Nat) :
    P.walk (P.L (P.walk a i)) i = P.L a := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show i + 1 = 1 + i from Nat.add_comm _ _, P.walk_add _ 1, Nat.add_comm 1 i]
    simp only [walk, P.LL, P.RR, ih]

-- Move in one step from each end of a proposed crossing. The last
-- obstruction is a fixed point of L for even distance, of R for odd.
private theorem walk_ne_left (P : Matchings α) (a : α) (i : Nat) :
    P.walk a i ≠ P.L a := by
  match i with
  | 0 => exact (P.L_ne a).symm
  | 1 => exact P.R_ne (P.L a)
  | j + 2 =>
    intro h
    have e : P.walk a (j + 1) = P.L (P.walk a 1) := by
      apply P.L_inj
      apply P.R_inj
      rw [P.LL, show P.walk a 1 = P.R (P.L a) from rfl, P.RR]
      exact h
    rw [Nat.add_comm j 1, P.walk_add] at e
    exact P.walk_ne_left (P.walk a 1) j e

theorem disjoint_rows (P : Matchings α) (a : α) (i j : Nat) :
    P.walk a i ≠ P.L (P.walk a j) := by
  intro h
  apply P.walk_ne_left a (i + j)
  rw [P.walk_add, h, P.reverse_walk]

private theorem prefix_nodup (P : Matchings α) (a : α) {n : Nat}
    (fresh : ∀ d, 0 < d → d < n → P.walk a d ≠ a) :
    ((List.range n).map (P.walk a)).Nodup := by
  apply List.pairwise_map.mpr
  refine List.pairwise_lt_range.imp_of_mem ?_
  intro i j _ hj lt h
  have bound := List.mem_range.mp hj
  apply fresh (j - i) (by omega) (by omega)
  apply P.walk_inj i
  change P.walk (P.walk a (j - i)) i = P.walk a i
  rw [← P.walk_add, Nat.sub_add_cancel (Nat.le_of_lt lt)]
  exact h.symm

/-- A union of components, presented by its membership predicate. -/
def Closed (P : Matchings α) (U : α → Prop) : Prop :=
  ∀ x, U x → U (P.L x) ∧ U (P.R x)

/-- Membership in the least set containing x and closed under both colours. -/
def Reachable (P : Matchings α) (x y : α) : Prop :=
  ∀ U, P.Closed U → U x → U y

def Connected (P : Matchings α) : Prop :=
  ∃ x, ∀ y, P.Reachable x y

variable {U : α → Prop}

theorem Closed.left (h : P.Closed U) (x : α) : U (P.L x) ↔ U x :=
  ⟨fun hx => P.LL x ▸ (h _ hx).1, fun hx => (h _ hx).1⟩

theorem Closed.right (h : P.Closed U) (x : α) : U (P.R x) ↔ U x :=
  ⟨fun hx => P.RR x ▸ (h _ hx).2, fun hx => (h _ hx).2⟩

theorem Closed.walk (h : P.Closed U) (a : α) (i : Nat) :
    U (P.walk a i) ↔ U a := by
  induction i with
  | zero => rfl
  | succ i ih => exact (h.right _).trans ((h.left _).trans ih)

end Matchings

/-- A positive first return. The underlying tour has twice this length. -/
structure Cycle (P : Matchings α) where
  start : α
  half : Nat
  pos : 0 < half
  closes : P.walk start half = start
  first : ∀ i, 0 < i → i < half → P.walk start i ≠ start

namespace Cycle

def evens (c : Cycle P) : List α := (List.range c.half).map (P.walk c.start)

/-- Stored by parity. Read column i as the left edge from even i to odd i,
then the right edge from odd i to even i+1, with wrap at the end. -/
def wires (c : Cycle P) : List α := c.evens ++ c.evens.map P.L

theorem length (c : Cycle P) : c.wires.length = 2 * c.half := by
  simp [wires, evens, Nat.two_mul]

theorem nodup (c : Cycle P) : c.wires.Nodup := by
  have even : c.evens.Nodup := P.prefix_nodup _ c.first
  refine List.nodup_append.mpr ⟨even, even.map P.L (fun _ _ h e => h (P.L_inj e)), ?_⟩
  intro a ha b hb
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hb
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
  exact P.disjoint_rows _ i j

theorem mem_wires (c : Cycle P) :
    x ∈ c.wires ↔ ∃ i, i < c.half ∧ (x = P.walk c.start i ∨ x = P.L (P.walk c.start i)) := by
  simp only [wires, evens, List.map_map, List.mem_append, List.mem_map,
    List.mem_range, Function.comp_apply]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, hi, .inl rfl⟩
    · exact ⟨i, hi, .inr rfl⟩
  · rintro ⟨i, hi, rfl | rfl⟩
    · exact .inl ⟨i, hi, rfl⟩
    · exact .inr ⟨i, hi, rfl⟩

theorem start_mem (c : Cycle P) : c.start ∈ c.wires :=
  c.mem_wires.mpr ⟨0, c.pos, .inl rfl⟩

/-- On the opposite row, the same permutation visits the indices in reverse. -/
theorem reverse (c : Cycle P) {i : Nat} (hi : i ≤ c.half) :
    P.walk (P.L c.start) i = P.L (P.walk c.start (c.half - i)) := by
  have h := P.reverse_walk (P.walk c.start (c.half - i)) i
  rw [← P.walk_add, Nat.sub_add_cancel hi, c.closes] at h
  exact h

theorem closed (c : Cycle P) : P.Closed (· ∈ c.wires) := by
  intro x hx
  obtain ⟨i, hi, rfl | rfl⟩ := c.mem_wires.mp hx
  · refine ⟨c.mem_wires.mpr ⟨i, hi, .inr rfl⟩, ?_⟩
    obtain ⟨j, hj, eq⟩ : ∃ j, j < c.half ∧ P.walk c.start i = P.walk c.start (j + 1) := by
      cases i with
      | zero =>
        have pos := c.pos
        exact ⟨c.half - 1, by omega, by rw [Nat.sub_add_cancel pos]; exact c.closes.symm⟩
      | succ j => exact ⟨j, by omega, rfl⟩
    rw [eq, Matchings.walk, P.RR]
    exact c.mem_wires.mpr ⟨j, hj, .inr rfl⟩
  · refine ⟨c.mem_wires.mpr ⟨i, hi, .inl (P.LL _)⟩, ?_⟩
    change P.walk c.start (i + 1) ∈ c.wires
    rcases Nat.lt_or_eq_of_le hi with lt | eq
    · exact c.mem_wires.mpr ⟨_, lt, .inl rfl⟩
    · rw [show i + 1 = c.half from eq, c.closes]
      exact c.start_mem

theorem constant {c : Cycle P} {U : α → Prop} (hu : P.Closed U) (hx : x ∈ c.wires) :
    U x ↔ U c.start := by
  obtain ⟨i, _, rfl | rfl⟩ := c.mem_wires.mp hx
  · exact hu.walk _ i
  · exact (hu.left _).trans (hu.walk _ i)

theorem reachable_iff {c : Cycle P} (hx : x ∈ c.wires) :
    P.Reachable x y ↔ y ∈ c.wires := by
  refine ⟨fun h => h _ c.closed hx, ?_⟩
  intro hy U hu ux
  exact (constant hu hy).mpr ((constant hu hx).mp ux)

/-- A shared edge of the two matchings is exactly a two-wire component. -/
theorem double_iff {c : Cycle P} (hx : x ∈ c.wires) : P.L x = P.R x ↔ c.half = 1 := by
  have stable : P.Closed (fun z => P.L z = P.R z) := by
    intro z h
    change P.L (P.L z) = P.R (P.L z) ∧ P.L (P.R z) = P.R (P.R z)
    rw [P.LL, P.RR]
    exact ⟨by rw [h, P.RR], by rw [← h, P.LL]⟩
  apply (constant stable hx).trans
  constructor
  · intro eq
    have hit : P.walk c.start 1 = c.start := (congrArg P.R eq).trans (P.RR _)
    have pos := c.pos
    have le : ¬1 < c.half := fun lt => c.first 1 (by decide) lt hit
    omega
  · intro eq
    apply P.R_inj
    rw [P.RR]
    change P.walk c.start 1 = c.start
    rw [← eq, c.closes]

end Cycle

/-- No duplicates across or within cycles, and every wire covered. -/
structure Decomposition (cs : List (Cycle P)) : Prop where
  nodup : (cs.flatMap Cycle.wires).Nodup
  cover : ∀ x, x ∈ cs.flatMap Cycle.wires

/-- Component half-lengths in discovery order, retaining multiplicity. -/
def parts (cs : List (Cycle P)) : List Nat := cs.map Cycle.half

theorem parts_positive {cs : List (Cycle P)} {k : Nat} (h : k ∈ parts cs) : 0 < k := by
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp h
  exact c.pos

theorem wires_length (cs : List (Cycle P)) :
    (cs.flatMap Cycle.wires).length = 2 * (parts cs).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons, List.length_append, c.length, ih, ← Nat.mul_add]
    rfl

theorem Decomposition.size {cs : List (Cycle P)} (d : Decomposition cs)
    {xs : List α} (distinct : xs.Nodup) (all : ∀ x, x ∈ xs) :
    xs.length = 2 * (parts cs).sum := by
  have perm := (List.perm_ext_iff_of_nodup distinct d.nodup).mpr
    (fun x => iff_of_true (all x) (d.cover x))
  exact perm.length_eq.trans (wires_length cs)

theorem Decomposition.connected_iff {cs : List (Cycle P)} (d : Decomposition cs) :
    P.Connected ↔ cs.length = 1 := by
  cases cs with
  | nil =>
    constructor
    · rintro ⟨x, _⟩
      exact False.elim (List.not_mem_nil (d.cover x))
    · intro h
      contradiction
  | cons c cs =>
    constructor
    · rintro ⟨x, h⟩
      cases cs with
      | nil => rfl
      | cons b bs =>
        have inside (a : Cycle P) : x ∈ a.wires := by
          by_cases hx : x ∈ a.wires
          · exact hx
          · have outside : P.Closed (fun z => z ∉ a.wires) := by
              intro z hz
              exact ⟨fun e => hz ((a.closed.left z).mp e), fun e => hz ((a.closed.right z).mp e)⟩
            exact False.elim (h a.start _ outside hx a.start_mem)
        have sep := (List.nodup_append.mp d.nodup).2.2
        exact False.elim (sep x (inside c) x (List.mem_append_left _ (inside b)) rfl)
    · intro hn
      have e : cs = [] := List.length_eq_zero_iff.mp (by simpa using hn)
      subst cs
      refine ⟨c.start, fun y => (Cycle.reachable_iff c.start_mem).mpr ?_⟩
      simpa using d.cover y

/-! ## Finite search and removal of whole components -/

section Construction

variable [DecidableEq α]

/-- At each candidate n, all earlier positive returns have been excluded.
A fresh prefix longer than the given cover is impossible. -/
private def firstReturn (P : Matchings α) (a : α) (xs : List α)
    (bound : ∀ i, P.walk a i ∈ xs) (fuel n : Nat)
    (enough : xs.length < n + fuel) (pos : 0 < n)
    (fresh : ∀ i, 0 < i → i < n → P.walk a i ≠ a) :
    { k // 0 < k ∧ P.walk a k = a ∧ ∀ i, 0 < i → i < k → P.walk a i ≠ a } := by
  by_cases hit : P.walk a n = a
  · exact ⟨n, pos, hit, fresh⟩
  · have next : ∀ i, 0 < i → i < n + 1 → P.walk a i ≠ a := by
      intro i pi hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
      · exact fresh _ pi lt
      · exact hit
    cases fuel with
    | zero =>
      have sub : (List.range (n + 1)).map (P.walk a) ⊆ xs := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        exact bound i
      have le := (P.prefix_nodup a next).length_le_of_subset sub
      rw [List.length_map, List.length_range] at le
      omega
    | succ fuel =>
      exact firstReturn P a xs bound fuel (n + 1) (by omega) (by omega) next

/-- Find the cycle at a specified starting wire, given a finite cover of its orbit. -/
def cycleAt (P : Matchings α) (a : α) (xs : List α)
    (bound : ∀ i, P.walk a i ∈ xs) : Cycle P :=
  let k := firstReturn P a xs bound xs.length 1 (by omega) (by decide)
    (by intro i hi lt; omega)
  ⟨a, k.val, k.property.1, k.property.2.1, k.property.2.2⟩

private def peel (P : Matchings α) (fuel : Nat) (xs : List α)
    (enough : xs.length ≤ fuel) (closed : P.Closed (· ∈ xs)) :
    { cs : List (Cycle P) // (cs.flatMap Cycle.wires).Nodup ∧
      ∀ y, y ∈ cs.flatMap Cycle.wires ↔ y ∈ xs } := by
  cases xs with
  | nil => exact ⟨[], by simp⟩
  | cons x xs =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      let c := cycleAt P x (x :: xs) (fun i => (closed.walk x i).mpr List.mem_cons_self)
      have root : x ∈ c.wires := c.start_mem
      have sub : c.wires ⊆ x :: xs := fun _ h => (Cycle.constant closed h).mpr List.mem_cons_self
      let wires := c.wires
      let rest := xs.filter (fun y => decide (y ∉ wires))
      have mem : ∀ y, y ∈ rest ↔ y ∈ x :: xs ∧ y ∉ c.wires := by
        intro y
        simp only [rest, wires, List.mem_filter, decide_eq_true_eq, List.mem_cons]
        exact ⟨fun h => ⟨.inr h.1, h.2⟩, fun h =>
          ⟨h.1.resolve_left (fun e => h.2 (e ▸ root)), h.2⟩⟩
      have smaller : rest.length ≤ fuel :=
        Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ enough)
      have stable : P.Closed (· ∈ rest) := by
        intro y hy
        obtain ⟨old, outside⟩ := (mem y).mp hy
        exact ⟨(mem _).mpr ⟨(closed _ old).1, fun h => outside ((c.closed.left _).mp h)⟩,
          (mem _).mpr ⟨(closed _ old).2, fun h => outside ((c.closed.right _).mp h)⟩⟩
      let tail := peel P fuel rest smaller stable
      refine ⟨c :: tail.val, List.nodup_append.mpr ⟨c.nodup, tail.property.1, ?_⟩, ?_⟩
      · intro a ha b hb eq
        exact ((mem b).mp ((tail.property.2 b).mp hb)).2 (eq ▸ ha)
      · intro y
        rw [List.flatMap_cons, List.mem_append, tail.property.2, mem]
        constructor
        · exact fun h => h.elim (fun h => sub h) And.left
        · intro hy
          by_cases h : y ∈ c.wires
          · exact .inl h
          · exact .inr ⟨hy, h⟩

/-- The input list can have repeated wires, in any order. -/
def decompose (P : Matchings α) (xs : List α) (all : ∀ x, x ∈ xs) : List (Cycle P) :=
  (peel P xs.length xs (Nat.le_refl _) (fun _ _ => ⟨all _, all _⟩)).val

theorem decompose_spec (P : Matchings α) (xs : List α) (all : ∀ x, x ∈ xs) :
    Decomposition (decompose P xs all) :=
  let d := peel P xs.length xs (Nat.le_refl _) (fun _ _ => ⟨all _, all _⟩)
  ⟨d.property.1, fun x => (d.property.2 x).mpr (all x)⟩

end Construction

/-! ## Classification, independently of discovery order -/

/-- A map of wires respecting the two named colours separately. -/
structure Preserves (P : Matchings α) (Q : Matchings β) (f : α → β) : Prop where
  left : ∀ a, f (P.L a) = Q.L (f a)
  right : ∀ a, f (P.R a) = Q.R (f a)

structure IsIso (P : Matchings α) (Q : Matchings β) (f : α → β) : Prop
    extends Preserves P Q f where
  inj : Function.Injective f
  surj : Function.Surjective f

def Isomorphic (P : Matchings α) (Q : Matchings β) : Prop :=
  ∃ f, IsIso P Q f

variable {f : α → β} {cs : List (Cycle P)} {ds : List (Cycle Q)}

theorem Preserves.walk (h : Preserves P Q f) (a : α) (i : Nat) :
    f (P.walk a i) = Q.walk (f a) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Matchings.walk, Matchings.walk, h.right, h.left, ih]

/-- Every cycle maps onto the whole target component containing its start. -/
theorem IsIso.component (h : IsIso P Q f) (c : Cycle P) (d : Cycle Q)
    (start : f c.start ∈ d.wires) : (c.wires.map f).Perm d.wires := by
  have pre : P.Closed (fun x => f x ∈ d.wires) := by
    intro x hx
    change f (P.L x) ∈ d.wires ∧ f (P.R x) ∈ d.wires
    rw [h.left, h.right]
    exact d.closed _ hx
  have image : Q.Closed (· ∈ c.wires.map f) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    rw [← h.left, ← h.right]
    exact ⟨List.mem_map_of_mem (c.closed _ hx).1, List.mem_map_of_mem (c.closed _ hx).2⟩
  have unique := c.nodup.map f (S := (· ≠ ·)) (fun _ _ ne eq => ne (h.inj eq))
  apply (List.perm_ext_iff_of_nodup unique d.nodup).mpr
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact (Cycle.constant pre hx).mpr start
  · intro hy
    exact (Cycle.reachable_iff start).mpr hy _ image (List.mem_map_of_mem c.start_mem)

private theorem move_front {a : α} {xs : List α} (ha : a ∈ xs) :
    ∃ ys, xs.Perm (a :: ys) := by
  obtain ⟨us, vs, rfl⟩ := List.mem_iff_append.mp ha
  exact ⟨us ++ vs, List.perm_middle⟩

private theorem match_images (h : IsIso P Q f)
    (p : ((cs.flatMap Cycle.wires).map f).Perm (ds.flatMap Cycle.wires)) :
    (parts cs).Perm (parts ds) := by
  induction cs generalizing ds with
  | nil =>
    cases ds with
    | nil => exact .nil
    | cons d ds =>
      have mem : d.start ∈ d.wires ++ ds.flatMap Cycle.wires :=
        List.mem_append_left _ d.start_mem
      exact False.elim (List.not_mem_nil (p.symm.subset mem))
  | cons c cs ih =>
    rw [List.flatMap_cons, List.map_append] at p
    have hit := p.subset (List.mem_append_left _ (List.mem_map_of_mem c.start_mem))
    obtain ⟨d, hd, start⟩ := List.mem_flatMap.mp hit
    obtain ⟨rest, move⟩ := move_front hd
    have pair := h.component c d start
    have len := pair.length_eq
    rw [List.length_map, c.length, d.length] at len
    have eq : c.half = d.half := by omega
    have full := p.trans (move.flatMap_right Cycle.wires)
    rw [List.flatMap_cons] at full
    have tail := (List.perm_append_left_iff _).mp ((pair.symm.append_right _).trans full)
    refine List.Perm.trans ?_ (move.map Cycle.half).symm
    change (c.half :: parts cs).Perm (d.half :: parts rest)
    rw [eq]
    exact .cons _ (ih tail)

theorem IsIso.parts_perm (h : IsIso P Q f) (a : Decomposition cs) (b : Decomposition ds) :
    (parts cs).Perm (parts ds) := by
  apply match_images h
  have unique := a.nodup.map f (S := (· ≠ ·)) (fun _ _ ne eq => ne (h.inj eq))
  apply (List.perm_ext_iff_of_nodup unique b.nodup).mpr
  intro y
  obtain ⟨x, rfl⟩ := h.surj y
  exact iff_of_true (List.mem_map_of_mem (a.cover x)) (b.cover _)

-- A closed list of pairs is the graph of a colour-preserving map once
-- its first projection enumerates the source wires without duplicates.
private def product (P : Matchings α) (Q : Matchings β) : Matchings (α × β) where
  L z := (P.L z.1, Q.L z.2)
  R z := (P.R z.1, Q.R z.2)
  LL _ := Prod.ext (P.LL _) (Q.LL _)
  RR _ := Prod.ext (P.RR _) (Q.RR _)
  L_ne z e := P.L_ne z.1 (congrArg Prod.fst e)
  R_ne z e := P.R_ne z.1 (congrArg Prod.fst e)

private theorem map_wires (h : Preserves P Q f) (c : Cycle P) (d : Cycle Q)
    (start : f c.start = d.start) (len : c.half = d.half) :
    c.wires.map f = d.wires := by
  simp only [Cycle.wires, Cycle.evens, List.map_append, List.map_map, Function.comp_def,
    h.left, h.walk, start, len]

/-- Run equal-length tours in lockstep. Both coordinates close together,
and the first coordinate alone rules out an earlier return. -/
private theorem pair_cycles (c : Cycle P) (d : Cycle Q) (len : c.half = d.half) :
    ∃ zs : List (α × β), (product P Q).Closed (· ∈ zs) ∧
      zs.map Prod.fst = c.wires ∧ zs.map Prod.snd = d.wires := by
  have fst : Preserves (product P Q) P Prod.fst := ⟨fun _ => rfl, fun _ => rfl⟩
  have snd : Preserves (product P Q) Q Prod.snd := ⟨fun _ => rfl, fun _ => rfl⟩
  have closes : (product P Q).walk (c.start, d.start) c.half = (c.start, d.start) := by
    apply Prod.ext
    · exact (fst.walk _ _).trans c.closes
    · exact (snd.walk _ _).trans (len.symm ▸ d.closes)
  let z : Cycle (product P Q) :=
    ⟨(c.start, d.start), c.half, c.pos, closes, fun i pos lt e =>
      c.first i pos lt ((fst.walk _ _).symm.trans (congrArg Prod.fst e))⟩
  exact ⟨z.wires, z.closed, map_wires fst z c rfl rfl, map_wires snd z d rfl len⟩

private theorem align (p : (parts cs).Perm (parts ds)) :
    ∃ zs : List (α × β), (product P Q).Closed (· ∈ zs) ∧
      zs.map Prod.fst = cs.flatMap Cycle.wires ∧
      (zs.map Prod.snd).Perm (ds.flatMap Cycle.wires) := by
  induction cs generalizing ds with
  | nil =>
    have e : ds = [] := List.map_eq_nil_iff.mp p.nil_eq.symm
    subst ds
    exact ⟨[], by simp [Matchings.Closed], rfl, .nil⟩
  | cons c cs ih =>
    change (c.half :: parts cs).Perm (parts ds) at p
    obtain ⟨d, hd, eq⟩ := List.mem_map.mp (p.subset List.mem_cons_self)
    obtain ⟨rest, move⟩ := move_front hd
    have q := p.trans (move.map Cycle.half)
    rw [List.map_cons, eq] at q
    obtain ⟨us, hu, u₁, u₂⟩ := pair_cycles c d eq.symm
    obtain ⟨vs, hv, v₁, v₂⟩ := ih q.cons_inv
    refine ⟨us ++ vs, ?_, ?_, ?_⟩
    · intro z hz
      rcases List.mem_append.mp hz with h | h
      · exact ⟨List.mem_append_left _ (hu _ h).1, List.mem_append_left _ (hu _ h).2⟩
      · exact ⟨List.mem_append_right _ (hv _ h).1, List.mem_append_right _ (hv _ h).2⟩
    · rw [List.map_append, u₁, v₁, List.flatMap_cons]
    · rw [List.map_append, u₂]
      exact (v₂.append_left d.wires).trans (move.flatMap_right Cycle.wires).symm

private theorem projection_inj {zs : List α} (nodup : (zs.map f).Nodup)
    (hx : x ∈ zs) (hy : y ∈ zs) (eq : f x = f y) : x = y := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  have hi' : i < (zs.map f).length := by simpa using hi
  have hj' : j < (zs.map f).length := by simpa using hj
  have e : i = j := (nodup.getElem_inj (hi := hi') (hj := hj')).mp (by
    simp only [List.getElem_map]; exact eq)
  subst j
  rfl

private theorem graph_bijection {zs : List (α × β)}
    (ua : (zs.map Prod.fst).Nodup) (ub : (zs.map Prod.snd).Nodup)
    (ca : ∀ x, x ∈ zs.map Prod.fst) (cb : ∀ y, y ∈ zs.map Prod.snd) :
    ∃ f : α → β, Function.Injective f ∧ Function.Surjective f ∧
      ∀ x y, (x, y) ∈ zs ↔ f x = y := by
  have total (x : α) : ∃ y, (x, y) ∈ zs := by
    obtain ⟨⟨u, v⟩, huv, eq⟩ := List.mem_map.mp (ca x)
    exact ⟨v, eq ▸ huv⟩
  let f := fun x => Classical.choose (total x)
  have graph (x : α) : (x, f x) ∈ zs := Classical.choose_spec (total x)
  have unique (x : α) (y : β) (h : (x, y) ∈ zs) : f x = y :=
    congrArg Prod.snd (projection_inj ua (graph x) h rfl)
  refine ⟨f, ?_, ?_, fun x y => ⟨unique x y, fun e => e ▸ graph x⟩⟩
  · intro x y e
    exact congrArg Prod.fst (projection_inj ub (graph x) (graph y) e)
  · intro y
    obtain ⟨⟨x, v⟩, hx, eq⟩ := List.mem_map.mp (cb y)
    exact ⟨x, (unique _ _ hx).trans eq⟩

theorem iso_of_parts_perm (a : Decomposition cs) (b : Decomposition ds)
    (p : (parts cs).Perm (parts ds)) : Isomorphic P Q := by
  obtain ⟨zs, closed, fst, snd⟩ := align p
  have ua : (zs.map Prod.fst).Nodup := fst.symm ▸ a.nodup
  have ub := snd.nodup_iff.mpr b.nodup
  obtain ⟨f, inj, surj, graph⟩ := graph_bijection ua ub
    (by rw [fst]; exact a.cover) (fun y => snd.symm.subset (b.cover y))
  have mem (x : α) : (x, f x) ∈ zs := (graph x _).mpr rfl
  exact ⟨f, ⟨⟨fun x => (graph _ _).mp (closed _ (mem x)).1,
    fun x => (graph _ _).mp (closed _ (mem x)).2⟩, inj, surj⟩⟩

/-- Complete invariant for the pair of coloured matchings, for arbitrary
choices of starting wires and arbitrary orders of the components. -/
theorem isomorphic_iff (a : Decomposition cs) (b : Decomposition ds) :
    Isomorphic P Q ↔ (parts cs).Perm (parts ds) :=
  ⟨fun ⟨_, h⟩ => h.parts_perm a b, iso_of_parts_perm a b⟩

/-! ## Realising prescribed half-lengths -/

private def next {k : Nat} (i : Fin k) : Fin k :=
  if h : i.val + 1 < k then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩

private def prev {k : Nat} (i : Fin k) : Fin k :=
  if i.val = 0 then ⟨k - 1, by have := i.isLt; omega⟩ else ⟨i.val - 1, by omega⟩

private theorem next_prev {k : Nat} (i : Fin k) : next (prev i) = i := by
  apply Fin.ext
  unfold prev
  split <;> unfold next <;> dsimp only <;> split <;> dsimp only <;> omega

private theorem prev_next {k : Nat} (i : Fin k) : prev (next i) = i := by
  apply Fin.ext
  unfold next
  split <;> unfold prev <;> dsimp only <;> split <;> dsimp only <;> omega

/-- The standard component. The Boolean distinguishes even and odd positions. -/
def ring (k : Nat) : Matchings (Fin k × Bool) where
  L z := (z.1, !z.2)
  R z := (if z.2 then next z.1 else prev z.1, !z.2)
  LL z := Prod.ext rfl (Bool.not_not z.2)
  RR z := by
    obtain ⟨i, b⟩ := z
    cases b <;> simp [next_prev, prev_next]
  L_ne z e := (Bool.not_eq_self z.2).mp (congrArg Prod.snd e)
  R_ne z e := (Bool.not_eq_self z.2).mp (congrArg Prod.snd e)

private theorem next_eq {k : Nat} [NeZero k] (i : Fin k) : next i = i + 1 := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    apply Fin.ext
    rw [Fin.val_add_one]
    unfold next
    split <;> split <;> simp only [Fin.ext_iff, Fin.val_last] at * <;> omega

private theorem prev_eq {k : Nat} [NeZero k] (i : Fin k) : prev i = i - 1 := by
  have cancel (a b : Fin k) : a - b + b = a := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_sub, Nat.mod_add_mod,
      show k - b.val + a.val + b.val = a.val + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
  have h : next (i - 1) = i := (next_eq _).trans (cancel _ _)
  exact (congrArg prev h.symm).trans (prev_next _)

theorem ring_left {k : Nat} (z : Fin k × Bool) : (ring k).L z = (z.1, !z.2) := rfl

/-- The same right partner expressed with modular arithmetic on the index. -/
theorem ring_right {k : Nat} [NeZero k] (z : Fin k × Bool) :
    (ring k).R z = if z.2 then (z.1 + 1, false) else (z.1 - 1, true) := by
  obtain ⟨i, b⟩ := z
  cases b <;> simp [ring, next_eq, prev_eq]

private theorem ring_walk {k : Nat} (pos : 0 < k) {i : Nat} (hi : i < k) :
    (ring k).walk (⟨0, pos⟩, false) i = (⟨i, hi⟩, false) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Matchings.walk, ih (by omega)]
    exact Prod.ext (dite_eq_left hi) rfl

def ringCycle {k : Nat} (pos : 0 < k) : Cycle (ring k) where
  start := (⟨0, pos⟩, false)
  half := k
  pos := pos
  closes := by
    have e : k - 1 + 1 = k := by omega
    conv => lhs; arg 3; rw [← e]
    rw [Matchings.walk, ring_walk pos (show k - 1 < k by omega)]
    exact Prod.ext (dite_eq_right (show ¬k - 1 + 1 < k by omega)) rfl
  first i pi hi h := by
    rw [ring_walk pos hi] at h
    exact Nat.ne_of_gt pi (congrArg (fun z => z.1.val) h)

theorem ring_decomposition {k : Nat} (pos : 0 < k) : Decomposition [ringCycle pos] := by
  refine ⟨by simpa using (ringCycle pos).nodup, ?_⟩
  rintro ⟨i, b⟩
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  apply (ringCycle pos).mem_wires.mpr
  refine ⟨i.val, i.isLt, ?_⟩
  change (_, b) = (ring k).walk (⟨0, pos⟩, false) i.val ∨ _
  rw [ring_walk pos i.isLt]
  cases b
  · exact .inl rfl
  · exact .inr (congrArg (ring k).L (ring_walk pos i.isLt).symm)

namespace Cycle

/-- The actual wire in a column and row of the standard alternating tour. -/
def wire (c : Cycle P) (z : Fin c.half × Bool) : α :=
  let x := P.walk c.start z.1.val
  if z.2 then P.L x else x

private theorem next_wire (c : Cycle P) (i : Fin c.half) :
    P.R (P.L (P.walk c.start i.val)) = P.walk c.start (next i).val := by
  change P.walk c.start (i.val + 1) = _
  unfold next
  split
  · rfl
  · rw [show i.val + 1 = c.half by omega, c.closes]
    rfl

/-- The coordinates preserve both colours, including the wraparound edge. -/
theorem alternating (c : Cycle P) : Preserves (ring c.half) P c.wire where
  left := by
    rintro ⟨i, b⟩
    cases b <;> simp [wire, ring, P.LL]
  right := by
    rintro ⟨i, b⟩
    cases b
    · change P.L (P.walk c.start (prev i).val) = P.R (P.walk c.start i.val)
      apply P.R_inj
      rw [c.next_wire, next_prev, P.RR]
    · exact (c.next_wire i).symm

theorem map_ring (c : Cycle P) : (ringCycle c.pos).wires.map c.wire = c.wires :=
  map_wires c.alternating _ _ rfl rfl

theorem wire_injective (c : Cycle P) : Function.Injective c.wire := by
  have unique : ((ringCycle c.pos).wires.map c.wire).Nodup := by rw [c.map_ring]; exact c.nodup
  have cover : ∀ z, z ∈ (ringCycle c.pos).wires := by
    simpa using (ring_decomposition c.pos).cover
  exact fun a b => projection_inj unique (cover a) (cover b)

theorem wire_image (c : Cycle P) : x ∈ c.wires ↔ ∃ z, c.wire z = x := by
  have cover : ∀ z, z ∈ (ringCycle c.pos).wires := by
    simpa using (ring_decomposition c.pos).cover
  rw [← c.map_ring, List.mem_map]
  exact ⟨fun ⟨z, _, e⟩ => ⟨z, e⟩, fun ⟨z, e⟩ => ⟨z, cover z, e⟩⟩

end Cycle

private def union (P : Matchings α) (Q : Matchings β) : Matchings (α ⊕ β) where
  L := Sum.map P.L Q.L
  R := Sum.map P.R Q.R
  LL x := by cases x <;> simp [P.LL, Q.LL]
  RR x := by cases x <;> simp [P.RR, Q.RR]
  L_ne x := by cases x <;> simp [P.L_ne, Q.L_ne]
  R_ne x := by cases x <;> simp [P.R_ne, Q.R_ne]

private def embed (h : Preserves P Q f) (inj : Function.Injective f) (c : Cycle P) :
    Cycle Q where
  start := f c.start
  half := c.half
  pos := c.pos
  closes := (h.walk _ _).symm.trans (congrArg f c.closes)
  first i pos lt e := c.first i pos lt (inj ((h.walk _ _).trans e))

private theorem embed_wires (h : Preserves P Q f) (inj : Function.Injective f)
    (cs : List (Cycle P)) :
    (cs.map (embed h inj)).flatMap Cycle.wires = (cs.flatMap Cycle.wires).map f := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append, ih,
      map_wires h c (embed h inj c) rfl rfl]

private theorem embed_parts (h : Preserves P Q f) (inj : Function.Injective f)
    (cs : List (Cycle P)) : parts (cs.map (embed h inj)) = parts cs := by
  rw [parts, List.map_map]
  rfl

private theorem disjoint_union (a : Decomposition cs) (b : Decomposition ds) :
    ∃ es : List (Cycle (union P Q)), Decomposition es ∧ parts es = parts cs ++ parts ds := by
  have l : Preserves P (union P Q) Sum.inl := ⟨fun _ => rfl, fun _ => rfl⟩
  have r : Preserves Q (union P Q) Sum.inr := ⟨fun _ => rfl, fun _ => rfl⟩
  have il : Function.Injective (Sum.inl : α → α ⊕ β) := fun _ _ => Sum.inl.inj
  have ir : Function.Injective (Sum.inr : β → α ⊕ β) := fun _ _ => Sum.inr.inj
  let ls := cs.map (embed l il)
  let rs := ds.map (embed r ir)
  have eq : (ls ++ rs).flatMap Cycle.wires =
      (cs.flatMap Cycle.wires).map Sum.inl ++ (ds.flatMap Cycle.wires).map Sum.inr := by
    unfold ls rs
    rw [List.flatMap_append, embed_wires l, embed_wires r]
  refine ⟨ls ++ rs, ⟨?_, ?_⟩, ?_⟩
  · rw [eq]
    refine List.nodup_append.mpr ⟨a.nodup.map _ (fun _ _ h e => h (Sum.inl.inj e)),
      b.nodup.map _ (fun _ _ h e => h (Sum.inr.inj e)), ?_⟩
    intro x hx y hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    intro e
    contradiction
  · intro x
    rw [eq]
    cases x with
    | inl x => exact List.mem_append_left _ (List.mem_map_of_mem (a.cover x))
    | inr y => exact List.mem_append_right _ (List.mem_map_of_mem (b.cover y))
  · rw [parts, List.map_append]
    change parts ls ++ parts rs = _
    unfold ls rs
    rw [embed_parts l, embed_parts r]

private theorem model (ks : List Nat) (pos : ∀ k ∈ ks, 0 < k) :
    ∃ (α : Type) (P : Matchings α) (cs : List (Cycle P)), Decomposition cs ∧ parts cs = ks := by
  induction ks with
  | nil =>
    let empty : Matchings Empty := ⟨id, id, fun _ => rfl, fun _ => rfl,
      (fun x => nomatch x), fun x => nomatch x⟩
    exact ⟨Empty, empty, [], ⟨by simp, fun x => nomatch x⟩, rfl⟩
  | cons k ks ih =>
    obtain ⟨pk, pks⟩ := List.forall_mem_cons.mp pos
    obtain ⟨α, P, cs, d, eq⟩ := ih pks
    obtain ⟨es, de, pe⟩ := disjoint_union (ring_decomposition pk) d
    rw [eq] at pe
    exact ⟨_, _, es, de, pe⟩

/-- Change the wire names using any bijection. -/
private theorem relabel (P : Matchings α) (f : α → β)
    (inj : Function.Injective f) (surj : Function.Surjective f) :
    ∃ Q : Matchings β, Preserves P Q f := by
  let g := fun y => Classical.choose (surj y)
  have fg (y : β) : f (g y) = y := Classical.choose_spec (surj y)
  have gf (x : α) : g (f x) = x := inj (fg (f x))
  let Q : Matchings β :=
    { L := fun y => f (P.L (g y))
      R := fun y => f (P.R (g y))
      LL := fun y => by rw [gf, P.LL, fg]
      RR := fun y => by rw [gf, P.RR, fg]
      L_ne := fun y e => P.L_ne (g y) (inj (e.trans (fg y).symm))
      R_ne := fun y e => P.R_ne (g y) (inj (e.trans (fg y).symm)) }
  exact ⟨Q, fun x => by simp [Q, gf], fun x => by simp [Q, gf]⟩

/-- Precisely the positive lists of the right total size can occur,
in any prescribed order and on any given finite set of wires. -/
theorem realise_iff (xs : List α) (distinct : xs.Nodup) (all : ∀ x, x ∈ xs) (ks : List Nat) :
    (∃ (P : Matchings α) (cs : List (Cycle P)), Decomposition cs ∧ parts cs = ks) ↔
      (∀ k ∈ ks, 0 < k) ∧ xs.length = 2 * ks.sum := by
  constructor
  · rintro ⟨P, cs, d, rfl⟩
    exact ⟨fun _ h => parts_positive h, d.size distinct all⟩
  · rintro ⟨pos, size⟩
    obtain ⟨β, P, cs, d, rfl⟩ := model ks pos
    have len : (cs.flatMap Cycle.wires).length = xs.length := (wires_length cs).trans size.symm
    have fst := List.map_fst_zip (Nat.le_of_eq len)
    have snd := List.map_snd_zip (Nat.le_of_eq len.symm)
    obtain ⟨f, inj, surj, _⟩ := graph_bijection
      (by rw [fst]; exact d.nodup : (((cs.flatMap Cycle.wires).zip xs).map Prod.fst).Nodup)
      (by rw [snd]; exact distinct) (by rw [fst]; exact d.cover) (by rw [snd]; exact all)
    obtain ⟨Q, h⟩ := relabel P f inj surj
    refine ⟨Q, cs.map (embed h inj), ⟨?_, ?_⟩, embed_parts h inj cs⟩
    · rw [embed_wires]
      exact d.nodup.map _ (fun _ _ ne eq => ne (inj eq))
    · intro x
      obtain ⟨y, rfl⟩ := surj x
      rw [embed_wires]
      exact List.mem_map_of_mem (d.cover y)

/-! ## A computable complete invariant -/

/-- Sorted half-lengths, smallest first. Discovery order and starting
wires affect the tours but disappear from this list. -/
def profile [DecidableEq α] (P : Matchings α) (xs : List α) (all : ∀ x, x ∈ xs) : List Nat :=
  (parts (decompose P xs all)).mergeSort (fun a b => decide (a ≤ b))

theorem profile_sorted [DecidableEq α] (P : Matchings α) (xs : List α) (all : ∀ x, x ∈ xs) :
    (profile P xs all).Pairwise (· ≤ ·) := by
  simpa [profile] using List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (by simp; exact fun _ _ _ => Nat.le_trans) (by simp; exact Nat.le_total)
    (parts (decompose P xs all))

theorem Decomposition.profile_perm [DecidableEq α] (d : Decomposition cs)
    (xs : List α) (all : ∀ x, x ∈ xs) : (profile P xs all).Perm (parts cs) := by
  have idIso : IsIso P P id :=
    ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ e => e, fun x => ⟨x, rfl⟩⟩
  exact (List.mergeSort_perm _ _).trans (idIso.parts_perm (decompose_spec P xs all) d)

theorem profile_eq_iff [DecidableEq α] [DecidableEq β] (P : Matchings α) (Q : Matchings β)
    (xs : List α) (ys : List β) (all : ∀ x, x ∈ xs) (full : ∀ y, y ∈ ys) :
    profile P xs all = profile Q ys full ↔ Isomorphic P Q := by
  have a := decompose_spec P xs all
  have b := decompose_spec Q ys full
  have pa := a.profile_perm xs all
  have pb := b.profile_perm ys full
  rw [isomorphic_iff a b]
  constructor
  · intro eq
    exact pa.symm.trans ((List.Perm.of_eq eq).trans pb)
  · intro perm
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm)
      (profile_sorted P xs all) (profile_sorted Q ys full) (pa.trans (perm.trans pb.symm))

theorem profile_range [DecidableEq α] (xs : List α) (distinct : xs.Nodup)
    (all : ∀ x, x ∈ xs) (ks : List Nat) :
    (∃ P : Matchings α, profile P xs all = ks) ↔
      ks.Pairwise (· ≤ ·) ∧ (∀ k ∈ ks, 0 < k) ∧ xs.length = 2 * ks.sum := by
  constructor
  · rintro ⟨P, rfl⟩
    have d := decompose_spec P xs all
    have perm := d.profile_perm xs all
    exact ⟨profile_sorted P xs all, fun _ h => parts_positive (perm.subset h),
      (d.size distinct all).trans (congrArg (2 * ·) perm.sum_nat.symm)⟩
  · rintro ⟨sorted, h⟩
    obtain ⟨P, cs, d, rfl⟩ := (realise_iff xs distinct all ks).mpr h
    exact ⟨P, List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm)
      (profile_sorted P xs all) sorted (d.profile_perm xs all)⟩

theorem connected_iff_profile_length [DecidableEq α] (P : Matchings α)
    (xs : List α) (all : ∀ x, x ∈ xs) :
    P.Connected ↔ (profile P xs all).length = 1 := by
  simpa [profile, parts] using (decompose_spec P xs all).connected_iff

/-! ## Small kernel-checked examples -/

namespace Examples

private def four : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

private theorem covers : ∀ x, x ∈ four := by
  rintro ⟨a, b⟩
  cases a <;> cases b <;> decide

private def doubles : Matchings (Bool × Bool) :=
  ⟨fun z => (z.1, !z.2), fun z => (z.1, !z.2), by simp, by simp, by simp, by simp⟩

private def square : Matchings (Bool × Bool) :=
  ⟨fun z => (z.1, !z.2), fun z => (!z.1, z.2), by simp, by simp, by simp, by simp⟩

private theorem doubles_profile : profile doubles four covers = [1, 1] := by
  have raw : parts (decompose doubles four covers) = [1, 1] := by decide +kernel
  simp [profile, raw]

private theorem square_profile : profile square four covers = [2] := by decide +kernel

-- Keep all wires and the left matching fixed. Change just the right matching.
example : ¬Isomorphic square doubles := by
  rw [← profile_eq_iff square doubles four four covers covers, square_profile, doubles_profile]
  decide

end Examples

end Canon.Alternating
