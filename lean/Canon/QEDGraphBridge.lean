import Canon.QEDGraphSign

/-!
# Bridges and the classification

A diagram is one-particle irreducible if it stays connected when any single
internal propagator is cut. `onePI` tests this literally. The Rust code uses
one spanning tree. Every edge outside the tree covers the tree path between
its ends, and `irreducible_iff` proves that the bridges are exactly the tree
edges which remain uncovered. Parallel propagators are separate list entries.
-/

namespace Canon.QEDGraph

variable {g h : Graph} {n v w x a b k : Nat} {σ : List Nat} {es fs : List (Nat × Nat)}
  {e : Nat × Nat}

/-- Cutting one listed edge never disconnects the vertices. -/
def Irreducible (n : Nat) (es : List (Nat × Nat)) : Prop := ∀ e ∈ es, Connected n (es.erase e)

def onePI (g : Graph) : Bool := g.edges.all fun e => connected g.size (g.edges.erase e)

theorem onePI_iff (g : Graph) : onePI g = true ↔ Irreducible g.size g.edges := by
  rw [onePI, List.all_eq_true]
  refine forall_congr' fun e => imp_congr_right fun _ => connected_iff fun d hd => ?_
  exact edges_bound g d (List.mem_of_mem_erase hd)

/-! ## A renumbering permutes the edges -/

private def sorted (e : Nat × Nat) : Nat × Nat := (min e.1 e.2, max e.1 e.2)

private def move (σ : List Nat) (e : Nat × Nat) : Nat × Nat := sorted (port σ e.1, port σ e.2)

private theorem sorted_iff {S : Nat → Prop} (e : Nat × Nat) :
    (S (sorted e).1 ↔ S (sorted e).2) ↔ (S e.1 ↔ S e.2) := by
  unfold sorted
  dsimp only
  rcases Nat.le_total e.1 e.2 with le | le
  · rw [Nat.min_eq_left le, Nat.max_eq_right le]
  · rw [Nat.min_eq_right le, Nat.max_eq_left le]
    exact ⟨Iff.symm, Iff.symm⟩

private theorem move_sorted (σ : List Nat) (e : Nat × Nat) : move σ (sorted e) = move σ e := by
  unfold move sorted
  dsimp only
  rcases Nat.le_total e.1 e.2 with le | le
  · rw [Nat.min_eq_left le, Nat.max_eq_right le]
  · rw [Nat.min_eq_right le, Nat.max_eq_left le, Nat.min_comm, Nat.max_comm]

private theorem Connected.perm (c : Connected n es) (sub : ∀ e ∈ es, e ∈ fs) : Connected n fs :=
  ⟨c.1, fun v hv => (c.2 v hv).mono sub⟩

private theorem Connected.move (c : Connected n es) (p : σ.Perm (List.range n)) :
    Connected n (es.map (move σ)) := by
  refine (connected_iff_cut ..).mpr ⟨c.1, fun S zero no w hw => ?_⟩
  obtain ⟨_, hz, ez⟩ := port_inverse p c.1
  obtain ⟨_, hv, ev⟩ := port_inverse p hw
  refine ev ▸ c.all (S := fun v => S (port σ v)) (fun e he => ?_) hz (ez.symm ▸ zero) hv
  exact (sorted_iff (S := S) _).mp (no _ (List.mem_map.mpr ⟨e, he, rfl⟩))

private theorem Irreducible.perm (i : Irreducible n es) (p : es.Perm fs) : Irreducible n fs :=
  fun e he => (i e (p.mem_iff.mpr he)).perm fun _ hd => (p.erase e).mem_iff.mp hd

private theorem Irreducible.move (i : Irreducible n es) (p : σ.Perm (List.range n)) :
    Irreducible n (es.map (move σ)) := by
  intro d hd
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
  have q : ((es.erase e).map (QEDGraph.move σ)).Perm
      ((es.map (QEDGraph.move σ)).erase (QEDGraph.move σ e)) := by
    refine List.Perm.cons_inv (a := QEDGraph.move σ e) ?_
    exact ((List.perm_cons_erase he).map _).symm.trans (List.perm_cons_erase hd)
  exact ((i e he).move p).perm fun _ h => q.mem_iff.mp h

theorem edges_perm (u : Valid g) (t : Valid h) (f : Iso σ g h) :
    h.edges.Perm (g.edges.map (move σ)) := by
  have renumber : (List.range h.size).Perm ((List.range g.size).map (port σ)) := by
    rw [map_port f.length, f.size]
    exact f.perm.symm
  have lt (v : Nat) : port σ v < h.size ↔ v < g.size := by rw [f.size, port_lt f.perm]
  unfold Graph.edges
  rw [List.map_append]
  refine List.Perm.append ?_ ?_
  · refine ((renumber.filter _).map _).trans (.of_eq ?_)
    rw [List.filter_map, List.map_map, List.map_map]
    have same : (List.range g.size).filter
        ((fun v => decide (h.succ v < h.size)) ∘ port σ) =
        (List.range g.size).filter fun v => decide (g.succ v < g.size) := by
      refine List.filter_congr fun v hv => ?_
      rw [Function.comp_apply, f.next v (List.mem_range.mp hv), decide_eq_decide]
      exact lt _
    rw [same]
    refine List.map_congr_left fun v hv => ?_
    have hv := List.mem_range.mp (List.mem_filter.mp hv).1
    change sorted (port σ v, h.succ (port σ v)) = move σ (sorted (v, g.succ v))
    rw [move_sorted, f.next v hv]
    rfl
  · have nd (k : Graph) : (((List.range k.size).filter fun v =>
        decide (v < k.mate v ∧ k.mate v < k.size)).map fun v => (v, k.mate v)).Nodup := by
      rw [List.Nodup, List.pairwise_map]
      exact (List.nodup_range.filter _).imp fun ne e => ne (congrArg Prod.fst e)
    have mem (k : Graph) (e : Nat × Nat) : e ∈ (((List.range k.size).filter fun v =>
        decide (v < k.mate v ∧ k.mate v < k.size)).map fun v => (v, k.mate v)) ↔
        e.1 < e.2 ∧ e.2 < k.size ∧ e.2 = k.mate e.1 := by
      simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨v, ⟨_, b, c⟩, rfl⟩
        exact ⟨b, c, rfl⟩
      · rintro ⟨a, b, c⟩
        exact ⟨e.1, ⟨by omega, c ▸ a, c ▸ b⟩, by rw [← c]⟩
    refine (List.perm_ext_iff_of_nodup (nd h) ?_).mpr fun e => ?_
    · rw [List.Nodup, List.pairwise_map]
      refine (nd g).imp_of_mem fun {d e} hd he ne eq => ne ?_
      obtain ⟨a, _, _⟩ := (mem g d).mp hd
      obtain ⟨b, _, _⟩ := (mem g e).mp he
      have ends : (d.1 = e.1 ∧ d.2 = e.2) ∨ (d.1 = e.2 ∧ d.2 = e.1) := by
        have inj {x y : Nat} := port_inj f.perm (x := x) (y := y)
        simp only [move, sorted, Prod.mk.injEq] at eq
        by_cases c : port σ d.1 = port σ e.1
        · exact .inl ⟨inj c, inj (by omega)⟩
        · exact .inr ⟨inj (by omega), inj (by omega)⟩
      rcases ends with ⟨x, y⟩ | ⟨x, y⟩
      · exact Prod.ext x y
      · omega
    · rw [mem, List.mem_map]
      constructor
      · rintro ⟨a, b, c⟩
        have hv : e.1 < h.size := Nat.lt_trans a b
        obtain ⟨_, i, back⟩ := port_inverse f.perm (f.size ▸ hv)
        generalize σ.idxOf e.1 = v at i back
        have far : e.2 = port σ (g.mate v) := by rw [c, ← back, f.photon v i]
        have hm : g.mate v < g.size := (lt _).mp (far ▸ b)
        obtain ⟨ne, ret⟩ := u.paired v i hm
        have goal : move σ (v, g.mate v) = e := by
          simp only [move, sorted, back, ← far]
          exact Prod.ext (Nat.min_eq_left (Nat.le_of_lt a)) (Nat.max_eq_right (Nat.le_of_lt a))
        rcases Nat.lt_or_gt_of_ne ne with c | c
        · refine ⟨(g.mate v, v), (mem g _).mpr ⟨c, i, ret.symm⟩, ?_⟩
          rw [← goal]
          simp [move, sorted, Nat.min_comm, Nat.max_comm]
        · exact ⟨(v, g.mate v), (mem g _).mpr ⟨c, hm, rfl⟩, goal⟩
      · rintro ⟨d, hd, rfl⟩
        obtain ⟨a, b, c⟩ := (mem g d).mp hd
        have forth : h.mate (port σ d.1) = port σ d.2 := by rw [f.photon _ (by omega), c]
        have hx := (lt d.1).mpr (by omega)
        have hy := (lt d.2).mpr b
        have ret : h.mate (port σ d.2) = port σ d.1 := by
          rw [← forth]
          exact (t.paired _ hx (forth ▸ hy)).2
        have ne : port σ d.1 ≠ port σ d.2 := fun e => Nat.ne_of_lt a (port_inj f.perm e)
        simp only [move, sorted]
        rcases Nat.lt_or_gt_of_ne ne with c | c
        · rw [Nat.min_eq_left (Nat.le_of_lt c), Nat.max_eq_right (Nat.le_of_lt c)]
          exact ⟨c, hy, forth.symm⟩
        · rw [Nat.min_eq_right (Nat.le_of_lt c), Nat.max_eq_left (Nat.le_of_lt c)]
          exact ⟨c, hx, ret.symm⟩

theorem onePI_eq (u : Valid g) (t : Valid h) (f : Iso σ g h) : onePI h = onePI g := by
  have half {g h : Graph} {σ : List Nat} (u : Valid g) (t : Valid h) (f : Iso σ g h)
      (i : onePI g = true) : onePI h = true := by
    rw [onePI_iff] at i ⊢
    rw [f.size]
    exact (i.move f.perm).perm (edges_perm u t f).symm
  exact Bool.eq_iff_iff.mpr ⟨half t u f.symm, half u t f⟩

/-! ## The classification -/

structure Class where
  outgoing : List Nat
  paths : List Nat
  cycles : List Nat
  loops : Nat
  onePI : Bool
  negative : Bool
  deriving DecidableEq, Repr

/-- The same fields as in Rust, with closed loops in ascending order. -/
def classify (g : Graph) : Class where
  outgoing := g.outgoing
  paths := g.paths
  cycles := g.cycles.mergeSort
  loops := g.edges.length + 1 - g.size
  onePI := onePI g
  negative := g.negative

theorem classify_eq (u : Valid g) (t : Valid h) (f : Iso σ g h) : classify h = classify g := by
  have cycles : h.cycles.mergeSort = g.cycles.mergeSort := by
    have order (l : List Nat) : l.mergeSort.Pairwise (· ≤ ·) :=
      (List.pairwise_mergeSort (le := fun a b => decide (a ≤ b))
        (fun _ _ _ => by simpa using Nat.le_trans) (fun a b => by simpa using Nat.le_total a b)
        l).imp of_decide_eq_true
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm) (order _) (order _) ?_
    exact (List.mergeSort_perm ..).trans ((cycles_perm u t f).trans (List.mergeSort_perm ..).symm)
  unfold classify
  rw [outgoing_eq u f, paths_eq f, cycles, (edges_perm u t f).length_eq, List.length_map, f.size,
    onePI_eq u t f, negative_eq u t f]

/-- The classification of the representative is that of the input. -/
theorem classify_canonical {p : Canonical} (e : canonicalise g = some p) :
    classify p.graph = classify g := by
  have f := transport e
  have d := (canonicalise_eq e).1
  exact classify_eq d.toValid (f.diagram d).toValid f

/-! ## Covering a spanning tree

Vertex zero is the root. A search gives every other vertex a parent of smaller
rank and the position `link v` of the edge between them. -/

structure Tree (n : Nat) (es : List (Nat × Nat)) (parent link rank : Nat → Nat) : Prop where
  positive : 0 < n
  bound : ∀ e ∈ es, e.1 < n ∧ e.2 < n
  inside : ∀ v < n, v ≠ 0 → parent v < n
  earlier : ∀ v < n, v ≠ 0 → rank (parent v) < rank v
  distinct : ∀ v < n, ∀ w < n, rank v = rank w → v = w
  edge : ∀ v < n, v ≠ 0 → es[link v]? = some (parent v, v) ∨ es[link v]? = some (v, parent v)

/-- `v` lies on the tree path from `x` to the root. -/
inductive Above (parent : Nat → Nat) (v : Nat) : Nat → Prop
  | self : Above parent v v
  | child {x : Nat} : x ≠ 0 → Above parent v (parent x) → Above parent v x

/-- The vertices whose tree edges join `a` to `b`. The end of larger rank moves up. -/
def climb (parent rank : Nat → Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, a, b =>
    if a = b then []
    else if rank a < rank b then b :: climb parent rank fuel a (parent b)
    else a :: climb parent rank fuel (parent a) b

/-- Some edge outside the tree has the edge above `v` on its tree path. -/
def Covered (es : List (Nat × Nat)) (n : Nat) (parent link rank : Nat → Nat) (v : Nat) : Prop :=
  ∃ j e, es[j]? = some e ∧ (∀ u < n, u ≠ 0 → link u ≠ j) ∧
    v ∈ climb parent rank (rank e.1 + rank e.2) e.1 e.2

section Trees
variable {parent link rank : Nat → Nat}

private theorem above_step (ne : x ≠ v) (hx : x ≠ 0) :
    Above parent v x ↔ Above parent v (parent x) :=
  ⟨fun a => by cases a with
    | self => exact absurd rfl ne
    | child _ a => exact a, .child hx⟩

private theorem above_zero (hv : v ≠ 0) : ¬ Above parent v 0 := by
  intro a
  cases a with
  | self => exact hv rfl
  | child ne _ => exact ne rfl

variable (t : Tree n es parent link rank)
include t

private theorem above_rank (hx : x < n) (a : Above parent v x) : rank v ≤ rank x := by
  induction a with
  | self => exact Nat.le_refl _
  | @child x ne _ ih =>
    exact Nat.le_trans (ih (t.inside x hx ne)) (Nat.le_of_lt (t.earlier x hx ne))

/-- The climb visits `v` iff exactly one end is below it. -/
theorem climb_iff {fuel : Nat} (ha : a < n) (hb : b < n)
    (enough : rank a + rank b ≤ fuel) :
    v ∈ climb parent rank fuel a b ↔ ¬ (Above parent v a ↔ Above parent v b) := by
  induction fuel generalizing a b with
  | zero =>
    obtain rfl := t.distinct a ha b hb (by omega)
    simp [climb]
  | succ fuel ih =>
    rw [climb]
    split
    · rename_i e
      simp [e]
    · rename_i ne
      -- The endpoint `c` that moves is not an ancestor of the other endpoint `d`.
      have step {c d : Nat} (hc : c < n) (hd : d < n) (ne : c ≠ d) (le : rank d ≤ rank c) :
          c ≠ 0 ∧ rank d < rank c ∧ ¬ Above parent c d := by
        have lt : rank d < rank c :=
          Nat.lt_of_le_of_ne le fun e => ne (t.distinct d hd c hc e).symm
        refine ⟨fun zero => ?_, lt, fun a => Nat.not_le_of_lt lt (above_rank t hd a)⟩
        subst zero
        -- Every nonzero vertex has a chain of parents with ranks at least that of zero.
        have root (m : Nat) : ∀ y < n, rank y ≤ m → rank 0 ≤ rank y := by
          induction m with
          | zero =>
            intro y hy h
            by_cases c : y = 0
            · rw [c]; exact Nat.le_refl _
            · have := t.earlier y hy c
              omega
          | succ m ih =>
            intro y hy h
            by_cases c : y = 0
            · rw [c]; exact Nat.le_refl _
            · have := t.earlier y hy c
              exact Nat.le_trans (ih _ (t.inside y hy c) (by omega)) (Nat.le_of_lt this)
        exact Nat.not_le_of_lt lt (root _ d hd (Nat.le_refl _))
      split
      · rename_i lt
        obtain ⟨nz, _, no⟩ := step hb ha (Ne.symm ne) (Nat.le_of_lt lt)
        have := t.earlier b hb nz
        rw [List.mem_cons, ih ha (t.inside b hb nz) (by omega)]
        by_cases e : v = b
        · subst e
          simp [no, Above.self]
        · simp [e, above_step (Ne.symm e) nz]
      · rename_i ge
        obtain ⟨nz, _, no⟩ := step ha hb ne (Nat.le_of_not_lt ge)
        have := t.earlier a ha nz
        rw [List.mem_cons, ih (t.inside a ha nz) hb (by omega)]
        by_cases e : v = a
        · subst e
          simp [no, Above.self]
        · simp [e, above_step (Ne.symm e) nz]

private theorem link_inj (hv : v < n) (hw : w < n) (nv : v ≠ 0) (nw : w ≠ 0)
    (e : link v = link w) : v = w := by
  have pv := t.earlier v hv nv
  have pw := t.earlier w hw nw
  rcases t.edge v hv nv with a | a <;> rcases t.edge w hw nw with b | b <;>
    (rw [e, b, Option.some.injEq, Prod.mk.injEq] at a)
  · exact a.2.symm
  · rw [a.2] at pw; rw [← a.1] at pv; omega
  · rw [a.1] at pw; rw [← a.2] at pv; omega
  · exact a.1.symm

/-- Tree edges other than the one above `v` survive its removal. -/
private theorem survives (hk : ∀ u < n, u ≠ 0 → u ≠ x → link u ≠ k) {S : Nat → Prop}
    (no : ∀ e ∈ es.eraseIdx k, S e.1 ↔ S e.2) (hv : v < n) (nz : v ≠ 0) (ne : v ≠ x) :
    S v ↔ S (parent v) := by
  have mem {e : Nat × Nat} (h : es[link v]? = some e) : e ∈ es.eraseIdx k :=
    List.mem_eraseIdx_iff_getElem?.mpr ⟨_, hk v hv nz ne, h⟩
  rcases t.edge v hv nz with e | e
  · exact (no _ (mem e)).symm
  · exact no _ (mem e)

private theorem up (P : Nat → Prop) (zero : P 0)
    (step : ∀ v < n, v ≠ 0 → P (parent v) → P v) : ∀ v < n, P v := by
  have all (m : Nat) : ∀ v < n, rank v ≤ m → P v := by
    induction m with
    | zero =>
      intro v hv h
      by_cases c : v = 0
      · exact c ▸ zero
      · have := t.earlier v hv c
        omega
    | succ m ih =>
      intro v hv h
      by_cases c : v = 0
      · exact c ▸ zero
      · have := t.earlier v hv c
        exact step v hv c (ih _ (t.inside v hv c) (by omega))
  exact fun v hv => all _ v hv (Nat.le_refl _)

/-- An edge outside the spanning tree is never a bridge. -/
theorem chord_connected (hk : ∀ u < n, u ≠ 0 → link u ≠ k) : Connected n (es.eraseIdx k) := by
  refine (connected_iff_cut ..).mpr ⟨t.positive, fun S zero no => up t S zero fun v hv nz h => ?_⟩
  exact (survives t (x := n) (fun u hu nz _ => hk u hu nz) no hv nz (Nat.ne_of_lt hv)).mpr h

/-- A tree edge is a bridge iff no edge outside the tree covers it. -/
theorem tree_edge_iff (hv : v < n) (nz : v ≠ 0) :
    Connected n (es.eraseIdx (link v)) ↔ Covered es n parent link rank v := by
  have others : ∀ u < n, u ≠ 0 → u ≠ v → link u ≠ link v :=
    fun u hu nu ne e => ne (link_inj t hu hv nu nz e)
  constructor
  · intro c
    apply Classical.byContradiction
    intro no
    -- Then the part below `v` is a union of components.
    have closed : ∀ e ∈ es.eraseIdx (link v), ¬ Above parent v e.1 ↔ ¬ Above parent v e.2 := by
      intro e he
      obtain ⟨j, ne, some⟩ := List.mem_eraseIdx_iff_getElem?.mp he
      by_cases tree : ∃ u, u < n ∧ u ≠ 0 ∧ link u = j
      · obtain ⟨u, hu, nu, rfl⟩ := tree
        have uv : u ≠ v := fun e => ne (e ▸ rfl)
        have s := above_step (parent := parent) uv nu
        rcases t.edge u hu nu with d | d <;>
          (rw [some, Option.some.injEq] at d; subst d)
        · exact not_congr s.symm
        · exact not_congr s
      · obtain ⟨ha, hb⟩ := t.bound e (List.mem_of_getElem? some)
        apply Classical.byContradiction
        intro cross
        refine no ⟨j, e, some, fun u hu nu l => tree ⟨u, hu, nu, l⟩, ?_⟩
        exact (climb_iff t ha hb (Nat.le_refl _)).mpr fun same => cross (not_congr same)
    exact ((connected_iff_cut ..).mp c).2 (fun x => ¬ Above parent v x) (above_zero nz) closed v hv
      .self
  · rintro ⟨j, e, some, chord, on⟩
    obtain ⟨ha, hb⟩ := t.bound e (List.mem_of_getElem? some)
    have cross := (climb_iff t ha hb (Nat.le_refl _)).mp on
    refine (connected_iff_cut ..).mpr ⟨t.positive, fun S zero no => ?_⟩
    have both : ∀ x < n, (¬ Above parent v x → S x) ∧ (Above parent v x → (S x ↔ S v)) := by
      refine up t _ ⟨fun _ => zero, fun a => absurd a (above_zero nz)⟩ fun x hx nx ih => ?_
      by_cases e : x = v
      · subst e
        exact ⟨fun no => absurd .self no, fun _ => .rfl⟩
      · have s := survives t others no hx nx e
        rw [above_step e nx]
        exact ⟨fun h => s.mpr (ih.1 h), fun h => s.trans (ih.2 h)⟩
    have edge : S e.1 ↔ S e.2 :=
      no e (List.mem_eraseIdx_iff_getElem?.mpr ⟨j, (chord v hv nz).symm, some⟩)
    have top : S v := by
      by_cases h : Above parent v e.1
      · have out : ¬ Above parent v e.2 := fun h' => cross (iff_of_true h h')
        exact ((both _ ha).2 h).mp (edge.mpr ((both _ hb).1 out))
      · have h' : Above parent v e.2 :=
          Classical.byContradiction fun h' => cross (iff_of_false h h')
        exact ((both _ hb).2 h').mp (edge.mp ((both _ ha).1 h))
    intro x hx
    by_cases h : Above parent v x
    · exact ((both x hx).2 h).mpr top
    · exact (both x hx).1 h

omit t in
private theorem erase_perm {es : List (Nat × Nat)} (h : es[k]? = some e) :
    (es.erase e).Perm (es.eraseIdx k) := by
  refine List.Perm.cons_inv (a := e) ((List.perm_cons_erase (List.mem_of_getElem? h)).symm.trans ?_)
  induction es generalizing k with
  | nil => simp at h
  | cons d es ih =>
    cases k with
    | zero =>
      obtain rfl : d = e := by simpa using h
      exact .refl _
    | succ k =>
      exact ((ih (by simpa using h)).cons d).trans (.swap ..)

/-- The test made by the Rust classifier. -/
theorem irreducible_iff :
    Irreducible n es ↔ ∀ v < n, v ≠ 0 → Covered es n parent link rank v := by
  have erase {k : Nat} {e : Nat × Nat} (h : es[k]? = some e) :
      Connected n (es.erase e) ↔ Connected n (es.eraseIdx k) :=
    have p := erase_perm h
    ⟨fun c => c.perm fun _ m => p.mem_iff.mp m, fun c => c.perm fun _ m => p.mem_iff.mpr m⟩
  constructor
  · intro i v hv nz
    rw [← tree_edge_iff t hv nz]
    rcases t.edge v hv nz with h | h <;>
      exact (erase h).mp (i _ (List.mem_of_getElem? h))
  · intro all e he
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    rw [erase (List.getElem?_eq_getElem hk)]
    by_cases tree : ∃ u, u < n ∧ u ≠ 0 ∧ link u = k
    · obtain ⟨u, hu, nu, rfl⟩ := tree
      exact (tree_edge_iff t hu nu).mpr (all u hu nu)
    · exact chord_connected t fun u hu nu l => tree ⟨u, hu, nu, l⟩

end Trees

namespace Examples

/-- Two self-energies in a row are separated by one electron propagator. -/
theorem chain : classify ⟨[0], [1, 2, 3, 4], [1, 0, 3, 2]⟩ =
    ⟨[0], [4], [], 2, false, false⟩ := by decide +kernel

/-- Crossing the photons removes the bridge. -/
theorem crossed_chain : classify ⟨[0], [1, 2, 3, 4], [2, 3, 0, 1]⟩ =
    ⟨[0], [4], [], 2, true, false⟩ := by decide +kernel

/-- Of two parallel propagators neither is a bridge. A tadpole hangs on one. -/
theorem parallel : onePI ⟨[], [1, 0], [1, 0]⟩ = true ∧
    onePI ⟨[], [0, 1], [1, 0]⟩ = false := by decide +kernel

/-- The chain has a path as its spanning tree. Its edges are the three
fermions followed by the two photons. -/
theorem path : Tree 4 (Graph.edges ⟨[0], [1, 2, 3, 4], [1, 0, 3, 2]⟩)
    (fun v => v - 1) (fun v => v - 1) id :=
  ⟨by decide, by decide +kernel, by decide, by decide, by decide, by decide +kernel⟩

end Examples
end Canon.QEDGraph
