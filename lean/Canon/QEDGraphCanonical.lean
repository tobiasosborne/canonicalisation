import Canon.QEDGraph

/-!
# Canonical numbering along the fermion flow

`trace` is the traversal in the Rust source. It lays the open lines in label
order, then the line through the root, and then the line through every photon
partner. `trace_perm` says that this reaches the whole diagram and `trace_map`
that it commutes with isomorphisms. The least code over the permitted roots is
then a complete invariant, and its ties are the automorphisms.
-/

namespace Canon.QEDGraph

variable {g h : Graph} {n k v w r x : Nat} {s t σ τ : List Nat} {c d : Graph}

/-- Number the rest of the fermion line through `v`. -/
def lay (g : Graph) : Nat → List Nat → Nat → List Nat
  | 0, s, _ => s
  | fuel + 1, s, v =>
    if v < g.size ∧ v ∉ s then lay g fuel (s ++ [v]) (g.succ v) else s

/-- Lay the line reached by the photon at the vertex with number `i`. -/
def across (g : Graph) (s : List Nat) (i : Nat) : List Nat :=
  match s[i]? with
  | none => s
  | some v => lay g g.size s (g.mate v)

/-- The vertices in canonical order. -/
def trace (g : Graph) (root : Nat) : List Nat :=
  (List.range g.size).foldl (across g)
    (lay g g.size (g.incoming.foldl (lay g g.size) []) root)

/-- An external leg fixes the root. The first incoming line has priority. -/
def roots (g : Graph) : List Nat :=
  match g.incoming with
  | v :: _ => [v]
  | [] => match (List.range g.size).find? fun v => g.mate v == g.size with
    | some v => [v]
    | none => List.range g.size

/-- Renumber so that `s[i]` becomes `i`. -/
def code (g : Graph) (s : List Nat) : Graph where
  incoming := g.incoming.map (port (inverse s))
  next := s.map fun v => port (inverse s) (g.succ v)
  photon := s.map fun v => port (inverse s) (g.mate v)

def rooted (g : Graph) (r : Nat) : Graph := code g (trace g r)

/-! ## The traversal reaches every vertex once -/

private structure Partial (g : Graph) (s : List Nat) : Prop where
  nodup : s.Nodup
  sub : s ⊆ List.range g.size
  next : ∀ v ∈ s, g.succ v < g.size → g.succ v ∈ s

private theorem all_of_length (nd : s.Nodup) (sub : s ⊆ List.range n) (le : n ≤ s.length)
    (hv : v < n) : v ∈ s := by
  apply Classical.byContradiction
  intro out
  have := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset
    (List.cons_subset.mpr ⟨List.mem_range.mpr hv, sub⟩)
  rw [List.length_cons, List.length_range] at this
  omega

private theorem lay_spec (nd : s.Nodup) (sub : s ⊆ List.range g.size)
    (enough : g.size ≤ k + s.length) :
    let t := lay g k s v
    s <+: t ∧ t.Nodup ∧ t ⊆ List.range g.size ∧ (v < g.size → v ∈ t) ∧
      ∀ u ∈ t, u ∈ s ∨ (g.succ u < g.size → g.succ u ∈ t) := by
  induction k generalizing s v with
  | zero =>
    have m : v < g.size → v ∈ s := all_of_length nd sub (by omega)
    exact ⟨List.prefix_refl _, nd, sub, m, fun _ h => .inl h⟩
  | succ k ih =>
    dsimp only
    rw [lay]
    split
    · rename_i h
      have nd' : (s ++ [v]).Nodup := by
        refine List.nodup_append.mpr ⟨nd, by simp, fun x hx y hy e => h.2 ?_⟩
        exact e.trans (List.mem_singleton.mp hy) ▸ hx
      obtain ⟨pre, a, b, c, d⟩ := ih (v := g.succ v) nd'
        (List.append_subset.mpr ⟨sub, by simpa using h.1⟩)
        (by rw [List.length_append, List.length_singleton]; omega)
      refine ⟨(List.prefix_append _ _).trans pre, a, b, fun _ => pre.subset (by simp), ?_⟩
      intro u hu
      rcases d u hu with m | m
      · rcases List.mem_append.mp m with m | m
        · exact .inl m
        · rw [List.mem_singleton.mp m]
          exact .inr c
      · exact .inr m
    · rename_i h
      exact ⟨List.prefix_refl _, nd, sub, fun hv => Classical.byContradiction fun no => h ⟨hv, no⟩,
        fun _ h => .inl h⟩

private theorem Partial.lay (p : Partial g s) (v : Nat) :
    s <+: lay g g.size s v ∧ Partial g (lay g g.size s v) ∧
      (v < g.size → v ∈ QEDGraph.lay g g.size s v) := by
  obtain ⟨pre, a, b, c, d⟩ := lay_spec (g := g) (k := g.size) (v := v) p.nodup p.sub (by omega)
  refine ⟨pre, ⟨a, b, fun u hu lt => ?_⟩, c⟩
  exact (d u hu).elim (fun h => pre.subset (p.next u h lt)) (· lt)

private theorem lines_spec (vs : List Nat) (p : Partial g s) :
    let t := vs.foldl (lay g g.size) s
    s <+: t ∧ Partial g t ∧ ∀ v ∈ vs, v < g.size → v ∈ t := by
  induction vs generalizing s with
  | nil => exact ⟨List.prefix_refl _, p, by simp⟩
  | cons v vs ih =>
    obtain ⟨pre, q, m⟩ := p.lay v
    obtain ⟨pre', q', m'⟩ := ih q
    exact ⟨pre.trans pre', q', List.forall_mem_cons.mpr ⟨fun hv => pre'.subset (m hv), m'⟩⟩

private theorem across_spec (i : Nat) (p : Partial g s) :
    let t := (List.range i).foldl (across g) s
    s <+: t ∧ Partial g t ∧ ∀ j < i, ∀ v, t[j]? = some v → g.mate v < g.size → g.mate v ∈ t := by
  induction i with
  | zero => exact ⟨List.prefix_refl _, p, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ i ih =>
    dsimp only at ih ⊢
    rw [List.range_succ, List.foldl_append]
    generalize (List.range i).foldl (across g) s = t at ih ⊢
    obtain ⟨pre, q, m⟩ := ih
    rw [List.foldl_cons, List.foldl_nil, across]
    split
    · rename_i none
      refine ⟨pre, q, fun j hj v hv => ?_⟩
      have : j ≠ i := fun e => by rw [e, none] at hv; contradiction
      exact m j (by omega) v hv
    · rename_i v some
      obtain ⟨pre', q', m'⟩ := q.lay (g.mate v)
      refine ⟨pre.trans pre', q', fun j hj u hu => ?_⟩
      obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp some
      have old : t[j]? = Option.some u := by
        obtain ⟨rest, eq⟩ := pre'
        rwa [← eq, List.getElem?_append_left (by omega)] at hu
      by_cases e : j = i
      · subst e
        rw [some, Option.some.injEq] at old
        exact old ▸ m'
      · exact fun lt => pre'.subset (m j (by omega) u old lt)

private theorem Partial.nil (g : Graph) : Partial g [] :=
  ⟨List.nodup_nil, List.nil_subset _, by simp⟩

private theorem trace_spec (g : Graph) (r : Nat) :
    let lines := g.incoming.foldl (lay g g.size) []
    lay g g.size lines r <+: trace g r ∧ lines <+: trace g r ∧ Partial g (trace g r) ∧
      (∀ v ∈ g.incoming, v < g.size → v ∈ trace g r) ∧ (r < g.size → r ∈ trace g r) ∧
      ∀ v ∈ trace g r, g.mate v < g.size → g.mate v ∈ trace g r := by
  obtain ⟨_, p, m⟩ := lines_spec g.incoming (.nil g)
  obtain ⟨pre, q, hr⟩ := p.lay r
  obtain ⟨pre', q', far⟩ := across_spec g.size q
  refine ⟨pre', pre.trans pre', q', fun v hv lt => (pre.trans pre').subset (m v hv lt),
    fun lt => pre'.subset (hr lt), fun v hv => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  have le := q'.nodup.length_le_of_subset q'.sub
  rw [List.length_range] at le
  exact far j (Nat.lt_of_lt_of_le hj le) _ (List.getElem?_eq_getElem hj)

theorem trace_perm (a : Diagram g) (hr : r < g.size) :
    (trace g r).Perm (List.range g.size) := by
  obtain ⟨_, _, p, m, h, far⟩ := trace_spec g r
  exact full a p.nodup p.sub (fun v hv => m v hv (a.starts v hv)) (List.ne_nil_of_mem (h hr))
    p.next far

/-! ## Naturality -/

section Natural
variable (a : Valid g) (f : Iso σ g h)
include f

private theorem Iso.lt_iff : port σ v < h.size ↔ v < g.size := by
  rw [f.size, port_lt f.perm]

private theorem Iso.mem_iff : port σ v ∈ s.map (port σ) ↔ v ∈ s :=
  ⟨fun m => let ⟨_, hw, e⟩ := List.mem_map.mp m; port_inj f.perm e ▸ hw,
    fun m => List.mem_map.mpr ⟨v, m, rfl⟩⟩

private theorem lay_map (k : Nat) (s : List Nat) (v : Nat) :
    lay h k (s.map (port σ)) (port σ v) = (lay g k s v).map (port σ) := by
  induction k generalizing s v with
  | zero => rfl
  | succ k ih =>
    have same : (port σ v < h.size ∧ port σ v ∉ s.map (port σ)) ↔ (v < g.size ∧ v ∉ s) := by
      rw [f.lt_iff, f.mem_iff]
    rw [lay, lay]
    by_cases c : v < g.size ∧ v ∉ s
    · rw [ite_eq_left (same.mpr c), ite_eq_left c, f.next v c.1, ← ih, List.map_append]
      rfl
    · rw [ite_eq_right (mt same.mp c), ite_eq_right c]

private theorem lines_map (vs s : List Nat) :
    (vs.map (port σ)).foldl (lay h g.size) (s.map (port σ)) =
      (vs.foldl (lay g g.size) s).map (port σ) := by
  induction vs generalizing s with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, lay_map f]
    exact ih _

include a

private theorem Iso.mate_all (v : Nat) : h.mate (port σ v) = port σ (g.mate v) := by
  by_cases hv : v < g.size
  · exact f.photon v hv
  · have le := Nat.le_of_not_lt hv
    have e : g.mate v = v := by
      rw [Graph.mate, List.getElem?_eq_none (a.lengths ▸ le)]; rfl
    rw [e, port_of_le f.perm le, Graph.mate,
      List.getElem?_eq_none (f.photons ▸ a.lengths ▸ le)]
    rfl

private theorem across_map (s : List Nat) (i : Nat) :
    across h (s.map (port σ)) i = (across g s i).map (port σ) := by
  rw [across, across, List.getElem?_map]
  cases s[i]? with
  | none => rfl
  | some v => simp only [Option.map_some, f.mate_all a, f.size, lay_map f]

/-- An isomorphism carries every traversal to the traversal from the image root. -/
theorem trace_map (r : Nat) : trace h (port σ r) = (trace g r).map (port σ) := by
  have all (is s : List Nat) : is.foldl (across h) (s.map (port σ)) =
      (is.foldl (across g) s).map (port σ) := by
    induction is generalizing s with
    | nil => rfl
    | cons i is ih => rw [List.foldl_cons, List.foldl_cons, across_map a f, ih]
  have start := lines_map f g.incoming []
  rw [List.map_nil] at start
  rw [trace, f.incoming, f.size, start, lay_map f]
  exact all _ _

omit a

theorem mem_roots (b : Valid h) (hr : r ∈ roots g) : port σ r ∈ roots h := by
  unfold roots at hr ⊢
  rw [f.incoming]
  cases hi : g.incoming with
  | cons v vs =>
    rw [hi] at hr
    simp only [List.mem_singleton] at hr
    simp [hr]
  | nil =>
    rw [hi] at hr
    simp only [List.map_nil] at hr ⊢
    have fixed : port σ g.size = g.size := port_of_le f.perm (Nat.le_refl _)
    cases hf : (List.range h.size).find? fun v => h.mate v == h.size with
    | some w =>
      have hw := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      have ew : h.mate w = h.size := by simpa using List.find?_some hf
      cases hg : (List.range g.size).find? fun v => g.mate v == g.size with
      | some v =>
        have hv := List.mem_range.mp (List.mem_of_find?_eq_some hg)
        have ev : g.mate v = g.size := by simpa using List.find?_some hg
        rw [hg] at hr
        rw [List.mem_singleton.mp hr, List.mem_singleton]
        apply b.mate_inj (f.lt_iff.mpr hv) hw
        rw [f.photon v hv, ev, fixed, ew, f.size]
      | none =>
        have back := f.symm.photon w hw
        rw [ew, port_of_le (f.symm.perm) (Nat.le_refl _), f.size] at back
        have := List.find?_eq_none.mp hg (port (inverse σ) w)
          (List.mem_range.mpr (f.symm.lt_iff.mpr hw))
        simp [back] at this
    | none =>
      cases hg : (List.range g.size).find? fun v => g.mate v == g.size with
      | some v =>
        have hv := List.mem_range.mp (List.mem_of_find?_eq_some hg)
        have ev : g.mate v = g.size := by simpa using List.find?_some hg
        have := List.find?_eq_none.mp hf (port σ v) (List.mem_range.mpr (f.lt_iff.mpr hv))
        rw [f.photon v hv, ev, fixed, f.size] at this
        simp at this
      | none =>
        rw [hg] at hr
        exact List.mem_range.mpr (f.lt_iff.mpr (List.mem_range.mp hr))

end Natural

theorem roots_bound (a : Diagram g) (hr : r ∈ roots g) : r < g.size := by
  unfold roots at hr
  split at hr
  · rename_i v _ e
    exact a.starts r (by rw [List.mem_singleton.mp hr, e]; exact List.mem_cons_self)
  · split at hr
    · rename_i hf
      rw [List.mem_singleton.mp hr]
      exact List.mem_range.mp (List.mem_of_find?_eq_some hf)
    · exact List.mem_range.mp hr

theorem roots_nonempty (a : Diagram g) : roots g ≠ [] := by
  unfold roots
  split
  · simp
  · split
    · simp
    · exact fun e => Nat.ne_of_gt a.connected.1 (List.range_eq_nil.mp e)

/-- The least root is found first. -/
theorem roots_sorted (g : Graph) : (roots g).Pairwise (· < ·) := by
  unfold roots
  split
  · simp
  · split
    · simp
    · exact List.pairwise_lt_range

/-- Every permitted root receives number zero. -/
theorem trace_root (a : Diagram g) (hr : r ∈ roots g) :
    port (inverse (trace g r)) r = 0 := by
  have lt := roots_bound a hr
  have first {v : Nat} (hv : v < g.size) : [v] <+: lay g g.size [] v := by
    obtain ⟨m, e⟩ : ∃ m, g.size = m + 1 := ⟨g.size - 1, by omega⟩
    rw [e, lay, ite_eq_left ⟨e ▸ hv, by simp⟩]
    exact (lay_spec (by simp) (by simpa using hv) (by simp; omega)).1
  obtain ⟨start, lines, _⟩ := trace_spec g r
  have pre : [r] <+: trace g r := by
    unfold roots at hr
    split at hr
    · rename_i v vs e
      rw [List.mem_singleton.mp hr] at lt lines ⊢
      rw [e, List.foldl_cons] at lines
      have p := ((Partial.nil g).lay v).2.1
      exact ((first lt).trans (lines_spec vs p).1).trans lines
    · rename_i e
      rw [e] at start
      exact (first lt).trans start
  rw [(port_inverse (trace_perm a lt) lt).1]
  obtain ⟨t, e⟩ := pre
  rw [← e]
  simp

/-! ## Codes -/

theorem code_iso (a : Valid g) (p : s.Perm (List.range g.size)) :
    Iso (inverse s) g (code g s) := by
  have len : s.length = g.size := p.length_eq.trans List.length_range
  have at_ {v : Nat} (hv : v < g.size) :
      ∃ hi : port (inverse s) v < s.length, s[port (inverse s) v] = v := by
    obtain ⟨e, lt, _⟩ := port_inverse p hv
    rw [e]
    exact ⟨len ▸ lt, List.getElem_idxOf (len ▸ lt)⟩
  refine ⟨inverse_perm p, ?_, ?_, rfl, ?_, ?_⟩
  · simp [code, Graph.size, len]
  · simp [code, len, a.lengths]
  · intro v hv
    obtain ⟨hi, e⟩ := at_ hv
    rw [Graph.succ, code]
    dsimp only
    rw [List.getElem?_map, List.getElem?_eq_getElem hi, e]
    rfl
  · intro v hv
    obtain ⟨hi, e⟩ := at_ hv
    rw [Graph.mate, code]
    dsimp only
    rw [List.getElem?_map, List.getElem?_eq_getElem hi, e]
    rfl

theorem rooted_iso (a : Diagram g) (hr : r ∈ roots g) :
    Iso (inverse (trace g r)) g (rooted g r) :=
  code_iso a.toValid (trace_perm a (roots_bound a hr))

/-- The code from a root forgets the original numbering. -/
theorem rooted_map (a : Diagram g) (b : Diagram h) (f : Iso σ g h) (hr : r ∈ roots g) :
    rooted h (port σ r) = rooted g r := by
  have p := trace_perm a (roots_bound a hr)
  have hr' := mem_roots f b.toValid hr
  have e := f.trans (rooted_iso b hr')
  have same : compose σ (inverse (trace h (port σ r))) = inverse (trace g r) := by
    rw [trace_map a.toValid f]
    change compose σ (inverse (compose (trace g r) σ)) = _
    have q : (compose (trace g r) σ).Perm (List.range g.size) := compose_perm p f.perm
    refine list_eq (compose_perm f.perm (inverse_perm q) |>.length_eq.trans List.length_range)
      (inverse_perm p |>.length_eq.trans List.length_range) fun x hx => ?_
    obtain ⟨i, hi, back⟩ := port_inverse p hx
    rw [port_compose f.perm (inverse_perm q), i]
    conv => lhs; rw [← back, ← port_compose p f.perm]
    exact port_inverse_port q hi
  rw [same] at e
  exact e.unique a.lengths (rooted_iso a hr)

/-! ## The least code -/

/-- Lexicographic order on the three tables of diagrams with the same size and
legs. This is the derived order in Rust. -/
def Graph.key (g : Graph) : List Nat := g.incoming ++ (g.next ++ g.photon)

/-- A strictly smaller code replaces the current one, so the first root wins. -/
def least (g : Graph) : Graph :=
  (roots g).foldl (fun c r => if (rooted g r).key < c.key then rooted g r else c)
    (rooted g ((roots g).headD 0))

def ties (g : Graph) : List Nat := (roots g).filter fun r => decide (rooted g r = least g)

structure Canonical where
  graph : Graph
  image : List Nat
  order : Nat
  orbit : List Nat
  deriving DecidableEq, Repr

def result (g : Graph) : Canonical :=
  let image := inverse (trace g ((ties g).headD 0))
  { graph := least g
    image
    order := (ties g).length
    orbit := (List.range g.size).filter fun v => decide (v ∈ (ties g).map (port image)) }

def canonicalise (g : Graph) : Option Canonical := if diagram g then some (result g) else none

private theorem least_fold (rs : List Nat) (c : Graph) :
    let d := rs.foldl (fun c r => if (rooted g r).key < c.key then rooted g r else c) c
    (d = c ∨ ∃ r ∈ rs, d = rooted g r) ∧ d.key ≤ c.key ∧ ∀ r ∈ rs, d.key ≤ (rooted g r).key := by
  induction rs generalizing c with
  | nil => exact ⟨.inl rfl, List.le_refl _, by simp⟩
  | cons r rs ih =>
    dsimp only at ih ⊢
    rw [List.foldl_cons]
    obtain ⟨m, le, all⟩ := ih (if (rooted g r).key < c.key then rooted g r else c)
    split at m <;> rename_i lt
    · rw [ite_eq_left lt] at le all ⊢
      refine ⟨.inr ?_, List.le_trans le (List.le_of_lt lt), List.forall_mem_cons.mpr ⟨le, all⟩⟩
      rcases m with m | ⟨x, hx, m⟩
      · exact ⟨r, List.mem_cons_self, m⟩
      · exact ⟨x, List.mem_cons_of_mem _ hx, m⟩
    · rw [ite_eq_right lt] at le all ⊢
      refine ⟨m.imp_right fun ⟨x, hx, m⟩ => ⟨x, List.mem_cons_of_mem _ hx, m⟩, le,
        List.forall_mem_cons.mpr ⟨List.le_trans le (List.not_lt.mp lt), all⟩⟩

theorem least_spec (a : Diagram g) :
    (∃ r ∈ roots g, least g = rooted g r) ∧ ∀ r ∈ roots g, (least g).key ≤ (rooted g r).key := by
  obtain ⟨m, _, all⟩ := least_fold (g := g) (roots g) (rooted g ((roots g).headD 0))
  refine ⟨m.elim (fun e => ⟨_, ?_, e⟩) id, all⟩
  cases h : roots g with
  | nil => exact absurd h (roots_nonempty a)
  | cons r rs => simp

private theorem key_inj (hi : c.incoming.length = d.incoming.length) (hn : c.size = d.size)
    (e : c.key = d.key) : c = d := by
  obtain ⟨x, rest⟩ := List.append_inj e hi
  obtain ⟨y, z⟩ := List.append_inj rest hn
  cases c
  cases d
  exact Graph.mk.injEq .. ▸ ⟨x, y, z⟩

/-- Two connected diagrams have the same least code iff they are isomorphic. -/
theorem least_eq_iff (a : Diagram g) (b : Diagram h) : least g = least h ↔ Same g h := by
  constructor
  · intro e
    obtain ⟨⟨r, hr, x⟩, _⟩ := least_spec a
    obtain ⟨⟨q, hq, y⟩, _⟩ := least_spec b
    have f := rooted_iso a hr
    rw [← x, e, y] at f
    exact ⟨_, f.trans (rooted_iso b hq).symm⟩
  · rintro ⟨σ, f⟩
    have half {g h : Graph} {σ : List Nat} (a : Diagram g) (b : Diagram h) (f : Iso σ g h) :
        (least h).key ≤ (least g).key := by
      obtain ⟨⟨r, hr, x⟩, _⟩ := least_spec a
      rw [x, ← rooted_map a b f hr]
      exact (least_spec b).2 _ (mem_roots f b.toValid hr)
    obtain ⟨⟨r, hr, x⟩, _⟩ := least_spec a
    obtain ⟨⟨q, hq, y⟩, _⟩ := least_spec b
    have i := rooted_iso a hr
    have j := rooted_iso b hq
    rw [← x] at i
    rw [← y] at j
    refine key_inj ?_ ?_ (List.le_antisymm (half b a f.symm) (half a b f))
    · rw [i.incoming, j.incoming, f.incoming]; simp
    · rw [i.size, j.size, f.size]

/-! ## Ties are automorphisms -/

theorem mem_ties : r ∈ ties g ↔ r ∈ roots g ∧ rooted g r = least g := by
  simp [ties]

theorem ties_head (a : Diagram g) :
    (ties g).headD 0 ∈ ties g ∧ ∀ r ∈ ties g, (ties g).headD 0 ≤ r := by
  obtain ⟨⟨r, hr, e⟩, _⟩ := least_spec a
  have m := mem_ties.mpr ⟨hr, e.symm⟩
  have sorted : (ties g).Pairwise (· < ·) := (roots_sorted g).filter _
  cases h : ties g with
  | nil => rw [h] at m; contradiction
  | cons x xs =>
    rw [h] at sorted
    refine ⟨List.mem_cons_self, List.forall_mem_cons.mpr ⟨Nat.le_refl _, fun y hy => ?_⟩⟩
    exact Nat.le_of_lt (List.rel_of_pairwise_cons sorted hy)

theorem ties_iso (a : Diagram g) (hr : r ∈ ties g) :
    Iso (inverse (trace g r)) g (least g) := by
  obtain ⟨m, e⟩ := mem_ties.mp hr
  exact e ▸ rooted_iso a m

/-- The automorphism taking the chosen root to another tie. -/
def symmetry (g : Graph) (r : Nat) : List Nat :=
  compose (result g).image (inverse (inverse (trace g r)))

theorem image_iso (a : Diagram g) : Iso (result g).image g (least g) :=
  ties_iso a (ties_head a).1

theorem image_root (a : Diagram g) : port (result g).image ((ties g).headD 0) = 0 :=
  trace_root a (mem_ties.mp (ties_head a).1).1

theorem symmetry_iso (a : Diagram g) (hr : r ∈ ties g) : Iso (symmetry g r) g g :=
  (image_iso a).trans (ties_iso a hr).symm

theorem symmetry_root (a : Diagram g) (hr : r ∈ ties g) :
    port (symmetry g r) ((ties g).headD 0) = r := by
  have hm := (mem_ties.mp hr).1
  have p := inverse_perm (trace_perm a (roots_bound a hm))
  rw [symmetry, port_compose (image_iso a).perm (inverse_perm p), image_root a]
  conv => lhs; rw [← trace_root a hm]
  exact port_inverse_port p (roots_bound a hm)

/-- An automorphism permutes the ties. -/
theorem ties_map (a : Diagram g) (f : Iso σ g g) (hr : r ∈ ties g) : port σ r ∈ ties g := by
  obtain ⟨m, e⟩ := mem_ties.mp hr
  exact mem_ties.mpr ⟨mem_roots f a.toValid m, (rooted_map a a f m).trans e⟩

/-- All automorphisms, one for each tie. -/
def symmetries (g : Graph) : List (List Nat) := (ties g).map (symmetry g)

theorem mem_symmetries (a : Diagram g) : σ ∈ symmetries g ↔ Iso σ g g := by
  rw [symmetries, List.mem_map]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact symmetry_iso a hr
  · intro f
    have hr := ties_map a f (ties_head a).1
    exact ⟨_, hr, (symmetry_iso a hr).rigid a a.toValid f
      (roots_bound a (mem_ties.mp (ties_head a).1).1) (symmetry_root a hr)⟩

theorem symmetries_nodup (a : Diagram g) : (symmetries g).Nodup := by
  rw [symmetries, List.Nodup, List.pairwise_map]
  have nd : (ties g).Pairwise (· ≠ ·) := ((roots_sorted g).filter _).imp Nat.ne_of_lt
  refine nd.imp_of_mem fun hr hq ne e => ne ?_
  rw [← symmetry_root a hr, e, symmetry_root a hq]

/-! ## Results for the complete function -/

theorem canonicalise_isSome (g : Graph) : (canonicalise g).isSome ↔ Diagram g := by
  rw [canonicalise, ← diagram_iff]
  split <;> simp_all

variable {p q : Canonical}

theorem canonicalise_eq (e : canonicalise g = some p) : Diagram g ∧ result g = p := by
  unfold canonicalise at e
  split at e
  · rename_i d
    exact ⟨(diagram_iff g).mp d, Option.some.inj e⟩
  · contradiction

/-- The returned image carries the input to the representative. -/
theorem transport (e : canonicalise g = some p) : Iso p.image g p.graph := by
  obtain ⟨a, rfl⟩ := canonicalise_eq e
  exact image_iso a

/-- Equality of representatives decides equivalence. -/
theorem complete (e : canonicalise g = some p) (f : canonicalise h = some q) :
    p.graph = q.graph ↔ Same g h := by
  obtain ⟨a, rfl⟩ := canonicalise_eq e
  obtain ⟨b, rfl⟩ := canonicalise_eq f
  exact least_eq_iff a b

/-- The order counts a complete list of automorphisms without repetitions. -/
theorem order_exact (e : canonicalise g = some p) :
    (symmetries g).Nodup ∧ (symmetries g).length = p.order ∧
      ∀ σ, σ ∈ symmetries g ↔ Iso σ g g := by
  obtain ⟨a, rfl⟩ := canonicalise_eq e
  exact ⟨symmetries_nodup a, List.length_map _, fun _ => mem_symmetries a⟩

/-- Among the roots related by a symmetry, the least one is numbered zero. -/
theorem least_root (e : canonicalise g = some p) (zero : port p.image v = 0) (f : Iso σ g g) :
    v ≤ port σ v := by
  obtain ⟨a, rfl⟩ := canonicalise_eq e
  obtain ⟨m, le⟩ := ties_head a
  have : v = (ties g).headD 0 := port_inj (image_iso a).perm (zero.trans (image_root a).symm)
  exact this ▸ le _ (ties_map a f m)

/-- Without external legs vertex zero is numbered zero iff its own traversal
is a least one. A generator can use this to accept one rooting per orbit. -/
theorem zero_iff (e : canonicalise g = some p) (vacuum : roots g = List.range g.size) :
    port p.image 0 = 0 ↔ rooted g 0 = p.graph := by
  obtain ⟨a, rfl⟩ := canonicalise_eq e
  obtain ⟨m, le⟩ := ties_head a
  constructor
  · intro z
    have : 0 = (ties g).headD 0 := port_inj (image_iso a).perm (z.trans (image_root a).symm)
    exact (mem_ties.mp (this ▸ m)).2
  · intro z
    have h := le 0 (mem_ties.mpr ⟨vacuum ▸ List.mem_range.mpr a.connected.1, z⟩)
    have : (ties g).headD 0 = 0 := Nat.eq_zero_of_le_zero h
    have root := image_root a
    rwa [this] at root

/-- The orbit lists where the automorphisms of the representative take zero. -/
theorem orbit_exact (e : canonicalise g = some p) :
    p.orbit.Pairwise (· < ·) ∧ p.orbit.length = p.order ∧
      ∀ w, w ∈ p.orbit ↔ ∃ τ, Iso τ p.graph p.graph ∧ port τ 0 = w := by
  obtain ⟨a, rfl⟩ := canonicalise_eq e
  have f := image_iso a
  have mem (w : Nat) : w ∈ (result g).orbit ↔ ∃ r ∈ ties g, port (result g).image r = w := by
    change w ∈ (List.range g.size).filter _ ↔ _
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_map]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain ⟨r, hr, rfl⟩ := h
    exact (port_lt f.perm).mpr (roots_bound a (mem_ties.mp hr).1)
  have sorted : (result g).orbit.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  refine ⟨sorted, ?_, fun w => (mem w).trans ⟨?_, ?_⟩⟩
  · have nd : ((ties g).map (port (result g).image)).Nodup := by
      rw [List.Nodup, List.pairwise_map]
      exact ((roots_sorted g).filter _).imp fun lt e => Nat.ne_of_lt lt (port_inj f.perm e)
    have perm := (List.perm_ext_iff_of_nodup (sorted.imp Nat.ne_of_lt) nd).mpr fun w =>
      (mem w).trans List.mem_map.symm
    exact perm.length_eq.trans (List.length_map _)
  · rintro ⟨r, hr, rfl⟩
    refine ⟨_, (f.symm.trans (symmetry_iso a hr)).trans f, ?_⟩
    have s := (symmetry_iso a hr).perm
    have i := inverse_perm f.perm
    rw [port_compose (compose_perm i s) f.perm, port_compose i s]
    conv => lhs; rw [← image_root a]
    rw [port_inverse_port f.perm (roots_bound a (mem_ties.mp (ties_head a).1).1),
      symmetry_root a hr]
  · rintro ⟨τ, t, rfl⟩
    have z : τ.Perm (List.range g.size) := f.size ▸ t.perm
    have loop := (f.trans t).trans f.symm
    refine ⟨_, ties_map a loop (ties_head a).1, ?_⟩
    have i := inverse_perm f.perm
    rw [port_compose (compose_perm f.perm z) i, port_compose f.perm z, image_root a]
    have lt : port τ 0 < g.size := (port_lt z).mpr a.connected.1
    obtain ⟨x, _, y⟩ := port_inverse f.perm lt
    rw [x]
    exact y

/-- A diagram with an external leg has only the trivial automorphism. -/
def Boundary (g : Graph) : Prop := g.incoming ≠ [] ∨ ∃ v < g.size, g.size ≤ g.mate v

theorem Boundary.roots (a : Diagram g) (b : Boundary g) : ∃ r, roots g = [r] := by
  unfold QEDGraph.roots
  split
  · exact ⟨_, rfl⟩
  · rename_i none
    obtain ⟨v, hv, le⟩ := b.resolve_left (fun h => h none)
    have mem (x : Nat) : x ∈ g.externalPhotons ↔ ∃ v < g.size, g.mate v = x ∧ g.size ≤ x := by
      rw [Graph.externalPhotons, photon_eq a.lengths]
      simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
      exact ⟨fun ⟨⟨v, a, b⟩, c⟩ => ⟨v, a, b, c⟩, fun ⟨v, a, b, c⟩ => ⟨⟨v, a, b⟩, c⟩⟩
    have some := (mem (g.mate v)).mpr ⟨v, hv, rfl, le⟩
    have first : g.size ∈ g.externalPhotons := by
      refine a.labels.mem_iff.mpr (List.mem_map.mpr ⟨0, List.mem_range.mpr ?_, rfl⟩)
      exact List.length_pos_of_mem some
    obtain ⟨w, hw, e, _⟩ := (mem g.size).mp first
    split
    · exact ⟨_, rfl⟩
    · rename_i no
      have := List.find?_eq_none.mp no w (List.mem_range.mpr hw)
      simp [e] at this

theorem boundary_order (e : canonicalise g = some p) (b : Boundary g) : p.order = 1 := by
  obtain ⟨a, rfl⟩ := canonicalise_eq e
  obtain ⟨r, hr⟩ := b.roots a
  have pos := List.length_pos_of_mem (ties_head a).1
  have le : (ties g).length ≤ (roots g).length := List.length_filter_le _ _
  rw [hr, List.length_singleton] at le
  exact Nat.le_antisymm le pos

theorem boundary_trivial (a : Diagram g) (b : Boundary g) (f : Iso σ g g) :
    σ = List.range g.size := by
  obtain ⟨r, hr⟩ := b.roots a
  have m : r ∈ roots g := by rw [hr]; exact List.mem_singleton.mpr rfl
  have fixed := mem_roots f a.toValid m
  rw [hr, List.mem_singleton] at fixed
  have hv := roots_bound a m
  refine f.rigid a a.toValid (.refl g) hv (fixed.trans ?_)
  rw [port, List.getElem?_range hv]
  rfl

/-- Canonical diagrams are their own representatives, with the identity as image. -/
theorem idempotent (e : canonicalise g = some p) :
    ∃ q, canonicalise p.graph = some q ∧ q.graph = p.graph ∧ q.image = List.range g.size ∧
      q.order = p.order ∧ q.orbit = p.orbit := by
  have f := transport e
  have b := f.diagram (canonicalise_eq e).1
  have eq : canonicalise p.graph = some (result p.graph) := by
    rw [canonicalise, (diagram_iff _).mpr b]; rfl
  have same := (complete eq e).mpr ⟨_, f.symm⟩
  have i := transport eq
  rw [same] at i
  obtain ⟨sorted, len, mem⟩ := orbit_exact e
  obtain ⟨sorted', len', mem'⟩ := orbit_exact eq
  rw [same] at mem'
  have orbits : (result p.graph).orbit = p.orbit :=
    (List.perm_ext_iff_of_nodup (sorted'.imp Nat.ne_of_lt) (sorted.imp Nat.ne_of_lt)).mpr
      (fun w => (mem' w).trans (mem w).symm) |>.eq_of_pairwise
        (fun _ _ _ _ lt gt => absurd lt (Nat.lt_asymm gt)) sorted' sorted
  refine ⟨_, eq, same, ?_, ?_, orbits⟩
  · -- The least tie of the representative is zero, since zero is a tie.
    have hz : 0 < p.graph.size := b.connected.1
    obtain ⟨a, rfl⟩ := canonicalise_eq e
    obtain ⟨m, le⟩ := ties_head b
    have zero : 0 ∈ ties (result g).graph := by
      have h := (mem_ties.mp (ties_head a).1)
      refine mem_ties.mpr ⟨?_, ?_⟩
      · exact image_root a ▸ mem_roots f b.toValid h.1
      · rw [← image_root a, rooted_map a b f h.1, h.2]
        exact same.symm
    have root := image_root b
    rw [Nat.eq_zero_of_le_zero (le 0 zero)] at root
    have r := i.rigid b b.toValid (.refl _) hz
      (root.trans (show 0 = port (List.range _) 0 by rw [port, List.getElem?_range hz]; rfl))
    rw [r, f.size]
  · rw [← len', orbits, len]

/-! ## Deciding symmetries by propagation

The Rust checker sends vertex zero to a proposed root and follows both ports.
It tests that the ports are respected and need not test injectivity. -/

private theorem perm_of_subset {l m : List Nat} (nd : l.Nodup) (sub : l ⊆ m)
    (le : m.length ≤ l.length) : l.Perm m := by
  induction l generalizing m with
  | nil => rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp le)]
  | cons x xs ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.mp nd
    have mem := sub List.mem_cons_self
    have move := List.perm_cons_erase mem
    refine (List.Perm.cons x (ih nd (fun y hy => ?_) ?_)).trans move.symm
    · have ne : y ≠ x := fun e => out (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hy))
    · have := move.length_eq
      simp only [List.length_cons] at this le
      omega

theorem endomorphism (a : Diagram g) (vacuum : ¬ Boundary g) (f : Nat → Nat)
    (into : ∀ v < g.size, f v < g.size)
    (next : ∀ v < g.size, f (g.succ v) = g.succ (f v))
    (photon : ∀ v < g.size, f (g.mate v) = g.mate (f v)) :
    Iso ((List.range g.size).map f) g g := by
  have none : g.incoming = [] := Classical.byContradiction fun h => vacuum (.inl h)
  have inner (v : Nat) (hv : v < g.size) : g.succ v < g.size := by
    simpa [none] using a.succ_bound hv
  have inner' (v : Nat) (hv : v < g.size) : g.mate v < g.size :=
    Nat.lt_of_not_le fun h => vacuum (.inr ⟨v, hv, h⟩)
  let s := (List.range g.size).filter fun w => decide (w ∈ (List.range g.size).map f)
  have mem (w : Nat) : w ∈ s ↔ ∃ v < g.size, f v = w := by
    simp only [s, List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_map]
    exact ⟨And.right, fun ⟨v, hv, e⟩ => ⟨e ▸ into v hv, v, hv, e⟩⟩
  have onto := full a (s := s) (List.nodup_range.filter _)
    (fun _ h => (List.mem_filter.mp h).1) (by simp [none])
    (List.ne_nil_of_mem ((mem _).mpr ⟨0, a.connected.1, rfl⟩))
    (fun w hw _ => by
      obtain ⟨v, hv, rfl⟩ := (mem w).mp hw
      exact (mem _).mpr ⟨_, inner v hv, next v hv⟩)
    (fun w hw _ => by
      obtain ⟨v, hv, rfl⟩ := (mem w).mp hw
      exact (mem _).mpr ⟨_, inner' v hv, photon v hv⟩)
  have p : ((List.range g.size).map f).Perm (List.range g.size) := by
    refine (perm_of_subset List.nodup_range (fun w hw => ?_) (by simp)).symm
    obtain ⟨v, hv, e⟩ := (mem w).mp (onto.mem_iff.mpr hw)
    exact List.mem_map.mpr ⟨v, List.mem_range.mpr hv, e⟩
  have val (v : Nat) (hv : v < g.size) : port ((List.range g.size).map f) v = f v := by
    rw [port, List.getElem?_map, List.getElem?_range hv]; rfl
  refine ⟨p, rfl, rfl, by simp [none], fun v hv => ?_, fun v hv => ?_⟩
  · rw [val v hv, val _ (inner v hv), next v hv]
  · rw [val v hv, val _ (inner' v hv), photon v hv]

namespace Examples

/-- A loop of four vertices with crossed photons has all four rotations. -/
def crossed : Graph := ⟨[], [1, 2, 3, 0], [2, 3, 0, 1]⟩

theorem crossed_order :
    canonicalise crossed = some ⟨crossed, [0, 1, 2, 3], 4, [0, 1, 2, 3]⟩ := by decide +kernel

/-- A tadpole on an electron line. The line is numbered before the loop. -/
theorem tadpole : canonicalise ⟨[1], [0, 2], [1, 0]⟩ =
    some ⟨⟨[0], [2, 1], [1, 0]⟩, [1, 0], 1, [0]⟩ := by decide +kernel

/-- Three photons between two loops know the relative orientation. -/
theorem ladders : ¬ Same ⟨[], [1, 2, 0, 4, 5, 3], [3, 4, 5, 0, 1, 2]⟩
    ⟨[], [1, 2, 0, 4, 5, 3], [3, 5, 4, 0, 2, 1]⟩ := by
  rw [← least_eq_iff (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- Reciprocity, distinct targets and connectivity are separate conditions. -/
theorem rejected :
    canonicalise ⟨[], [1, 2, 0], [1, 2, 0]⟩ = none ∧
    canonicalise ⟨[], [1, 1], [1, 0]⟩ = none ∧
    canonicalise ⟨[], [0, 1], [2, 3]⟩ = none ∧
    canonicalise ⟨[], [], []⟩ = none := by decide +kernel

/-- A transport with two images exchanged fails. -/
theorem altered : isIso [0, 1, 2, 3] crossed crossed = true ∧
    isIso [1, 0, 2, 3] crossed crossed = false := by decide +kernel

end Examples

end Canon.QEDGraph
