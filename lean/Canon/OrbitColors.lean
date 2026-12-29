import Canon.CosetBound

/-!
# Shared projected orbit minima for coset replay

A colour is the least element of a point orbit. Process the chain from the
deepest suffix, joining the endpoints of each representative's point edges.
A union that joins distinct classes rewrites the colour vector once.
-/

namespace Canon.OrbitColors

open Composition Schreier Embedding CosetBound

variable {G : Type} {K : Group G} {n m : Nat} {A : RightAction K (Fin n)} {D : List G}

abbrev Colors (n : Nat) := Vector (Fin n) n
abbrev Edge (n : Nat) := Fin n × Fin n

private def repaint (a b k : Fin n) : Fin n :=
  if k = a ∨ k = b then min a b else k

private def join (e : Edge n) (c : Colors n) : Colors n :=
  let a := c[e.1.val]
  let b := c[e.2.val]
  if a = b then c else c.map (repaint a b)

private theorem join_at (e : Edge n) (c : Colors n) (i : Fin n) :
    (join e c)[i.val] = repaint c[e.1.val] c[e.2.val] c[i.val] := by
  unfold join
  dsimp only
  split
  · rename_i h
    simp only [h]
    unfold repaint
    split
    · rename_i same
      exact (same.elim id id).trans (Std.min_eq_or.elim id id).symm
    · rfl
  · exact Vector.getElem_map _ _

private theorem trans {i j k : Fin n} (u : InOrbit A i D j) (v : InOrbit A j D k) :
    InOrbit A i D k := by
  obtain ⟨g, hg, rfl⟩ := v
  exact u.act hg

private theorem symm {i j : Fin n} (h : InOrbit A i D j) : InOrbit A j D i := by
  obtain ⟨g, hg, rfl⟩ := h
  exact ⟨_, .inv hg, by rw [RightAction.act_mul, Group.mul_inv, RightAction.act_one]⟩

private structure Good (A : RightAction K (Fin n)) (D : List G) (es : List (Edge n))
    (c : Colors n) : Prop where
  low : ∀ i : Fin n, c[i.val] ≤ i
  reachable : ∀ i : Fin n, InOrbit A i D c[i.val]
  links : ∀ e ∈ es, c[e.1.val] = c[e.2.val]

private theorem Good.extend {es : List (Edge n)} {c : Colors n} {e : Edge n}
    (h : Good A D es c) (edge : InOrbit A e.1 D e.2) : Good A D (e :: es) (join e c) := by
  have bridge := trans (symm (h.reachable e.1)) (trans edge (h.reachable e.2))
  constructor
  · intro i
    rw [join_at]
    refine Fin.le_trans ?_ (h.low i)
    unfold repaint
    split
    · rename_i same
      rcases same with eq | eq
      · rw [eq]; exact Std.min_le_left
      · rw [eq]; exact Std.min_le_right
    · exact Fin.le_refl _
  · intro i
    rw [join_at]
    apply trans (h.reachable i)
    unfold repaint
    split
    · rename_i same
      rcases same with eq | eq
      · rw [eq]
        rcases Std.min_eq_or (a := c[e.1.val]) (b := c[e.2.val]) with m | m
        · rw [m]; exact .root
        · rw [m]; exact bridge
      · rw [eq]
        rcases Std.min_eq_or (a := c[e.1.val]) (b := c[e.2.val]) with m | m
        · rw [m]; exact symm bridge
        · rw [m]; exact .root
    · exact .root
  · intro f hf
    rw [join_at, join_at]
    rcases List.mem_cons.mp hf with rfl | old
    · simp [repaint]
    · rw [h.links f old]

private def edges (A : RightAction K (Fin n)) (D : List G) : List (Edge n) :=
  D.flatMap fun d => (List.finRange n).map (fun i => (i, A.act i d))

def colors (A : RightAction K (Fin n)) (D : List G) : Colors n :=
  (edges A D).foldr join (Vector.ofFn id)

private theorem colors_good (A : RightAction K (Fin n)) (D : List G) :
    Good A D (edges A D) (colors A D) := by
  have fold (es : List (Edge n)) (inside : ∀ e ∈ es, InOrbit A e.1 D e.2) :
      Good A D es (es.foldr join (Vector.ofFn id)) := by
    induction es with
    | nil =>
      constructor
      · intro i
        simp only [List.foldr_nil, Vector.getElem_ofFn, id]
        exact Fin.le_refl _
      · intro i
        simp only [List.foldr_nil, Vector.getElem_ofFn, id]
        exact .root
      · simp
    | cons e es ih =>
      obtain ⟨first, rest⟩ := List.forall_mem_cons.mp inside
      exact (ih rest).extend first
  apply fold
  intro e he
  obtain ⟨d, hd, edge⟩ := List.mem_flatMap.mp he
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp edge
  exact ⟨d, .gen hd, rfl⟩

theorem color_iff (i j : Fin n) :
    (colors A D)[i.val] = (colors A D)[j.val] ↔ InOrbit A i D j := by
  have good := colors_good A D
  constructor
  · intro eq
    have reach := good.reachable i
    rw [eq] at reach
    exact trans reach (symm (good.reachable j))
  · rintro ⟨g, hg, rfl⟩
    induction hg generalizing i with
    | one => rw [A.act_one]
    | @gen g hg =>
      exact good.links (i, A.act i g)
        (List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩)
    | mul _ _ ih ik =>
      rw [← A.act_mul]
      exact (ih _).trans (ik _)
    | @inv g _ ih =>
      have rev := ih (A.act i (K.inv g))
      rw [A.act_mul, K.inv_mul, A.act_one] at rev
      exact rev.symm

theorem least (i : Fin n) :
    InOrbit A i D (colors A D)[i.val] ∧
      ∀ j, InOrbit A i D j → (colors A D)[i.val] ≤ j := by
  have good := colors_good A D
  exact ⟨good.reachable i, fun j h => (color_iff i j).mpr h ▸ good.low j⟩

/-! ## One minimum per position colour -/

structure Table (n m : Nat) where
  pos : Colors n
  lab : Colors m

def table (D : List (SignedPerm n m)) : Table n m :=
  ⟨colors (positions n m) D, colors (labels n m) D⟩

private def bins (p : Colors n) (values : Vector (Fin m) n) (is : List (Fin n)) :
    Vector (Fin m) n :=
  is.foldr (fun i acc =>
    let k := p[i.val]
    acc.set k.val (min acc[k.val] values[i.val])) values

private theorem bins_spec (p : Colors n) (values : Vector (Fin m) n) (is : List (Fin n)) :
    (∀ i : Fin n, ∃ j : Fin n, (j = i ∨ p[j.val] = i) ∧
      (bins p values is)[i.val] = values[j.val]) ∧
    ∀ j ∈ is, (bins p values is)[p[j.val].val] ≤ values[j.val] := by
  induction is with
  | nil => exact ⟨fun i => ⟨i, .inl rfl, rfl⟩, by simp⟩
  | cons a is ih =>
    let old := bins p values is
    let k := p[a.val]
    have atIdx (i : Fin n) : (bins p values (a :: is))[i.val] =
        if k.val = i.val then min old[k.val] values[a.val] else old[i.val] :=
      Vector.getElem_set k.isLt i.isLt
    constructor
    · intro i
      rw [atIdx]
      split
      · rename_i h
        have eq := Fin.ext h
        subst i
        rcases Std.min_eq_or (a := old[k.val]) (b := values[a.val]) with eq | eq
        · rw [eq]; exact ih.1 _
        · exact ⟨a, .inr rfl, eq⟩
      · exact ih.1 _
    · intro j hj
      rw [atIdx]
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [ite_eq_left rfl]
        exact Std.min_le_right
      · split
        · rename_i h
          change min (old.get k) values[a.val] ≤ values[j.val]
          rw [Fin.ext h]
          exact Fin.le_trans Std.min_le_left (ih.2 _ hj)
        · exact ih.2 _ hj

private def letters (q : Colors m) (x : Words n m) : Vector (Fin m) n :=
  Vector.ofFn fun i : Fin n => q[(readWord x.property i).val]

def bound (r : Table n m) (x : Words n m) : Words n m :=
  let v := letters r.lab x
  let a := bins r.pos v (List.finRange n)
  let w := fun i : Fin n => a[r.pos[i.val].val]
  ⟨tabulate w, tabulate_valid _⟩

theorem bound_checked (S : List (SignedPerm n m)) (x : Words n m) :
    check S x (bound (table S) x) = true := by
  let p := colors (positions n m) S
  let q := colors (labels n m) S
  let v := letters q x
  have v_at (j : Fin n) : v[j.val] = q[(readWord x.property j).val] := Vector.getElem_ofFn _
  let a := bins p v (List.finRange n)
  have spec := bins_spec p v (List.finRange n)
  apply check_iff.mpr
  intro i
  simp only [bound, read_tabulate]
  change a[p[i.val].val] ∈ candidates S x i ∧
    ∀ k ∈ candidates S x i, a[p[i.val].val] ≤ k
  constructor
  · obtain ⟨j, same, value⟩ := spec.1 p[i.val]
    have source : InOrbit (positions n m) i S j := by
      rcases same with eq | eq
      · rw [eq]
        exact (least _).1
      · exact (color_iff i j).mp eq.symm
    rw [value, v_at]
    apply List.mem_flatMap.mpr
    exact ⟨j, (mem_orbit _ _ _ _).mpr source, (mem_orbit _ _ _ _).mpr (least _).1⟩
  · intro k hk
    obtain ⟨j, src, dest⟩ := List.mem_flatMap.mp hk
    have eq := (color_iff _ _).mpr ((mem_orbit _ _ _ _).mp src)
    change p[i.val] = p[j.val] at eq
    change a.get (p[i.val]) ≤ k
    rw [eq]
    have le := spec.2 j (List.mem_finRange _)
    rw [v_at] at le
    exact Fin.le_trans le ((least _).2 k ((mem_orbit _ _ _ _).mp dest))

/-! ## A table per residual subgroup, indexed by suffix representative count -/

open Coset (reps)
open Chain (Level)

variable {P : Type}

abbrev Cache (n m : Nat) := List (Nat × Table n m)

private def extend (rs : List (SignedPerm n m)) (prev : Table n m) : Table n m :=
  ⟨(edges (positions n m) rs).foldr join prev.pos,
    (edges (labels n m) rs).foldr join prev.lab⟩

private theorem extend_table (rs ds : List (SignedPerm n m)) :
    extend rs (table ds) = table (rs ++ ds) := by
  simp only [extend, table, colors, edges, List.flatMap_append, List.foldr_append]

def build : List (Level (SignedPerm n m) P) → Cache n m
  | [] => []
  | L :: ds =>
    let tail := build ds
    let prev := tail.headD (0, table [])
    (L.reps.length + prev.1, extend L.reps prev.2) :: tail

def lookup : Cache n m → Nat → Table n m
  | [], _ => table []
  | (size, t) :: tail, k => if size = k then t else lookup tail k

private theorem head (ls : List (Level (SignedPerm n m) P)) :
    (build ls).headD (0, table []) = ((reps ls).length, table (reps ls)) := by
  induction ls with
  | nil => rfl
  | cons L ds ih =>
    rw [build, List.headD_cons, ih, extend_table]
    simp only [reps, List.flatMap_cons, List.length_append]

theorem lookup_build (ls : List (Level (SignedPerm n m) P)) (i : Nat) :
    lookup (build ls) (reps (ls.drop i)).length = table (reps (ls.drop i)) := by
  induction ls generalizing i with
  | nil => simp [build, lookup, reps]
  | cons L ds ih =>
    have eq : reps (L :: ds) = L.reps ++ reps ds := List.flatMap_cons
    rw [build]
    dsimp only
    rw [head, lookup, extend_table, ← List.length_append, ← eq]
    split
    · rename_i h
      have append : reps ((L :: ds).take i) ++ reps ((L :: ds).drop i) = reps (L :: ds) := by
        rw [reps, reps, ← List.flatMap_append, List.take_append_drop, reps]
      have len := congrArg List.length append
      rw [List.length_append, h] at len
      have nil := List.length_eq_zero_iff.mp (Nat.add_right_cancel (len.trans
        (Nat.zero_add _).symm))
      rw [nil, List.nil_append] at append
      exact congrArg table append.symm
    · rename_i miss
      cases i with
      | zero => exact absurd rfl miss
      | succ i => exact ih i

def minimum (cache : Cache n m) (D : List (SignedPerm n m)) (x : Words n m) :
    Words n m := bound (lookup cache D.length) x

def verify (cache : Cache n m) (D : List (SignedPerm n m)) (x b : Words n m) : Bool :=
  decide (minimum cache D x = b)

theorem bound_valid {H : SignedPerm n m → Prop} {x : Words n m}
    {ls : List (Level (SignedPerm n m) P)} :
    Coset.BoundValid (validWordAction n m) H ls x (verify (build ls)) := by
  intro i _ t _ b ok g hg
  rw [verify, decide_eq_true_eq, minimum, lookup_build] at ok
  rw [← ok]
  exact lower (bound_checked _ _) hg

end Canon.OrbitColors
