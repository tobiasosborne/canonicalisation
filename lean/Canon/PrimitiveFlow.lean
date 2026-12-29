import Canon.Primitive

/-!
The cut search in the direct generator uses balanced orientations and
path reversals. These lemmas establish the invariant on the actual
edge lists. A path is a submultiset of the current arcs, not a promise
of edge-disjointness from earlier augmentations.
-/

namespace Canon.Primitive.Flow

def enter (s : Side) (e : Edge) : Bool := !s e.1 && s e.2

def incoming (es : Edges) (s : Side) := es.countP (enter s)

def Balanced (n : Nat) (es : Edges) : Prop :=
  (∀ e ∈ es, e.1 < n ∧ e.2 < n) ∧
  ∀ v < n, es.countP (fun e => e.1 == v) = es.countP (fun e => e.2 == v)

variable {n : Nat} {es : Edges} {s : Side}

private theorem restricted (h : ∀ v < n,
    es.countP (fun e => e.1 == v) = es.countP (fun e => e.2 == v)) (s : Side) :
    es.countP (fun e => decide (e.1 < n) && s e.1) =
    es.countP (fun e => decide (e.2 < n) && s e.2) := by
  have add (f : Edge → Nat) (m : Nat) :
      es.countP (fun e => decide (f e < m + 1) && s (f e)) =
      es.countP (fun e => decide (f e < m) && s (f e)) +
      (if s m then es.countP (fun e => f e == m) else 0) := by
    clear h
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [List.countP_cons, ih]
      by_cases eq : f e = m
      · cases hs : s m <;> simp [eq, hs] <;> omega
      · have iff : f e < m+1 ↔ f e < m := by omega
        simp [eq, iff]
        omega
  induction n with
  | zero => simp
  | succ n ih =>
    rw [add Prod.fst n, add Prod.snd n, h n (by omega),
      ih (fun v hv => h v (by omega))]

private theorem boundary_sum (es : Edges) (s : Side) :
    width es s + es.countP (fun e => s e.2) =
      2 * incoming es s + es.countP (fun e => s e.1) := by
  induction es with
  | nil => simp [width, incoming]
  | cons e es ih =>
    simp only [width, incoming, List.countP_cons] at *
    cases a : s e.1 <;> cases b : s e.2 <;> simp [enter, a, b] <;> omega

/-- Two incoming arcs are the exact threshold for an undirected four-cut. -/
theorem balanced_width (h : Balanced n es) (s : Side) :
    width es s = 2 * incoming es s := by
  have eq := restricted h.2 s
  have left : es.countP (fun e => decide (e.1 < n) && s e.1) =
      es.countP (fun e => s e.1) :=
    List.countP_congr fun e he => by simp [(h.1 e he).1]
  have right : es.countP (fun e => decide (e.2 < n) && s e.2) =
      es.countP (fun e => s e.2) :=
    List.countP_congr fun e he => by simp [(h.1 e he).2]
  have := boundary_sum es s
  omega

inductive Walk : Nat → Nat → Edges → Prop
  | nil (a : Nat) : Walk a a []
  | cons {a b c : Nat} {path : Edges} :
      Walk b c path → Walk a c ((a,b) :: path)

private def flag (b : Bool) : Nat := if b then 1 else 0

private theorem telescopes {a b : Nat} {path : Edges} (walk : Walk a b path) (s : Side) :
    incoming (path.map Prod.swap) s + flag (s b) = incoming path s + flag (s a) := by
  induction walk with
  | nil => rfl
  | @cons a b c path _ ih =>
    simp only [incoming, List.map_cons, List.countP_cons, Prod.swap_prod_mk] at *
    cases ha : s a <;> cases hb : s b <;> simp [flag, enter, ha, hb] at * <;> omega

/-- Reverse a path starting in the source region and ending at t. -/
structure Augment (source : Side) (t : Nat) (before after : Edges) : Prop where
  reversed : ∃ a path rest, source a = true ∧ Walk a t path ∧
    before.Perm (path ++ rest) ∧ after.Perm (path.map Prod.swap ++ rest)

theorem augment_cut {source : Side} {t : Nat} {after : Edges}
    (flow : Augment source t es after) (disjoint : ∀ v, source v = true → s v = false)
    (ht : s t = true) : incoming after s + 1 = incoming es s := by
  obtain ⟨a,path,rest,ha,w,p,q⟩ := flow.reversed
  have eq := telescopes w s
  simp [flag, ht, disjoint a ha] at eq
  unfold incoming at *
  rw [p.countP_eq, q.countP_eq, List.countP_append, List.countP_append]
  omega

def Closed (arcs : Edges) (s : Side) : Prop :=
  ∀ e ∈ arcs, s e.2 = true → s e.1 = true

/-- After two augmentations, a separating side is small iff closed
against entry in the residual orientation. -/
theorem two_paths {source : Side} {t : Nat} {middle after : Edges}
    (bal : Balanced n es) (one : Augment source t es middle)
    (two : Augment source t middle after)
    (disjoint : ∀ v, source v = true → s v = false) (ht : s t = true) :
    width es s ≤ 4 ↔ Closed after s := by
  have a := augment_cut one disjoint ht
  have b := augment_cut two disjoint ht
  rw [balanced_width bal]
  have eq : Closed after s ↔ incoming after s = 0 := by
    simp [Closed, incoming, List.countP_eq_zero, enter]
    grind
  rw [eq]
  omega

/-- A residual reachability computation can be certified by reachable
paths on one side and closure on the other. The latter is then the
largest closed set avoiding the sources. -/
theorem maximal {source outside : Side}
    (paths : ∀ v, outside v = false → ∃ a path, source a = true ∧
      Walk a v path ∧ path ⊆ es)
    (disjoint : ∀ v, source v = true → s v = false)
    (closed : Closed es s) (v : Nat) (hv : s v = true) : outside v = true := by
  cases ho : outside v with
  | true => rfl
  | false =>
    obtain ⟨a,path,ha,w,sub⟩ := paths v ho
    have start : s a = true := by
      clear ha ho paths disjoint
      induction w with
      | nil => exact hv
      | @cons x y z rest _ ih =>
        exact closed (x,y) (sub (by simp)) (ih hv (fun _ hm => sub (by simp [hm])))
    simp [disjoint _ ha] at start

end Canon.Primitive.Flow
