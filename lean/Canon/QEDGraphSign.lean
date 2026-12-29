import Canon.ArrayParity
import Canon.QEDGraphCanonical

/-!
# Fermion lines, closed loops and the sign

`Graph.outgoing` and `Graph.cycles` follow the arrows of a diagram. Their
sign is that of the outgoing labels, reversed once for each closed loop.
`contraction` instead lists all propagators as one permutation of the
external lines and the vertices. `negative_eq_contraction` proves that both
give the same sign. The proof removes the last vertex. Either it is a closed
loop by itself, or bypassing it multiplies the permutation by a transposition.
-/

namespace Canon.QEDGraph

open CycleSymmetry (inversions xorList Bij)

variable {g h : Graph} {n e v w x y i j k : Nat} {s σ τ : List Nat} {f : Nat → Nat}

/-! ## Parity of a list of images -/

/-- Whether the number of inversions is odd. -/
def odd (s : List Nat) : Bool := inversions id s

def oddNumber (n : Nat) : Bool := decide (n % 2 = 1)

theorem oddNumber_succ (n : Nat) : oddNumber (n + 1) = !oddNumber n := by
  unfold oddNumber
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod, h]

private def sym (p : σ.Perm (List.range n)) : ArrayParity.Sym n where
  toFun i := ⟨port σ i, (port_lt p).mpr i.isLt⟩
  inv i := ⟨σ.idxOf i.val, (port_inverse p i.isLt).2.1⟩
  left i := Fin.ext (port_inj p (port_inverse p ((port_lt p).mpr i.isLt)).2.2)
  right i := Fin.ext (port_inverse p i.isLt).2.2

private theorem sym_parity (p : σ.Perm (List.range n)) : Wreath.parity (sym p) = odd σ := by
  have sorted : (List.finRange n).Pairwise fun x y => x.val < y.val :=
    List.pairwise_lt_finRange n
  have word : ((List.finRange n).map (sym p).toFun).map Fin.val = σ := by
    rw [List.map_map]
    refine List.ext_getElem (by simp [p.length_eq]) fun i hi hi' => ?_
    simp [sym, port, List.getElem?_eq_getElem hi']
  rw [Wreath.parity, CycleSymmetry.edgeParity_sorted sorted, odd]
  conv => rhs; rw [← word, CycleSymmetry.inversions_map]
  rfl

/-- Parity is a homomorphism. -/
theorem odd_compose (p : σ.Perm (List.range n)) (q : τ.Perm (List.range n)) :
    odd (compose σ τ) = (odd σ ^^ odd τ) := by
  rw [← sym_parity p, ← sym_parity q, ← sym_parity (compose_perm p q), ← ArrayParity.parity_mul]
  exact congrArg _ (Bij.ext fun i => Fin.ext (port_compose p q i))

theorem odd_range (n : Nat) : odd (List.range n) = false := by
  rw [← sym_parity (.refl _), ← Wreath.parity_one n]
  refine congrArg _ (Bij.ext fun i => Fin.ext ?_)
  change port (List.range n) i = i
  rw [port, List.getElem?_range i.isLt]
  rfl

private def flip (n a x : Nat) : Nat := if x = a then n else if x = n then a else x

private theorem flip_flip (n a x : Nat) : flip n a (flip n a x) = x := by
  unfold flip
  repeat' split
  all_goals omega

private theorem flip_lt {a : Nat} (ha : a < n + 1) (hx : x < n + 1) : flip n a x < n + 1 := by
  unfold flip
  repeat' split
  all_goals omega

/-- Exchange the last value `n` with `a`. -/
private def exchange (n a : Nat) : List Nat := (List.range (n + 1)).map (flip n a)

private theorem port_exchange (a : Nat) (hx : x < n + 1) : port (exchange n a) x = flip n a x := by
  rw [port, exchange, List.getElem?_map, List.getElem?_range hx]
  rfl

private theorem exchange_perm {a : Nat} (ha : a < n + 1) :
    (exchange n a).Perm (List.range (n + 1)) := by
  have nd : (exchange n a).Nodup := by
    rw [exchange, List.Nodup, List.pairwise_map]
    exact List.nodup_range.imp fun {x y} ne eq => ne (by rw [← flip_flip n a x, eq, flip_flip])
  refine (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr fun x => ?_
  rw [exchange, List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact List.mem_range.mpr (flip_lt ha (List.mem_range.mp hy))
  · intro hx
    exact ⟨_, List.mem_range.mpr (flip_lt ha (List.mem_range.mp hx)), flip_flip n a x⟩

private theorem odd_exchange {a : Nat} (ha : a < n + 1) : odd (exchange n a) = decide (a ≠ n) := by
  by_cases e : a = n
  · subst e
    have : exchange a a = List.range (a + 1) := by
      refine (List.map_congr_left (g := id) fun x _ => ?_).trans (List.map_id _)
      unfold flip
      split <;> simp_all
    rw [this, odd_range]
    simp
  · rw [← sym_parity (exchange_perm ha)]
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    have ne : last ≠ ⟨a, ha⟩ := fun h => e (congrArg Fin.val h).symm
    have eq : sym (exchange_perm ha) = ArrayParity.switch last ⟨a, ha⟩ := by
      refine Bij.ext fun i => Fin.ext ?_
      change port (exchange n a) i = (if i = last then ⟨a, ha⟩ else
        if i = ⟨a, ha⟩ then last else i : Fin (n + 1)).val
      rw [port_exchange a i.isLt, flip]
      have il : i = last ↔ i.val = n := Fin.ext_iff
      have ia : i = ⟨a, ha⟩ ↔ i.val = a := Fin.ext_iff
      simp only [il, ia]
      split <;> split <;> simp_all [last]
    rw [eq, ArrayParity.parity_switch ne]
    simp [e]

private theorem odd_append_last {s : List Nat} (h : ∀ x ∈ s, x < n) : odd (s ++ [n]) = odd s := by
  have snoc (bs : List Bool) : xorList (bs ++ [false]) = xorList bs := by
    induction bs with
    | nil => rfl
    | cons b bs ih => rw [List.cons_append, xorList, ih, xorList]
  unfold odd
  induction s with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := List.forall_mem_cons.mp h
    rw [List.cons_append, inversions, ih hs, List.map_append, List.map_singleton,
      show decide (id n < id x) = false from decide_eq_false (Nat.not_lt_of_gt hx), snoc]
    rfl

/-! ## Bypassing the last point -/

/-- Follow the permutation, but pass through `n` without stopping. -/
private theorem bypass (p : s.Perm (List.range (n + 1))) :
    ∃ u : List Nat, u.Perm (List.range n) ∧
      (∀ i < n, port u i = if port s i = n then port s n else port s i) ∧
      odd s = (odd u ^^ decide (port s n ≠ n)) := by
  let a := port s n
  have ha : a < n + 1 := (port_lt p).mpr (Nat.lt_succ_self n)
  let u := (List.range n).map fun i => if port s i = n then port s n else port s i
  have eq : compose s (exchange n a) = u ++ [n] := by
    have q := compose_perm p (exchange_perm ha)
    rw [← map_port (q.length_eq.trans List.length_range), List.range_succ, List.map_append]
    congr 1
    · refine List.map_congr_left fun i hi => ?_
      have hi := List.mem_range.mp hi
      have ne : port s i ≠ a := fun e => Nat.ne_of_lt hi (port_inj p e)
      rw [port_compose p (exchange_perm ha), port_exchange a ((port_lt p).mpr (by omega)),
        flip, ite_eq_right ne]
    · rw [List.map_singleton, port_compose p (exchange_perm ha), port_exchange a ha,
        flip, ite_eq_left rfl]
  have q := compose_perm p (exchange_perm ha)
  rw [eq, List.range_succ] at q
  have q : u.Perm (List.range n) := (List.perm_append_right_iff [n]).mp q
  refine ⟨u, q, fun i hi => ?_, ?_⟩
  · rw [port, List.getElem?_map, List.getElem?_range hi]
    rfl
  · have parity := odd_compose p (exchange_perm ha)
    rw [eq, odd_append_last fun x hx => List.mem_range.mp (q.subset hx), odd_exchange ha] at parity
    rw [parity, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- `i` leads to `j < e` through points that are at least `e`. -/
inductive Exits (f : Nat → Nat) (e : Nat) : Nat → Nat → Prop
  | now {i : Nat} : f i < e → Exits f e i (f i)
  | later {i j : Nat} : e ≤ f i → Exits f e (f i) j → Exits f e i j

def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => iter f k (f x)

theorem iter_succ (f : Nat → Nat) (k x : Nat) : iter f (k + 1) x = f (iter f k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (f x)

theorem iter_add (f : Nat → Nat) (j k x : Nat) : iter f (j + k) x = iter f k (iter f j x) := by
  induction j generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ j ih => rw [Nat.succ_add]; exact ih (f x)

/-- `v` is the smallest point on its orbit. -/
def Least (f : Nat → Nat) (v : Nat) : Prop := ∀ k, v ≤ iter f k v

private theorem bypass_exits {f' : Nat → Nat} (le : e ≤ n)
    (step : ∀ i < n, f' i = if f i = n then f n else f i) (into : ∀ i < n, f' i < n)
    (hi : i < n) (a : Exits f' e i j) : Exits f e i j := by
  induction a with
  | @now i lt =>
    rw [step i hi] at lt ⊢
    split at lt <;> rename_i c
    · rw [ite_eq_left c]
      exact .later (c ▸ le) (c.symm ▸ .now lt)
    · rw [ite_eq_right c]
      exact .now lt
  | @later i j ge _ ih =>
    have ih := ih (into i hi)
    rw [step i hi] at ge ih
    split at ge <;> rename_i c
    · rw [ite_eq_left c] at ih
      exact .later (c ▸ le) (c.symm ▸ .later ge ih)
    · rw [ite_eq_right c] at ih
      exact .later ge ih

private theorem bypass_least {f' : Nat → Nat}
    (step : ∀ i < n, f' i = if f i = n then f n else f i) (into : ∀ i < n, f' i < n)
    (hv : v < n) : Least f v ↔ Least f' v := by
  have inside (k : Nat) : iter f' k v < n := by
    induction k with
    | zero => exact hv
    | succ k ih => rw [iter_succ]; exact into _ ih
  constructor
  · -- Each new step consists of one or two old steps.
    intro a k
    have : ∃ m, iter f m v = iter f' k v := by
      induction k with
      | zero => exact ⟨0, rfl⟩
      | succ k ih =>
        obtain ⟨m, e⟩ := ih
        rw [iter_succ, step _ (inside k), ← e]
        split <;> rename_i c
        · exact ⟨m + 2, by rw [iter_succ, iter_succ, c]⟩
        · exact ⟨m + 1, iter_succ ..⟩
    obtain ⟨m, e⟩ := this
    exact e ▸ a m
  · -- The old orbit adds at most the point `n`.
    intro a k
    have : (∃ m, iter f k v = iter f' m v) ∨
        (iter f k v = n ∧ ∃ m, iter f' (m + 1) v = f n) := by
      induction k with
      | zero => exact .inl ⟨0, rfl⟩
      | succ k ih =>
        rcases ih with ⟨m, e⟩ | ⟨e, m, d⟩
        · by_cases c : f (iter f k v) = n
          · refine .inr ⟨(iter_succ ..).trans c, m, ?_⟩
            rw [iter_succ, step _ (inside m), ← e, ite_eq_left c]
          · refine .inl ⟨m + 1, ?_⟩
            rw [iter_succ, iter_succ, step _ (inside m), ← e, ite_eq_right c]
        · exact .inl ⟨m + 1, by rw [iter_succ, e, d]⟩
    rcases this with ⟨m, e⟩ | ⟨e, _⟩
    · exact e ▸ a m
    · exact e ▸ Nat.le_of_lt hv

/-- Remove the points `e, ..., e+n-1` from the last to the first. The rest is
the first return to the points below `e`. Each orbit that never returns is lost
when its smallest point is removed. -/
theorem reduce (n : Nat) (p : s.Perm (List.range (e + n))) :
    ∃ u loops : List Nat, u.Perm (List.range e) ∧ (∀ i < e, Exits (port s) e i (port u i)) ∧
      loops.Nodup ∧ (∀ v, v ∈ loops ↔ e ≤ v ∧ v < e + n ∧ Least (port s) v) ∧
      odd s = ((odd u ^^ oddNumber n) ^^ oddNumber loops.length) := by
  induction n generalizing s with
  | zero =>
    refine ⟨s, [], p, fun i hi => .now ((port_lt p).mpr hi), List.nodup_nil, fun v => ?_, ?_⟩
    · exact iff_of_false (by simp) (by omega)
    · simp [oddNumber]
  | succ n ih =>
    obtain ⟨t, q, step, sign⟩ := bypass p
    obtain ⟨u, loops, r, exits, nd, mem, total⟩ := ih q
    have into (i : Nat) (hi : i < e + n) : port t i < e + n := (port_lt q).mpr hi
    have last : Least (port s) (e + n) ↔ port s (e + n) = e + n := by
      constructor
      · intro a
        have := a 1
        have : port s (e + n) < e + n + 1 := (port_lt p).mpr (Nat.lt_succ_self _)
        change e + n ≤ port s (e + n) at *
        omega
      · intro a k
        have : iter (port s) k (e + n) = e + n := by
          induction k with
          | zero => rfl
          | succ k ih => rw [iter_succ, ih, a]
        exact Nat.le_of_eq this.symm
    have mem' (v : Nat) : v ∈ loops ↔ e ≤ v ∧ v < e + n ∧ Least (port s) v := by
      rw [mem]
      exact and_congr_right fun _ => and_congr_right fun hv => (bypass_least step into hv).symm
    have exits' (i : Nat) (hi : i < e) : Exits (port s) e i (port u i) :=
      bypass_exits (Nat.le_add_right ..) step into (by omega) (exits i hi)
    by_cases fixed : port s (e + n) = e + n
    · refine ⟨u, (e + n) :: loops, r, exits', List.nodup_cons.mpr ⟨fun h => ?_, nd⟩,
        fun v => ?_, ?_⟩
      · have := ((mem' _).mp h).2.1
        omega
      · rw [List.mem_cons, mem']
        constructor
        · rintro (rfl | ⟨a, b, c⟩)
          · exact ⟨by omega, by omega, last.mpr fixed⟩
          · exact ⟨a, by omega, c⟩
        · rintro ⟨a, b, c⟩
          by_cases ev : v = e + n
          · exact .inl ev
          · exact .inr ⟨a, by omega, c⟩
      · rw [sign, total, List.length_cons, oddNumber_succ, oddNumber_succ]
        simp [fixed]
    · refine ⟨u, loops, r, exits', nd, fun v => ?_, ?_⟩
      · rw [mem']
        refine and_congr_right fun a => ⟨fun ⟨b, c⟩ => ⟨by omega, c⟩, fun ⟨b, c⟩ => ⟨?_, c⟩⟩
        have : v ≠ e + n := fun ev => fixed (last.mp (ev ▸ c))
        omega
      · rw [sign, total, oddNumber_succ]
        simp [fixed, Bool.xor_comm]

/-! ## Lines and loops of a diagram -/

/-- The end of the line through `v` and the number of vertices up to there. -/
def walk (g : Graph) : Nat → Nat → Nat × Nat
  | 0, v => (v, 0)
  | fuel + 1, v =>
    if v < g.size then
      let rest := walk g fuel (g.succ v)
      (rest.1, rest.2 + 1)
    else (v, 0)

/-- Outgoing label of each incoming line. -/
def Graph.outgoing (g : Graph) : List Nat :=
  g.incoming.map fun v => (walk g g.size v).1 - g.size

/-- Number of vertices on each incoming line. -/
def Graph.paths (g : Graph) : List Nat := g.incoming.map fun v => (walk g g.size v).2

/-- Return to `v` after `k` more steps without meeting a smaller vertex. -/
def loopFrom (g : Graph) (v : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, x, k =>
    if x = v then some k
    else if v < x ∧ x < g.size then loopFrom g v fuel (g.succ x) (k + 1)
    else none

/-- The length of the closed loop whose least vertex is `v`. -/
def loopAt (g : Graph) (v : Nat) : Option Nat := loopFrom g v g.size (g.succ v) 1

/-- Lengths of the closed loops, in the order of their least vertices. -/
def Graph.cycles (g : Graph) : List Nat := (List.range g.size).filterMap (loopAt g)

/-- The relative fermion sign. -/
def Graph.negative (g : Graph) : Bool := odd g.outgoing ^^ oddNumber g.cycles.length

/-- Every propagator, from its source to its target. The external lines are
numbered first and the vertices after them. -/
def contraction (g : Graph) : List Nat :=
  (g.incoming ++ g.next).map fun x =>
    if x < g.size then g.incoming.length + x else x - g.size

structure Loop (g : Graph) (v L : Nat) : Prop where
  pos : 0 < L
  bound : L ≤ g.size
  back : iter g.succ L v = v
  above : ∀ i, 0 < i → i < L → v < iter g.succ i v ∧ iter g.succ i v < g.size

variable {L M : Nat}

private theorem walk_spec {fuel m : Nat} (inside : ∀ i < m, iter g.succ i v < g.size)
    (out : g.size ≤ iter g.succ m v) (le : m ≤ fuel) :
    walk g fuel v = (iter g.succ m v, m) := by
  induction m generalizing v fuel with
  | zero =>
    change g.size ≤ v at out
    cases fuel with
    | zero => rfl
    | succ fuel => rw [walk, ite_eq_right (Nat.not_lt.mpr out)]; rfl
  | succ m ih =>
    obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    have hv : v < g.size := inside 0 (Nat.succ_pos m)
    have rest := ih (fun i hi => inside (i + 1) (by omega)) out (Nat.le_of_succ_le_succ le)
    rw [walk, ite_eq_left hv, rest]
    rfl

private theorem loopFrom_iff {fuel : Nat} : loopFrom g v fuel x k = some L ↔
    ∃ m < fuel, L = k + m ∧ iter g.succ m x = v ∧
      ∀ i < m, v < iter g.succ i x ∧ iter g.succ i x < g.size := by
  induction fuel generalizing x k with
  | zero => simp [loopFrom]
  | succ fuel ih =>
    rw [loopFrom]
    split
    · rename_i e
      constructor
      · intro h
        exact ⟨0, Nat.succ_pos _, (Option.some.inj h).symm, e,
          fun _ h => absurd h (Nat.not_lt_zero _)⟩
      · rintro ⟨m, _, rfl, _, all⟩
        cases m with
        | zero => rfl
        | succ m => exact absurd (all 0 (Nat.succ_pos m)).1 (e ▸ Nat.lt_irrefl x)
    · rename_i ne
      split
      · rename_i c
        rw [ih]
        constructor
        · rintro ⟨m, hm, rfl, e, all⟩
          refine ⟨m + 1, by omega, by omega, e, fun i hi => ?_⟩
          cases i with
          | zero => exact c
          | succ i => exact all i (by omega)
        · rintro ⟨m, hm, rfl, e, all⟩
          cases m with
          | zero => exact absurd e ne
          | succ m => exact ⟨m, by omega, by omega, e, fun i hi => all (i + 1) (by omega)⟩
      · rename_i c
        refine ⟨fun h => by contradiction, fun ⟨m, _, _, e, all⟩ => ?_⟩
        cases m with
        | zero => exact absurd e ne
        | succ m => exact absurd (all 0 (Nat.succ_pos m)) c

theorem loopAt_iff : loopAt g v = some L ↔ Loop g v L := by
  rw [loopAt, loopFrom_iff]
  constructor
  · rintro ⟨m, hm, rfl, e, all⟩
    refine ⟨by omega, by omega, by rw [Nat.add_comm]; exact e, fun i pos hi => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact all j (by omega)
  · intro l
    obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by have := l.pos; omega⟩
    exact ⟨m, l.bound, Nat.add_comm .., l.back, fun i hi => l.above (i + 1) (by omega) (by omega)⟩

/-! ### Orbits of an injective step -/

/-- More than `n` points below `n` repeat. -/
private theorem repeats (all : ∀ i ≤ n, iter f i v < n) :
    ∃ i j, i < j ∧ j ≤ n ∧ iter f i v = iter f j v := by
  apply Classical.byContradiction
  intro no
  have nd : ((List.range (n + 1)).map fun i => iter f i v).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem fun {i j} _ hj lt e => no ⟨i, j, lt, ?_, e⟩
    have := List.mem_range.mp hj
    omega
  have le := nd.length_le_of_subset (l₂ := List.range n) (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hi ⊢
    exact all i (by omega))
  simp at le
  omega

private theorem iter_cancel (a : Valid g) (hx : ∀ j < i, iter g.succ j x < g.size)
    (hy : ∀ j < i, iter g.succ j y < g.size) (e : iter g.succ i x = iter g.succ i y) : x = y := by
  induction i with
  | zero => exact e
  | succ i ih =>
    rw [iter_succ, iter_succ] at e
    exact ih (fun j hj => hx j (by omega)) (fun j hj => hy j (by omega))
      (a.succ_inj (hx i (by omega)) (hy i (by omega)) e)

/-- An orbit inside the diagram returns after at most `size` steps. -/
private theorem returns (a : Valid g) (all : ∀ i ≤ g.size, iter g.succ i v < g.size) :
    ∃ L, 0 < L ∧ L ≤ g.size ∧ iter g.succ L v = v := by
  obtain ⟨i, j, lt, le, e⟩ := repeats all
  refine ⟨j - i, by omega, by omega, ?_⟩
  have split : iter g.succ j v = iter g.succ i (iter g.succ (j - i) v) := by
    rw [← iter_add, Nat.sub_add_cancel (Nat.le_of_lt lt)]
  refine (iter_cancel a (fun k hk => all k (by omega)) (fun k hk => ?_) (e.trans split)).symm
  rw [← iter_add]
  exact all _ (by omega)

private theorem first {P : Nat → Prop} (m : Nat) (h : ∃ L, 0 < L ∧ L ≤ m ∧ P L) :
    ∃ L, 0 < L ∧ L ≤ m ∧ P L ∧ ∀ i, 0 < i → i < L → ¬ P i := by
  induction m with
  | zero => obtain ⟨L, a, b, _⟩ := h; omega
  | succ m ih =>
    by_cases c : ∃ L, 0 < L ∧ L ≤ m ∧ P L
    · obtain ⟨L, a, b, d⟩ := ih c
      exact ⟨L, a, by omega, d⟩
    · obtain ⟨L, a, b, d⟩ := h
      refine ⟨L, a, b, d, fun i pos hi p => c ⟨i, pos, by omega, p⟩⟩

private theorem periodic (e : iter f L v = v) (pos : 0 < L) (k : Nat) :
    ∃ i < L, iter f k v = iter f i v := by
  induction k with
  | zero => exact ⟨0, pos, rfl⟩
  | succ k ih =>
    obtain ⟨i, hi, eq⟩ := ih
    by_cases last : i + 1 = L
    · have here := iter_succ f i v
      rw [last, e] at here
      exact ⟨0, pos, by rw [iter_succ, eq]; exact here.symm⟩
    · exact ⟨i + 1, by omega, by rw [iter_succ, iter_succ, eq]⟩

private theorem comes_back (e : iter f L v = v) (pos : 0 < L) (j : Nat) :
    ∃ k, iter f k (iter f j v) = v := by
  induction j with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    obtain ⟨k, back⟩ := ih
    rw [iter_succ]
    cases k with
    | zero =>
      have here : iter f j v = v := back
      obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
      exact ⟨m, by rw [here]; exact e⟩
    | succ k => exact ⟨k, back⟩

/-- No vertex on the loop is smaller, however far one follows it. -/
theorem Loop.all (l : Loop g v L) (hv : v < g.size) (k : Nat) :
    v ≤ iter g.succ k v ∧ iter g.succ k v < g.size := by
  obtain ⟨i, hi, e⟩ := periodic l.back l.pos k
  rw [e]
  cases i with
  | zero => exact ⟨Nat.le_refl _, hv⟩
  | succ i => have := l.above (i + 1) (Nat.succ_pos i) hi; omega

/-! ### The contraction permutation -/

private def shift (g : Graph) (x : Nat) : Nat :=
  if x < g.size then g.incoming.length + x else x - g.size

theorem contraction_perm (a : Valid g) :
    (contraction g).Perm (List.range (g.incoming.length + g.size)) := by
  refine (a.fermions.map (shift g)).trans ?_
  have nd : ((List.range (g.size + g.incoming.length)).map (shift g)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine List.nodup_range.imp_of_mem fun hx hy ne e => ne ?_
    rw [List.mem_range] at hx hy
    unfold shift at e
    split at e <;> split at e <;> omega
  refine (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr fun x => ?_
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨y, hy, rfl⟩
    unfold shift
    split <;> omega
  · intro hx
    by_cases c : x < g.incoming.length
    · exact ⟨g.size + x, by omega, by rw [shift, ite_eq_right (by omega)]; omega⟩
    · exact ⟨x - g.incoming.length, by omega, by rw [shift, ite_eq_left (by omega)]; omega⟩

private theorem contraction_line (hi : i < g.incoming.length) :
    port (contraction g) i = shift g g.incoming[i] := by
  rw [port, contraction, List.getElem?_map, List.getElem?_append_left hi,
    List.getElem?_eq_getElem hi]
  rfl

private theorem contraction_vertex (hv : v < g.size) :
    port (contraction g) (g.incoming.length + v) = shift g (g.succ v) := by
  rw [port, contraction, List.getElem?_map, List.getElem?_append_right (Nat.le_add_right ..),
    Nat.add_sub_cancel_left, succ_of_lt hv]
  rfl

private theorem line_ends (a : Valid g)
    (start : port (contraction g) i = shift g v) (hv : v < g.size + g.incoming.length)
    (x : Exits (port (contraction g)) g.incoming.length i j) :
    ∃ m, (∀ k < m, iter g.succ k v < g.size) ∧ iter g.succ m v = g.size + j := by
  induction x generalizing v with
  | @now i lt =>
    rw [start, shift] at lt ⊢
    split at lt <;> rename_i c
    · omega
    · rw [ite_eq_right c]
      exact ⟨0, fun _ h => absurd h (Nat.not_lt_zero _),
        (Nat.add_sub_of_le (Nat.le_of_not_lt c)).symm⟩
  | @later i j ge _ ih =>
    rw [start, shift] at ge ih
    split at ge <;> rename_i c
    · rw [ite_eq_left c] at ih
      obtain ⟨m, inside, e⟩ := ih (v := g.succ v) (contraction_vertex c)
        (a.succ_bound c)
      refine ⟨m + 1, fun k hk => ?_, e⟩
      cases k with
      | zero => exact c
      | succ k => exact inside k (by omega)
    · omega

/-- A line from an external source has at most `size` vertices. -/
private theorem line_short (a : Valid g) (hv : v ∈ g.incoming) {m : Nat}
    (inside : ∀ k < m, iter g.succ k v < g.size) : m ≤ g.size := by
  apply Classical.byContradiction
  intro long
  obtain ⟨L, pos, _, e⟩ := returns a fun i hi => inside i (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  rw [iter_succ] at e
  have lt := inside k (by omega)
  exact (List.nodup_append.mp a.arrivals).2.2 v hv _
    (List.mem_map.mpr ⟨_, List.mem_range.mpr lt, rfl⟩) e.symm

private theorem loop_least (a : Valid g) (hv : v < g.size) :
    (∃ L, Loop g v L) ↔ Least (port (contraction g)) (g.incoming.length + v) := by
  have translate {k : Nat} (all : ∀ i < k, iter g.succ i v < g.size) (pos : 0 < k) :
      iter (port (contraction g)) k (g.incoming.length + v) = shift g (iter g.succ k v) := by
    induction k with
    | zero => omega
    | succ k ih =>
      have hk := all k (by omega)
      rw [iter_succ, iter_succ, ← contraction_vertex hk]
      congr 1
      cases k with
      | zero => rfl
      | succ k => rw [ih (fun i hi => all i (by omega)) (by omega), shift, ite_eq_left hk]
  constructor
  · rintro ⟨L, l⟩ k
    cases k with
    | zero => exact Nat.le_refl _
    | succ k =>
      rw [translate (fun i _ => (l.all hv i).2) (Nat.succ_pos k), shift,
        ite_eq_left (l.all hv _).2]
      exact Nat.add_le_add_left (l.all hv _).1 _
  · intro least
    have all (k : Nat) : (∀ i ≤ k, v ≤ iter g.succ i v ∧ iter g.succ i v < g.size) := by
      induction k with
      | zero =>
        intro i hi
        rw [Nat.le_zero.mp hi]
        exact ⟨Nat.le_refl _, hv⟩
      | succ k ih =>
        intro i hi
        by_cases c : i ≤ k
        · exact ih i c
        · obtain rfl : i = k + 1 := by omega
          have := least (k + 1)
          rw [translate (fun i hi => (ih i (by omega)).2) (by omega), shift] at this
          have top : iter g.succ (k + 1) v < g.size + g.incoming.length := by
            rw [iter_succ]
            exact a.succ_bound (ih k (Nat.le_refl _)).2
          split at this <;> omega
    obtain ⟨L, pos, le, back, new⟩ := first (P := fun L => iter g.succ L v = v) g.size
      (returns a fun i _ => (all i i (Nat.le_refl _)).2)
    refine ⟨L, pos, le, back, fun i ip hi => ?_⟩
    have b := all i i (Nat.le_refl _)
    exact ⟨Nat.lt_of_le_of_ne b.1 (Ne.symm (new i ip hi)), b.2⟩

private theorem flow (a : Valid g) :
    g.outgoing.Perm (List.range g.incoming.length) ∧
    odd (contraction g) = (g.negative ^^ oddNumber g.size) ∧
    ∀ v ∈ g.incoming, ∃ m ≤ g.size, (∀ k < m, iter g.succ k v < g.size) ∧
      g.size ≤ iter g.succ m v := by
  obtain ⟨u, loops, p, exits, nd, mem, sign⟩ := reduce g.size (contraction_perm a)
  have ends (i : Nat) (hi : i < g.incoming.length) : ∃ m ≤ g.size,
      (∀ k < m, iter g.succ k g.incoming[i] < g.size) ∧
      iter g.succ m g.incoming[i] = g.size + port u i := by
    have mem := List.getElem_mem hi
    obtain ⟨m, inside, e⟩ := line_ends a (contraction_line hi)
      (Nat.lt_of_lt_of_le (a.starts _ mem) (Nat.le_add_right ..)) (exits i hi)
    exact ⟨m, line_short a mem inside, inside, e⟩
  have len : u.length = g.incoming.length := p.length_eq.trans List.length_range
  have out : g.outgoing = u := by
    refine List.ext_getElem (by simp [Graph.outgoing, len]) fun i hi hi' => ?_
    obtain ⟨m, le, inside, e⟩ := ends i (len ▸ hi')
    simp only [Graph.outgoing, List.getElem_map]
    rw [walk_spec inside (by omega) le, e, port, List.getElem?_eq_getElem hi']
    simp
  have count : g.cycles.length = loops.length := by
    rw [Graph.cycles, List.length_filterMap_eq_countP, List.countP_eq_length_filter,
      ← List.length_map (g.incoming.length + ·)]
    refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup ?_ nd).mpr fun x => ?_)
    · rw [List.Nodup, List.pairwise_map]
      exact (List.nodup_range.filter _).imp fun ne e => ne (Nat.add_left_cancel e)
    · rw [mem, List.mem_map]
      simp only [List.mem_filter, List.mem_range, Option.isSome_iff_exists, loopAt_iff]
      constructor
      · rintro ⟨v, ⟨hv, l⟩, rfl⟩
        exact ⟨Nat.le_add_right .., Nat.add_lt_add_left hv _, (loop_least a hv).mp l⟩
      · rintro ⟨le, lt, l⟩
        have hv : x - g.incoming.length < g.size := by omega
        have e : g.incoming.length + (x - g.incoming.length) = x := by omega
        exact ⟨_, ⟨hv, (loop_least a hv).mpr (e.symm ▸ l)⟩, e⟩
  refine ⟨out ▸ p, ?_, fun v hv => ?_⟩
  · rw [sign, Graph.negative, out, count]
    cases odd u <;> cases oddNumber g.size <;> cases oddNumber loops.length <;> rfl
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    obtain ⟨m, le, inside, e⟩ := ends i hi
    exact ⟨m, le, inside, by omega⟩

/-- Every outgoing label ends exactly one incoming line. -/
theorem outgoing_perm (a : Valid g) : g.outgoing.Perm (List.range g.incoming.length) := (flow a).1

/-- Exchanging `ψ̄ψ` at every vertex gives `oddNumber size`. Together with the
parity of the pairing of all fields this is the sign of the diagram. -/
theorem negative_eq_contraction (a : Valid g) :
    g.negative = (odd (contraction g) ^^ oddNumber g.size) := by
  rw [(flow a).2.1, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-! ## Independence of the numbering -/

section Natural
variable (a : Valid g) (b : Valid h) (φ : Iso σ g h)
include φ

private theorem succ_map (v : Nat) : h.succ (port σ v) = port σ (g.succ v) := by
  by_cases hv : v < g.size
  · exact φ.next v hv
  · have le := Nat.le_of_not_lt hv
    have out {k : Graph} (le : k.size ≤ v) : k.succ v = v := by
      rw [Graph.succ, List.getElem?_eq_none le]; rfl
    rw [port_of_le φ.perm le, out le, port_of_le φ.perm le, out (φ.size ▸ le)]

private theorem iter_map (k v : Nat) :
    iter h.succ k (port σ v) = port σ (iter g.succ k v) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter_succ, iter_succ, ih, succ_map φ]

private theorem walk_map (k v : Nat) :
    walk h k (port σ v) = (port σ (walk g k v).1, (walk g k v).2) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    have same : port σ v < h.size ↔ v < g.size := by rw [φ.size, port_lt φ.perm]
    rw [walk, walk]
    by_cases c : v < g.size
    · rw [ite_eq_left c, ite_eq_left (same.mpr c), succ_map φ, ih]
    · rw [ite_eq_right c, ite_eq_right (mt same.mp c)]

theorem paths_eq : h.paths = g.paths := by
  rw [Graph.paths, Graph.paths, φ.incoming, List.map_map, φ.size]
  exact List.map_congr_left fun v _ => by rw [Function.comp_apply, walk_map φ]

include a in
theorem outgoing_eq : h.outgoing = g.outgoing := by
  rw [Graph.outgoing, Graph.outgoing, φ.incoming, List.map_map, φ.size]
  refine List.map_congr_left fun v hv => ?_
  obtain ⟨m, le, inside, out⟩ := (flow a).2.2 v hv
  rw [Function.comp_apply, walk_map φ, walk_spec inside out le]
  exact congrArg (· - g.size) (port_of_le φ.perm out)

omit φ

/-- Start a loop at its least vertex instead. -/
private theorem rotate (l : ∀ i, iter g.succ i y < g.size) (a : Valid g) (pos : 0 < L)
    (bound : L ≤ g.size) (back : iter g.succ L y = y)
    (new : ∀ i, 0 < i → i < L → iter g.succ i y ≠ y) :
    ∃ i, Loop g (iter g.succ i y) L := by
  have least (m : Nat) : ∃ i, ∀ j ≤ m, iter g.succ i y ≤ iter g.succ j y := by
    induction m with
    | zero => exact ⟨0, fun j hj => Nat.le_of_eq (by rw [Nat.le_zero.mp hj])⟩
    | succ m ih =>
      obtain ⟨i, le⟩ := ih
      rcases Nat.le_total (iter g.succ i y) (iter g.succ (m + 1) y) with c | c
      · refine ⟨i, fun j hj => ?_⟩
        by_cases e : j = m + 1
        · exact e ▸ c
        · exact le j (by omega)
      · refine ⟨m + 1, fun j hj => ?_⟩
        by_cases e : j = m + 1
        · exact Nat.le_of_eq (by rw [e])
        · exact Nat.le_trans c (le j (by omega))
  obtain ⟨i, le⟩ := least L
  refine ⟨i, pos, bound, ?_, fun j jp hj => ?_⟩
  · rw [← iter_add, Nat.add_comm, iter_add, back]
  · rw [← iter_add]
    refine ⟨Nat.lt_of_le_of_ne ?_ fun e => new j jp hj ?_, l _⟩
    · obtain ⟨r, hr, e⟩ := periodic back pos (i + j)
      rw [e]
      exact le r (Nat.le_of_lt hr)
    · rw [Nat.add_comm, iter_add] at e
      refine (iter_cancel a (fun k _ => l k) (fun k _ => ?_) e).symm
      rw [← iter_add]
      exact l _

private theorem loop_unique (l : Loop g v L) (hv : v < g.size) (m : Loop g w M)
    (hw : w < g.size) (e : w = iter g.succ i v) : v = w := by
  obtain ⟨k, back⟩ := comes_back l.back l.pos i
  rw [← e] at back
  exact Nat.le_antisymm (e ▸ (l.all hv i).1) (back ▸ (m.all hw k).1)

include b φ in
private theorem loop_map (l : Loop g v L) (hv : v < g.size) :
    ∃ i, Loop h (iter h.succ i (port σ v)) L := by
  refine rotate (fun i => ?_) b l.pos (φ.size ▸ l.bound) ?_ fun i ip hi e => ?_
  · rw [iter_map φ, φ.size, port_lt φ.perm]
    exact (l.all hv i).2
  · rw [iter_map φ, l.back]
  · rw [iter_map φ] at e
    exact Nat.ne_of_gt (l.above i ip hi).1 (port_inj φ.perm e)

private theorem filterMap_some (f : Nat → Option Nat) (l : List Nat) :
    l.filterMap f = (l.filter fun v => (f v).isSome).filterMap f := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [List.filterMap_cons, List.filter_cons]
    cases e : f v <;> simpa [e] using ih

private theorem filterMap_eq {f f' : Nat → Option Nat} {l : List Nat}
    (e : ∀ v ∈ l, f v = f' v) : l.filterMap f = l.filterMap f' := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    obtain ⟨hv, hl⟩ := List.forall_mem_cons.mp e
    rw [List.filterMap_cons, List.filterMap_cons, hv, ih hl]

include a b φ in
/-- The loops of isomorphic diagrams have the same lengths. -/
theorem cycles_perm : h.cycles.Perm g.cycles := by
  let starts (k : Graph) := (List.range k.size).filter fun v => (loopAt k v).isSome
  have mem {k : Graph} (v : Nat) : v ∈ starts k ↔ v < k.size ∧ ∃ L, Loop k v L := by
    simp only [starts, List.mem_filter, List.mem_range, Option.isSome_iff_exists, loopAt_iff]
  have only (k : Graph) : k.cycles = (starts k).filterMap (loopAt k) := filterMap_some _ _
  have image (v : Nat) : ∃ w, ∀ L, v < g.size → Loop g v L →
      Loop h w L ∧ ∃ i, w = iter h.succ i (port σ v) := by
    by_cases c : v < g.size ∧ ∃ L, Loop g v L
    · obtain ⟨hv, L, l⟩ := c
      obtain ⟨i, m⟩ := loop_map b φ l hv
      refine ⟨iter h.succ i (port σ v), fun M _ l' => ?_⟩
      obtain rfl : M = L := Option.some.inj ((loopAt_iff.mpr l').symm.trans (loopAt_iff.mpr l))
      exact ⟨m, i, rfl⟩
    · exact ⟨0, fun L hv l => absurd ⟨hv, L, l⟩ c⟩
  let m (v : Nat) := Classical.choose (image v)
  have hm {v L : Nat} (hv : v < g.size) (l : Loop g v L) := Classical.choose_spec (image v) L hv l
  have into {v w i M : Nat} (e : w = iter h.succ i (port σ v)) (hv : v < g.size)
      (l' : Loop g v M) : w < h.size := by
    rw [e, iter_map φ, φ.size, port_lt φ.perm]
    exact (l'.all hv i).2
  have perm : ((starts g).map m).Perm (starts h) := by
    refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_range.filter _)).mpr fun w => ?_
    · rw [List.Nodup, List.pairwise_map]
      refine (List.nodup_range.filter _).imp_of_mem fun {v v'} hv hv' ne e => ne ?_
      obtain ⟨hv, L, l⟩ := (mem v).mp hv
      obtain ⟨hv', L', l'⟩ := (mem v').mp hv'
      obtain ⟨_, i, ei⟩ := hm hv l
      obtain ⟨_, j, ej⟩ := hm hv' l'
      have meet : iter g.succ i v = iter g.succ j v' := by
        apply port_inj φ.perm
        rw [← iter_map φ, ← iter_map φ]
        exact ei.symm.trans (Eq.trans e ej)
      obtain ⟨k, back⟩ := comes_back l'.back l'.pos j
      rw [← meet, ← iter_add] at back
      exact loop_unique l hv l' hv' back.symm
    · rw [List.mem_map, mem]
      constructor
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨hv, L, l⟩ := (mem v).mp hv
        obtain ⟨l', i, e⟩ := hm hv l
        exact ⟨into e hv l, L, l'⟩
      · rintro ⟨hw, L, l⟩
        obtain ⟨i, l'⟩ := loop_map a φ.symm l hw
        have hv : iter g.succ i (port (inverse σ) w) < g.size := by
          have lt := (port_lt φ.symm.perm).mpr (l.all hw i).2
          rw [iter_map φ.symm]
          exact Nat.lt_of_lt_of_eq lt φ.size
        obtain ⟨l'', j, e⟩ := hm hv l'
        refine ⟨_, (mem _).mpr ⟨hv, L, l'⟩, ?_⟩
        refine (loop_unique (i := i + j) l hw l'' (into e hv l') ?_).symm
        obtain ⟨x, _, y⟩ := port_inverse φ.perm (φ.size ▸ (l.all hw i).2)
        rw [e, iter_map φ.symm, x, y, iter_add]
  rw [only g, only h]
  refine (perm.filterMap (loopAt h)).symm.trans (.of_eq ?_)
  rw [List.filterMap_map]
  refine filterMap_eq fun v hv => ?_
  obtain ⟨hv, L, l⟩ := (mem v).mp hv
  rw [Function.comp_apply, loopAt_iff.mpr l]
  exact loopAt_iff.mpr (hm hv l).1

include a b φ in
theorem negative_eq : h.negative = g.negative := by
  rw [Graph.negative, Graph.negative, outgoing_eq a φ, (cycles_perm a b φ).length_eq]

end Natural

namespace Examples

/-- Two electrons exchange a photon. Interchanging the final states costs a sign. -/
theorem scattering :
    (Graph.mk [0, 1] [2, 3] [1, 0]).negative = false ∧
    (Graph.mk [0, 1] [3, 2] [1, 0]).outgoing = [1, 0] ∧
    (Graph.mk [0, 1] [3, 2] [1, 0]).negative = true := by decide +kernel

/-- One loop costs a sign and two loops restore it. -/
theorem loops :
    (Graph.mk [] [1, 0] [2, 3]).negative = true ∧
    (Graph.mk [] [1, 0, 3, 2] [2, 3, 0, 1]).cycles = [2, 2] ∧
    (Graph.mk [] [1, 0, 3, 2] [2, 3, 0, 1]).negative = false := by decide +kernel

/-- An electron line of one vertex and a loop of three. -/
theorem mixed : (Graph.mk [2] [1, 3, 4, 0] [2, 5, 0, 6]).paths = [1] ∧
    (Graph.mk [2] [1, 3, 4, 0] [2, 5, 0, 6]).cycles = [3] ∧
    contraction (Graph.mk [2] [1, 3, 4, 0] [2, 5, 0, 6]) = [3, 2, 4, 0, 1] := by decide +kernel

end Examples
end Canon.QEDGraph
