import Canon.Chain
import Canon.Schreier
import Canon.Search

/-!
# Constructing a stabiliser chain from generators

Search only point orbits. Each discovery edge extends a table of group
elements by one product. Stream all forward corrections, then reduce
the generators against the remaining base to bound the next list.
Success certifies the full stabilisers, the terminal identity test,
exact membership and the order product.
-/

namespace Canon.BuildChain

open Composition Schreier

universe u

variable {G : Type u} {X : Type} {K : Group G} {A : RightAction K X}
  {S : List G} {b : X} {ys : List X} {es : List (Nat × Nat)}

/-! ## One product per discovery edge -/

private def extend (K : Group G) (S rs : Array G) (e : Nat × Nat) : Array G :=
  rs.push (K.mul (rs[e.1]?.getD K.one) (S[e.2]?.getD K.one))

/-- Entry zero is the identity. Both lookups in `extend` succeed for a discovery tree. -/
def representatives (K : Group G) (S : List G) (es : List (Nat × Nat)) : Array G :=
  es.foldl (extend K S.toArray) #[K.one]

/-- After consuming n edges, the first n+1 points have representatives in order. -/
private structure Table (A : RightAction K X) (b : X) (S : List G) (ys : List X)
    (n : Nat) (rs : Array G) : Prop where
  size : rs.size = n + 1
  root : rs[0]? = some K.one
  entry : ∀ i, i < n + 1 → ∃ r, rs[i]? = some r ∧ Generated K S r ∧
    ys[i]? = some (A.act b r)

private theorem Table.push {n : Nat} {rs : Array G} {r : G}
    (t : Table A b S ys n rs) (hr : Generated K S r)
    (hit : ys[n + 1]? = some (A.act b r)) :
    Table A b S ys (n + 1) (rs.push r) := by
  refine ⟨by rw [Array.size_push, t.size], ?_, ?_⟩
  · rw [Array.getElem?_push, t.size, ite_eq_right (Nat.zero_ne_add_one _), t.root]
  · intro i hi
    rw [Array.getElem?_push, t.size]
    split
    · subst i
      exact ⟨r, rfl, hr, hit⟩
    · exact t.entry i (by omega)

private theorem table_of_tree (tree : OrbitTree (steps A S) b es ys) :
    Table A b S ys es.length (representatives K S es) := by
  suffices ∀ (todo done : List (Nat × Nat)) (rs : Array G), es = done ++ todo →
      Table A b S ys done.length rs →
      Table A b S ys es.length (todo.foldl (extend K S.toArray) rs) by
    apply this es [] #[K.one] rfl
    refine ⟨rfl, rfl, fun i hi => ?_⟩
    have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    exact ⟨K.one, rfl, .one, by rw [A.act_one, tree.first]⟩
  intro todo
  induction todo with
  | nil =>
    intro done rs eq t
    rw [List.append_nil] at eq
    subst es
    exact t
  | cons e todo ih =>
    obtain ⟨p, k⟩ := e
    intro done rs eq t
    have edge : es[done.length]? = some (p, k) := by
      rw [eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    obtain ⟨lt, v, f, hv, hf, hit⟩ := tree.edge _ _ _ edge
    obtain ⟨r, atParent, hr, reached⟩ := t.entry p lt
    obtain rfl := Option.some.inj (hv.symm.trans reached)
    rw [steps, List.getElem?_map, Option.map_eq_some_iff] at hf
    obtain ⟨s, hs, rfl⟩ := hf
    rw [List.foldl_cons]
    apply ih (done ++ [(p, k)]) _ (by simp [eq])
    simp only [List.length_append, List.length_singleton, extend, atParent,
      List.getElem?_toArray, hs, Option.getD_some]
    apply t.push (.mul hr (.gen (List.mem_of_getElem? hs)))
    rwa [← A.act_mul]

section

variable [DecidableEq X]

/-- Lookup is total. Only points in the orbit are used for corrections. -/
def lookup (K : Group G) (ys : List X) (rs : Array G) (v : X) : G :=
  rs[ys.idxOf v]?.getD K.one

/-- The table is a rooted transversal and its entries have exactly the orbit order. -/
theorem representatives_spec (h : checkOrbit (steps A S) b es = some ys) :
    let rs := representatives K S es
    let t := lookup K ys rs
    Transversal A b S t ∧ rs.toList = ys.map t := by
  let rs := representatives K S es
  have tree := (checkOrbit_iff.mp h).1
  have table := table_of_tree tree
  have atIdx (i : Nat) (hi : i < ys.length) :
      ∃ r, rs[i]? = some r ∧ Generated K S r ∧ A.act b r = ys[i] := by
    obtain ⟨r, hr, member, hit⟩ := table.entry i (tree.length ▸ hi)
    exact ⟨r, hr, member, Option.some.inj (hit.symm.trans (List.getElem?_eq_getElem hi))⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp tree.first
    rw [lookup, ← eq, tree.nodup.idxOf_getElem 0 lt, table.root, Option.getD_some]
  · intro v hv
    have lt := List.idxOf_lt_length_iff.mpr ((checked_orbit h v).mpr hv)
    obtain ⟨r, hr, member, hit⟩ := atIdx _ lt
    change Generated K S (lookup K ys rs v) ∧ A.act b (lookup K ys rs v) = v
    rw [lookup, hr, Option.getD_some]
    exact ⟨member, hit.trans (List.getElem_idxOf lt)⟩
  · apply List.ext_getElem (by rw [Array.length_toList, table.size, List.length_map, tree.length])
    intro i _ hi
    rw [List.length_map] at hi
    rw [List.getElem_map, lookup, tree.nodup.idxOf_getElem i hi,
      ← Array.getElem?_toList, List.getElem?_eq_getElem, Option.getD_some]

end

/-! ## Stream the Schreier generators -/

variable [DecidableEq G]

private def keep (K : Group G) (acc : List G) (g : G) : List G :=
  if g = K.one ∨ g ∈ acc then acc else g :: acc

private theorem keep_spec (K : Group G) (xs acc : List G) (nd : acc.Nodup) :
    (xs.foldl (keep K) acc).Nodup ∧
    ∀ g, g ∈ xs.foldl (keep K) acc ↔ g ∈ acc ∨ g ∈ xs ∧ g ≠ K.one := by
  induction xs generalizing acc with
  | nil => exact ⟨nd, by simp⟩
  | cons s xs ih =>
    rw [List.foldl_cons, keep]
    split
    · obtain ⟨distinct, mem⟩ := ih acc nd
      refine ⟨distinct, fun g => ?_⟩
      rw [mem, List.mem_cons]
      grind
    · rename_i fresh
      obtain ⟨distinct, mem⟩ := ih (s :: acc) (List.nodup_cons.mpr ⟨fun h => fresh (.inr h), nd⟩)
      refine ⟨distinct, fun g => ?_⟩
      rw [mem, List.mem_cons, List.mem_cons]
      grind

/-- Visit every forward edge, retaining one copy of each nonidentity correction.
The raw list of length `ys.length * S.length` occurs only in proofs. -/
def nextGenerators (A : RightAction K X) (S : List G) (ys : List X) (t : X → G) : List G :=
  ys.foldl (fun acc y =>
    let r := t y
    S.foldl (fun out s => keep K out (K.mul (K.mul r s) (K.inv (t (A.act y s))))) acc) []

variable {t : X → G}

theorem nextGenerators_spec (A : RightAction K X) (S : List G) (ys : List X) (t : X → G) :
    (nextGenerators A S ys t).Nodup ∧
    ∀ g, g ∈ nextGenerators A S ys t ↔ g ∈ generators A S ys t ∧ g ≠ K.one := by
  have eq : nextGenerators A S ys t = (generators A S ys t).foldl (keep K) [] := by
    simp only [generators, List.foldl_flatMap, List.foldl_map, nextGenerators, correction]
  rw [eq]
  simpa only [List.not_mem_nil, false_or] using keep_spec K (generators A S ys t) [] .nil

theorem nextGenerators_length_le (A : RightAction K X) (S : List G) (ys : List X) (t : X → G) :
    (nextGenerators A S ys t).length ≤ ys.length * S.length := by
  obtain ⟨nd, mem⟩ := nextGenerators_spec A S ys t
  rw [← generators_length A S ys t]
  exact nd.length_le_of_subset (fun {_} hg => ((mem _).mp hg).1)

/-- Pruning preserves the entire point stabiliser, including every invisible element. -/
theorem nextGenerators_exact (ht : Transversal A b S t)
    (ex : ∀ v, v ∈ ys ↔ InOrbit A b S v) :
    Generated K (nextGenerators A S ys t) = Chain.stabiliser A (Generated K S) b := by
  have mem := (nextGenerators_spec A S ys t).2
  funext g
  apply propext
  refine Iff.trans ?_ (generators_exact ht ex g)
  constructor
  · exact Closure.lift fun a ha => .gen ((mem a).mp ha).1
  · apply Closure.lift
    intro a ha
    by_cases id : a = K.one
    · subst a
      exact .one
    · exact .gen ((mem a).mpr ⟨ha, id⟩)

/-! ## Point budgets and the terminal test -/

/-- Each orbit under its *current* subgroup has a cover of at most `budget` points.
The pointwise stabiliser of the whole base must be trivial. -/
def Fits (A : RightAction K X) (budget : Nat) : List X → (G → Prop) → Prop
  | [], H => ∀ g, H g → g = K.one
  | b :: bs, H =>
    (∃ vs : List X, vs.length ≤ budget ∧ ∀ g, H g → A.act b g ∈ vs) ∧
    Fits A budget bs (Chain.stabiliser A H b)

private theorem terminal_iff :
    (S.all fun s => decide (s = K.one)) = true ↔ ∀ g, Generated K S g → g = K.one := by
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h g hg
    induction hg with
    | one => rfl
    | gen hs => exact h _ hs
    | mul _ _ ih ik => rw [ih, ik, K.one_mul]
    | inv _ ih => rw [ih]; exact (K.mul_one _).symm.trans (K.inv_mul _)
  · exact fun h s hs => h s (.gen hs)

/-! ## Bound generator growth by sifting against the remaining base -/

omit [DecidableEq G] in
theorem generated_subgroup (K : Group G) (S : List G) : Chain.IsSubgroup K (Generated K S) :=
  ⟨.one, fun a b => .mul a b, fun a => .inv a⟩

variable [DecidableEq X] {budget : Nat} {bs : List X} {ls : List (Chain.Level G X)}

private def place (A : RightAction K X) (b : X) (g : G) (p : List G × List G) :
    List G × List G :=
  let y := A.act b g
  if y = b then (p.1, g :: p.2)
  else match p.1.find? (fun r => decide (A.act b r = y)) with
    | none => (g :: p.1, p.2)
    | some r => (p.1, K.mul g (K.inv r) :: p.2)

omit [DecidableEq G] in
/-- A row has distinct non-root images. The residuals fix the root.
Together the two lists generate exactly the input subgroup. -/
private theorem row_spec (A : RightAction K X) (b : X) (S : List G) :
    let p := S.foldr (place A b) ([], [])
    (b :: p.1.map (A.act b)).Nodup ∧ (∀ t ∈ p.2, A.Fixes b t) ∧
      ∀ H, Chain.IsSubgroup K H →
        ((∀ g ∈ S, H g) ↔ (∀ r ∈ p.1, H r) ∧ (∀ t ∈ p.2, H t)) := by
  induction S with
  | nil => simp
  | cons g S ih =>
    simp only [List.foldr_cons] at ih ⊢
    generalize S.foldr (place A b) ([], []) = p at ih ⊢
    obtain ⟨nd, fixes, span⟩ := ih
    simp only [place]
    split
    · rename_i fixed
      refine ⟨nd, List.forall_mem_cons.mpr ⟨fixed, fixes⟩, fun H sub => ?_⟩
      rw [List.forall_mem_cons, span H sub, List.forall_mem_cons, and_left_comm]
    · rename_i moved
      split
      · rename_i miss
        have fresh : A.act b g ∉ p.1.map (A.act b) := by
          intro h
          obtain ⟨r, hr, hit⟩ := List.mem_map.mp h
          exact List.find?_eq_none.mp miss r hr (decide_eq_true hit)
        obtain ⟨root, distinct⟩ := List.nodup_cons.mp nd
        refine ⟨List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨fresh, distinct⟩⟩, fixes, ?_⟩
        · exact fun h => (List.mem_cons.mp h).elim (Ne.symm moved) root
        · intro H sub
          rw [List.forall_mem_cons, span H sub, List.forall_mem_cons, and_assoc]
      · rename_i r hit
        have found := List.find?_some hit
        have eq := of_decide_eq_true found
        refine ⟨nd, List.forall_mem_cons.mpr ⟨relative_transport.mp eq.symm, fixes⟩, ?_⟩
        intro H sub
        rw [List.forall_mem_cons, span H sub, List.forall_mem_cons, and_left_comm]
        apply and_congr_right
        intro members
        have hr := members r (List.mem_of_find?_eq_some hit)
        exact and_congr_left' ⟨fun hg => sub.mul hg (sub.inv hr), sub.restore_mem hr⟩

/-- Keep one generator per new non-root image. Strip a matching representative
on the right and process the residue at the next point. A row is allowed at
most `budget - 1` entries because the root also belongs to the orbit.
These rows need not cover the orbits. The builder still runs a search. -/
def compress (A : RightAction K X) (budget : Nat) : List X → List G → Option (List G)
  | [], S => if S.all (fun s => decide (s = K.one)) then some [] else none
  | b :: bs, S =>
    let p := S.foldr (place A b) ([], [])
    if p.1.length < budget then (compress A budget bs p.2).map (p.1 ++ ·) else none

private theorem compress_spec (A : RightAction K X) (budget : Nat) (bs : List X) (S : List G) :
    (∀ H, Chain.IsSubgroup K H → (∀ g ∈ S, H g) → Fits A budget bs H →
      (compress A budget bs S).isSome) ∧
    ∀ T, compress A budget bs S = some T →
      T.length ≤ bs.length * (budget - 1) ∧
      ∀ H, Chain.IsSubgroup K H → ((∀ g ∈ S, H g) ↔ ∀ t ∈ T, H t) := by
  induction bs generalizing S with
  | nil =>
    rw [compress]
    constructor
    · intro H _ mem fit
      rw [ite_eq_left (List.all_eq_true.mpr (fun g hg => decide_eq_true (fit g (mem g hg))))]
      rfl
    · intro T h
      split at h
      · rename_i ok
        cases h
        refine ⟨Nat.zero_le _, fun H sub => ⟨by simp, fun _ g hg => ?_⟩⟩
        rw [terminal_iff.mp ok g (.gen hg)]
        exact sub.one
      · contradiction
  | cons b bs ih =>
    have row := row_spec A b S
    simp only [compress]
    generalize S.foldr (place A b) ([], []) = p at row ⊢
    obtain ⟨nd, fixes, span⟩ := row
    constructor
    · intro H sub mem fit
      obtain ⟨⟨vs, bound, cover⟩, tail⟩ := fit
      obtain ⟨reps, rest⟩ := (span H sub).mp mem
      have incl : b :: p.1.map (A.act b) ⊆ vs := by
        refine List.cons_subset.mpr ⟨by simpa only [A.act_one] using cover _ sub.one, ?_⟩
        intro y hy
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
        exact cover r (reps r hr)
      have room := Nat.le_trans (nd.length_le_of_subset incl) bound
      rw [List.length_cons, List.length_map] at room
      change p.1.length < budget at room
      rw [ite_eq_left room, Option.isSome_map]
      exact (ih p.2).1 _ (sub.stabiliser A b) (fun g hg => ⟨rest g hg, fixes g hg⟩) tail
    · intro T h
      split at h
      · rename_i room
        obtain ⟨U, hu, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨bound, equivalent⟩ := (ih p.2).2 U hu
        constructor
        · rw [List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
          exact Nat.add_le_add bound (Nat.le_pred_of_lt room)
        · intro H sub
          rw [span H sub, List.forall_mem_append, equivalent H sub]
      · contradiction

theorem compress_complete (fit : Fits A budget bs (Generated K S)) :
    (compress A budget bs S).isSome :=
  (compress_spec A budget bs S).1 _ (generated_subgroup K S) (fun _ hg => .gen hg) fit

theorem compress_exact {T : List G} (h : compress A budget bs S = some T) :
    Generated K T = Generated K S ∧ T.length ≤ bs.length * (budget - 1) := by
  obtain ⟨bound, span⟩ := (compress_spec A budget bs S).2 T h
  refine ⟨?_, bound⟩
  funext g
  apply propext
  exact ⟨Closure.lift ((span _ (generated_subgroup K S)).mp (fun _ hg => .gen hg)),
    Closure.lift ((span _ (generated_subgroup K T)).mpr (fun _ hg => .gen hg))⟩

/-! ## Construct and certify the whole chain -/

/-- The budget is per orbit and counts the root. Every residual generator
must be the identity, even when the point action has a nontrivial kernel. -/
def build (A : RightAction K X) (budget : Nat) : List X → List G → Option (List (Chain.Level G X))
  | [], S => if S.all (fun s => decide (s = K.one)) then some [] else none
  | b :: bs, S =>
    let gs := steps A S
    (search gs b budget).bind fun ys =>
      (discoveryEdges gs ys).bind fun es =>
        let rs := representatives K S es
        let next := nextGenerators A S ys (lookup K ys rs)
        (compress A budget bs next).bind fun reduced =>
          (build A budget bs reduced).map (⟨b, rs.toList⟩ :: ·)

omit [DecidableEq G] in
private theorem no_cover (h : search (steps A S) b budget = none) :
    ¬ ∃ vs : List X, vs.length ≤ budget ∧ ∀ g, Generated K S g → A.act b g ∈ vs := by
  rintro ⟨vs, bound, cover⟩
  obtain ⟨xs, nd, big, reach⟩ := search_none_iff.mp h
  have sub : xs ⊆ vs := by
    intro x hx
    have mem : InOrbit A b S x := by
      have path := reach x hx
      clear hx
      induction path with
      | refl => exact .root
      | step _ hf ih =>
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hf
        exact ih.act (.gen hs)
    obtain ⟨g, hg, rfl⟩ := mem
    exact cover g hg
  exact Nat.not_le.mpr big (Nat.le_trans (nd.length_le_of_subset sub) bound)

private theorem build_spec (A : RightAction K X) (budget : Nat) (bs : List X) (S : List G) :
    ((build A budget bs S).isSome ↔ Fits A budget bs (Generated K S)) ∧
    ∀ ls, build A budget bs S = some ls →
      Chain.Valid A (Generated K S) ls ∧ ls.map Chain.Level.base = bs ∧
        ∀ L ∈ ls, L.reps.length ≤ budget := by
  induction bs generalizing S with
  | nil =>
    rw [build, Fits, ← terminal_iff]
    split
    · rename_i h
      refine ⟨iff_of_true rfl h, ?_⟩
      rintro _ eq
      cases eq
      exact ⟨.nil (terminal_iff.mp h), rfl, by simp⟩
    · rename_i h
      simp [h]
  | cons b bs ih =>
    simp only [build, Fits]
    cases hs : search (steps A S) b budget with
    | none => simp [no_cover hs]
    | some ys =>
      obtain ⟨es, edges, checked⟩ := search_discovery hs
      obtain ⟨nd, bound, _⟩ := search_exact hs
      obtain ⟨ht, reps⟩ := representatives_spec checked
      have ex := checked_orbit checked
      have cover : ∀ g, Generated K S g → A.act b g ∈ ys :=
        fun g hg => (ex _).mpr ⟨g, hg, rfl⟩
      simp only [Option.bind_some, edges]
      let next := nextGenerators A S ys (lookup K ys (representatives K S es))
      cases reduced : compress A budget bs next with
      | none =>
        have bad : ¬ Fits A budget bs (Chain.stabiliser A (Generated K S) b) := by
          rw [← nextGenerators_exact ht ex]
          intro fit
          have ok := compress_complete fit
          rw [reduced] at ok
          contradiction
        simp [bad]
      | some T =>
        have tail := ih T
        rw [(compress_exact reduced).1, nextGenerators_exact ht ex] at tail
        simp only [Option.bind_some, Option.isSome_map, Option.map_eq_some_iff]
        refine ⟨tail.1.trans ⟨fun h => ⟨⟨ys, bound, cover⟩, h⟩, And.right⟩, ?_⟩
        rintro _ ⟨ts, built, rfl⟩
        obtain ⟨valid, bases, bounds⟩ := tail.2 ts built
        rw [reps]
        refine ⟨.cons (Chain.Transversal.of_orbit nd ?_ cover) valid,
          by rw [List.map_cons, bases], List.forall_mem_cons.mpr ⟨?_, bounds⟩⟩
        · exact fun y hy => ht.entry y ((ex y).mp hy)
        · simpa only [List.length_map] using bound

/-- Success is equivalent to the orbit bounds and a trivial final stabiliser. -/
theorem build_isSome_iff :
    (build A budget bs S).isSome ↔ Fits A budget bs (Generated K S) :=
  (build_spec A budget bs S).1

theorem build_valid (h : build A budget bs S = some ls) : Chain.Valid A (Generated K S) ls :=
  ((build_spec A budget bs S).2 ls h).1

theorem build_bounds (h : build A budget bs S = some ls) :
    ls.map Chain.Level.base = bs ∧ ∀ L ∈ ls, L.reps.length ≤ budget :=
  ((build_spec A budget bs S).2 ls h).2

/-- Both conclusions apply to the subgroup generated by the original input. -/
theorem build_exact (h : build A budget bs S = some ls) :
    (∀ g, Chain.sift A ls g = true ↔ Generated K S g) ∧
    Chain.HasOrder (Generated K S) (Chain.order ls) :=
  Chain.chain_exact (build_valid h) (generated_subgroup K S)

/-- A sufficient budget on a finite point space. The base need only distinguish
the identity within the subgroup generated by the input list. -/
theorem build_complete {points : List X} (all : ∀ x, x ∈ points)
    (bound : points.length ≤ budget)
    (base : ∀ g, Generated K S g → (∀ b ∈ bs, A.Fixes b g) → g = K.one) :
    ∃ ls, build A budget bs S = some ls := by
  rw [← Option.isSome_iff_exists, build_isSome_iff]
  generalize Generated K S = H at base ⊢
  induction bs generalizing H with
  | nil => exact fun g hg => base g hg (by simp)
  | cons b bs ih =>
    refine ⟨⟨points, bound, fun g _ => all _⟩, ih (Chain.stabiliser A H b) ?_⟩
    intro g hg fixes
    exact base g hg.1 (List.forall_mem_cons.mpr ⟨hg.2, fixes⟩)

/-! ## Kernel-checked examples -/

namespace Examples

private def move (v : Fin 4) (g : Fin 4 × Bool) : Fin 4 :=
  (if g.2 then -v else v) + g.1

private def dihedral : Group (Fin 4 × Bool) where
  one := (0, false)
  mul a b := (move a.1 b, a.2 ^^ b.2)
  inv a := (if a.2 then a.1 else -a.1, a.2)
  mul_assoc := by simp only [Prod.forall]; decide +kernel
  one_mul := by simp only [Prod.forall]; decide +kernel
  mul_one := by simp only [Prod.forall]; decide +kernel
  inv_mul := by simp only [Prod.forall]; decide +kernel
  mul_inv := by simp only [Prod.forall]; decide +kernel

private def square : RightAction dihedral (Fin 4) where
  act := move
  act_one := by decide +kernel
  act_mul := by simp only [Prod.forall]; decide +kernel

/-- The path to 3 rotates by one and then reflects. Reversing the product reaches 1. -/
private theorem noncommuting :
    (build square 4 [0, 1] [(1, false), (0, true)]).map
      (fun ls => (ls.map Chain.Level.reps, Chain.order ls)) =
      some ([[(0, false), (1, false), (2, false), (3, true)], [(0, false), (0, true)]], 8) ∧
    (build square 4 [0] [(1, false), (0, true)]).isSome = false ∧
    (build square 3 [0, 1] [(1, false), (0, true)]).isSome = false := by
  decide +kernel

/-- Check all eight decisions for two proper subgroups. The first rejects missing
images. The second covers every point but rejects reflections at the final test. -/
private theorem subgroup :
    let even := build square 2 [0, 1] [(2, false), (0, true)]
    let rotations := build square 4 [0] [(1, false)]
    even.map Chain.order = some 4 ∧ rotations.map Chain.order = some 4 ∧
    ∀ i f, even.map (fun ls => Chain.sift square ls (i, f)) = some (i.val % 2 == 0) ∧
      rotations.map (fun ls => Chain.sift square ls (i, f)) = some (!f) := by
  decide +kernel

/-- The colliding generators leave a reflection as residue. Two small rows do
not certify that the first orbit fits, so the subsequent search must still run. -/
private theorem reduction :
    let S : List (Fin 4 × Bool) := [(1, true), (1, false), (1, false), (0, false)]
    compress square 2 [0, 1] S = some [(1, false), (0, true)] ∧
    compress square 4 [0] S = none ∧
    compress square 2 [0, 1] [(1, false), (2, false)] = none ∧
    (build square 2 [0, 1] S).isSome = false ∧
    (build square 4 [0, 1] S).map Chain.order = some 8 := by
  decide +kernel

open Schreier.Examples

/-- The two generators agree on points. Their nonidentity correction 2 must survive. -/
private theorem kernel :
    nextGenerators parity [1, 3, 0, 1] [false, true] (fun v => if v then 1 else 0) = [2] ∧
    (build parity 2 [false, true] [1, 3]).isSome = false ∧
    (build parity 1 [false] [2]).isSome = false := by
  decide +kernel

private theorem boundaries :
    (build parity 0 [] [0, 0]).map Chain.order = some 1 ∧
    (build parity 0 [] [1]).isSome = false ∧
    (build parity 0 [false] []).isSome = false ∧
    (build parity 1 [false, false] []).map (List.map Chain.Level.reps) = some [[0], [0]] := by
  decide +kernel

end Examples

end Canon.BuildChain
