import Canon.Composition

/-!
# Sifting and order in a right-action stabiliser chain

The executable input is just a list of base points with representatives.
`Valid` relates it to a subgroup predicate, taking the full stabiliser at
each step. Only the proof of the order formula constructs a group listing.
-/

namespace Canon.Chain

open Composition

universe u v

variable {G : Type u} {X : Type v} {K : Group G} {A : RightAction K X}
  {H : G → Prop} {g r : G} {b : X}

/-- Closure in the ambient group. Membership itself need not be decidable. -/
structure IsSubgroup (K : Group G) (H : G → Prop) : Prop where
  one : H K.one
  mul : ∀ {g h}, H g → H h → H (K.mul g h)
  inv : ∀ {g}, H g → H (K.inv g)

def stabiliser (A : RightAction K X) (H : G → Prop) (b : X) (g : G) : Prop :=
  H g ∧ A.Fixes b g

theorem IsSubgroup.stabiliser (S : IsSubgroup K H) (A : RightAction K X) (b : X) :
    IsSubgroup K (stabiliser A H b) := by
  refine ⟨⟨S.one, A.act_one b⟩, ?_, ?_⟩
  · rintro g h ⟨hg, fg⟩ ⟨hh, fh⟩
    exact ⟨S.mul hg hh, (A.act_mul b g h).symm.trans ((congrArg (A.act · h) fg).trans fh)⟩
  · rintro g ⟨hg, fg⟩
    refine ⟨S.inv hg, ?_⟩
    change A.act b (K.inv g) = b
    calc
      _ = A.act (A.act b g) (K.inv g) := congrArg (A.act · (K.inv g)) fg.symm
      _ = b := by rw [A.act_mul, K.mul_inv, A.act_one]

/-- Images of the base point are computed from these data. -/
structure Level (G : Type u) (X : Type v) where
  base : X
  reps : List G

variable {L : Level G X} {ls : List (Level G X)}

/-- The representatives lie in the current subgroup and hit each point of
the orbit exactly once. The representative fixing the base can be nonidentity. -/
structure Transversal (A : RightAction K X) (H : G → Prop) (L : Level G X) : Prop where
  member : ∀ r ∈ L.reps, H r
  distinct : (L.reps.map (A.act L.base)).Nodup
  cover : ∀ g, H g → ∃ r ∈ L.reps, A.act L.base r = A.act L.base g

/-- Each suffix is indexed by the actual point stabiliser of its parent. -/
inductive Valid (A : RightAction K X) : (G → Prop) → List (Level G X) → Prop
  | nil {H : G → Prop} (terminal : ∀ g, H g → g = K.one) : Valid A H []
  | cons {H : G → Prop} {L : Level G X} {ls : List (Level G X)}
      (level : Transversal A H L) (tail : Valid A (stabiliser A H L.base) ls) :
      Valid A H (L :: ls)

/-- Turn a checked orbit listing and its transport function into a level.
Only the values of t on the listed points matter. -/
theorem Transversal.of_orbit {ys : List X} {t : X → G} (distinct : ys.Nodup)
    (entry : ∀ y ∈ ys, H (t y) ∧ A.act b (t y) = y)
    (cover : ∀ g, H g → A.act b g ∈ ys) : Transversal A H ⟨b, ys.map t⟩ := by
  constructor
  · intro r hr
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
    exact (entry y hy).1
  · change ((ys.map t).map (A.act b)).Nodup
    have eq : (ys.map t).map (A.act b) = ys := by
      rw [List.map_map]
      exact (List.map_congr_left (g := id) (fun y hy => (entry y hy).2)).trans (List.map_id ys)
    exact eq.symm ▸ distinct
  · intro g hg
    have hy := cover g hg
    exact ⟨_, List.mem_map_of_mem hy, (entry _ hy).2⟩

private theorem restore (K : Group G) (g r : G) :
    K.mul (K.mul g (K.inv r)) r = g := by
  rw [K.mul_assoc, K.inv_mul, K.mul_one]

theorem IsSubgroup.restore_mem (S : IsSubgroup K H) (hr : H r)
    (h : H (K.mul g (K.inv r))) : H g :=
  restore K g r ▸ S.mul h hr

/-- For right actions the matched representative is stripped on the right. -/
theorem IsSubgroup.strip_iff (S : IsSubgroup K H) (hr : H r)
    (hit : A.act b r = A.act b g) :
    Chain.stabiliser A H b (K.mul g (K.inv r)) ↔ H g :=
  ⟨fun h => S.restore_mem hr h.1,
    fun hg => ⟨S.mul hg (S.inv hr), relative_transport.mp hit.symm⟩⟩

/-- The right cosets used for splitting a search node. -/
theorem Transversal.split_iff (T : Transversal A H L) (S : IsSubgroup K H) (g : G) :
    H g ↔ ∃ r ∈ L.reps, ∃ h, stabiliser A H L.base h ∧ K.mul h r = g := by
  constructor
  · intro hg
    obtain ⟨r, hr, hit⟩ := T.cover g hg
    exact ⟨r, hr, _, (S.strip_iff (T.member r hr) hit).mpr hg, restore K g r⟩
  · rintro ⟨r, hr, h, hh, rfl⟩
    exact S.mul hh.1 (T.member r hr)

theorem Valid.members (V : Valid A H ls) : ∀ L ∈ ls, ∀ r ∈ L.reps, H r := by
  induction V with
  | nil => simp
  | cons T _ ih =>
    intro L hL r hr
    rcases List.mem_cons.mp hL with rfl | hl
    · exact T.member r hr
    · exact (ih L hl r hr).1

section Sift

variable [DecidableEq G] [DecidableEq X]

/-- Reject a missing image immediately. At the end test the entire residue. -/
def sift (A : RightAction K X) : List (Level G X) → G → Bool
  | [], g => decide (g = K.one)
  | L :: ls, g =>
    let target := A.act L.base g
    match L.reps.find? (fun r => decide (A.act L.base r = target)) with
    | none => false
    | some r => sift A ls (K.mul g (K.inv r))

/-- Useful even before proving a chain complete. Any successful sift is a
product of listed representatives, so their membership in H suffices. -/
theorem sift_sound (S : IsSubgroup K H)
    (members : ∀ L ∈ ls, ∀ r ∈ L.reps, H r) (ok : sift A ls g = true) : H g := by
  induction ls generalizing g with
  | nil =>
    have eq : g = K.one := of_decide_eq_true ok
    exact eq.symm ▸ S.one
  | cons L ls ih =>
    simp only [sift] at ok
    split at ok
    · contradiction
    · rename_i r hit
      have hr := members L List.mem_cons_self r (List.mem_of_find?_eq_some hit)
      exact S.restore_mem hr (ih (fun l hl => members l (List.mem_cons_of_mem _ hl)) ok)

theorem Valid.sift_complete (V : Valid A H ls) (S : IsSubgroup K H) (hg : H g) :
    sift A ls g = true := by
  induction V generalizing g with
  | nil terminal => exact decide_eq_true (terminal g hg)
  | @cons H L ls T _ ih =>
    simp only [sift]
    split
    · rename_i miss
      obtain ⟨r, hr, hit⟩ := T.cover g hg
      exact False.elim (List.find?_eq_none.mp miss r hr (decide_eq_true hit))
    · rename_i r hit
      have hr := T.member r (List.mem_of_find?_eq_some hit)
      have found := List.find?_some hit
      have eq := of_decide_eq_true found
      exact ih (S.stabiliser A L.base) ((S.strip_iff hr eq).mpr hg)

theorem Valid.sift_iff (V : Valid A H ls) (S : IsSubgroup K H) (g : G) :
    sift A ls g = true ↔ H g :=
  ⟨sift_sound S V.members, V.sift_complete S⟩

theorem Valid.reject_iff (V : Valid A H ls) (S : IsSubgroup K H) (g : G) :
    sift A ls g = false ↔ ¬ H g :=
  Bool.eq_false_iff.trans (not_congr (V.sift_iff S g))

/-- Extend an independently verified suffix. Its subgroup J must be inside
the new stabiliser. To prove the reverse inclusion it suffices to sift a
spanning list, e.g. a separately justified list of Schreier generators. -/
theorem Valid.cons_of_sifts {J : G → Prop} {gens : List G}
    (V : Valid A J ls) (S : IsSubgroup K J) (T : Transversal A H L)
    (inside : ∀ g, J g → stabiliser A H L.base g)
    (span : ∀ P : G → Prop, IsSubgroup K P → (∀ g ∈ gens, P g) →
      ∀ g, stabiliser A H L.base g → P g)
    (pass : gens.all (sift A ls) = true) : Valid A H (L :: ls) := by
  have contains : ∀ g ∈ gens, J g :=
    fun g hg => sift_sound S V.members (List.all_eq_true.mp pass g hg)
  have reverse := span J S contains
  have eq : J = stabiliser A H L.base := funext fun g => propext ⟨inside g, reverse g⟩
  exact .cons T (eq ▸ V)

end Sift

/-- Exact cardinality, witnessed by a duplicate-free exhaustive list. -/
def HasOrder (H : G → Prop) (n : Nat) : Prop :=
  ∃ xs : List G, xs.Nodup ∧ (∀ g, g ∈ xs ↔ H g) ∧ xs.length = n

/-- Split at a witnessed occurrence instead of choosing decidable equality
on the ambient type, as the library's subset length bound does. -/
private theorem length_bound {xs ys : List G} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    obtain ⟨s, t, rfl⟩ := List.mem_iff_append.mp (sub List.mem_cons_self)
    have rest : xs ⊆ s ++ t := by
      intro y hy
      rcases List.mem_append.mp (sub (List.mem_cons_of_mem _ hy)) with hs | h
      · exact List.mem_append_left _ hs
      rcases List.mem_cons.mp h with rfl | ht
      · exact False.elim (fresh hy)
      · exact List.mem_append_right _ ht
    simpa only [List.length_append, List.length_cons, Nat.succ_eq_add_one, Nat.add_assoc] using
      Nat.succ_le_succ (ih tail rest)

theorem HasOrder.unique {m n : Nat} (hm : HasOrder H m) (hn : HasOrder H n) : m = n := by
  obtain ⟨xs, dx, ex, rfl⟩ := hm
  obtain ⟨ys, dy, ey, rfl⟩ := hn
  have same (g) := (ex g).trans (ey g).symm
  exact Nat.le_antisymm (length_bound dx (fun {_} => (same _).mp))
    (length_bound dy (fun {_} => (same _).mpr))

theorem IsSubgroup.order_one (S : IsSubgroup K H) (terminal : ∀ g, H g → g = K.one) :
    HasOrder H 1 := by
  refine ⟨[K.one], by simp, fun g => ?_, rfl⟩
  rw [List.mem_singleton]
  exact ⟨fun eq => eq.symm ▸ S.one, terminal g⟩

/-- In particular, representative count really is point orbit size. -/
theorem Transversal.orbit_order (T : Transversal A H L) :
    HasOrder (fun x => ∃ g, H g ∧ A.act L.base g = x) L.reps.length := by
  refine ⟨_, T.distinct, fun x => ?_, List.length_map _⟩
  rw [List.mem_map]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, T.member r hr, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact T.cover g hg

/-- If the stabiliser has order n, concatenate one translated copy of its
listing per representative. Different copies have different base images. -/
theorem Transversal.order_mul (T : Transversal A H L) (S : IsSubgroup K H) {n : Nat}
    (tail : HasOrder (stabiliser A H L.base) n) : HasOrder H (L.reps.length * n) := by
  obtain ⟨xs, distinct, mem, rfl⟩ := tail
  refine ⟨L.reps.flatMap (fun r => xs.map (fun h => K.mul h r)), ?_, ?_, ?_⟩
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro r _
      apply List.pairwise_map.mpr
      refine distinct.imp ?_
      intro h k ne eq
      have e := congrArg (fun g => K.mul g (K.inv r)) eq
      simp only [K.mul_assoc, K.mul_inv, K.mul_one] at e
      exact ne e
    · apply (List.pairwise_map.mp T.distinct).imp
      intro r s diff x hx y hy eq
      obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
      have fh : A.act L.base h = L.base := ((mem h).mp hh).2
      have fk : A.act L.base k = L.base := ((mem k).mp hk).2
      apply diff
      calc
        _ = A.act (A.act L.base h) r := congrArg (A.act · r) fh.symm
        _ = A.act L.base s := by rw [A.act_mul, eq, ← A.act_mul, fk]
  · intro g
    simp only [List.mem_flatMap, List.mem_map, mem]
    exact (T.split_iff S g).symm
  · simp only [List.length_flatMap, List.length_map, List.map_const', List.sum_replicate_nat]

/-- Compute the product directly, without forming cosets or enumerating H. -/
def order (ls : List (Level G X)) : Nat :=
  (ls.map (fun L => L.reps.length)).prod

theorem Valid.order_exact (V : Valid A H ls) (S : IsSubgroup K H) : HasOrder H (order ls) := by
  induction V with
  | nil terminal => exact S.order_one terminal
  | @cons H L ls T _ ih => exact T.order_mul S (ih (S.stabiliser A L.base))

theorem Valid.order_pos (V : Valid A H ls) (S : IsSubgroup K H) : 0 < order ls := by
  obtain ⟨xs, _, mem, eq⟩ := V.order_exact S
  rw [← eq]
  exact List.length_pos_of_mem ((mem _).mpr S.one)

theorem Valid.order_eq_one_iff (V : Valid A H ls) (S : IsSubgroup K H) :
    order ls = 1 ↔ ∀ g, H g → g = K.one := by
  constructor
  · intro eq
    obtain ⟨xs, _, mem, len⟩ := V.order_exact S
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (len.trans eq)
    intro g hg
    exact (List.mem_singleton.mp ((mem g).mpr hg)).trans
      (List.mem_singleton.mp ((mem _).mpr S.one)).symm
  · exact fun terminal => (V.order_exact S).unique (S.order_one terminal)

/-- Exact decisions and cardinality conditional on the mathematical chain
invariant. Establishing that invariant for a certificate is a separate task. -/
theorem chain_exact [DecidableEq G] [DecidableEq X] (V : Valid A H ls) (S : IsSubgroup K H) :
    (∀ g, sift A ls g = true ↔ H g) ∧ HasOrder H (order ls) :=
  ⟨V.sift_iff S, V.order_exact S⟩

/-! A noncommutative regression case. A triple (i, a, b) swaps two rows
according to i and flips the bit in each source row according to a and b. -/
namespace Example

private abbrev Elem := Bool × Bool × Bool

private def mul (g h : Elem) : Elem :=
  (g.1 ^^ h.1, g.2.1 ^^ (if g.1 then h.2.2 else h.2.1),
    g.2.2 ^^ (if g.1 then h.2.1 else h.2.2))

private def group : Group Elem where
  one := (false, false, false)
  mul := mul
  inv g := if g.1 then (true, g.2.2, g.2.1) else g
  mul_assoc := by
    rintro ⟨i, a, b⟩ ⟨j, c, d⟩ ⟨k, e, f⟩
    cases i <;> cases j <;> simp [mul]
  one_mul := by simp [mul]
  mul_one := by simp [mul]
  inv_mul := by simp only [Prod.forall]; decide
  mul_inv := by simp only [Prod.forall]; decide

private def points : RightAction group (Bool × Bool) where
  act p g := (p.1 ^^ g.1, p.2 ^^ (if p.1 then g.2.2 else g.2.1))
  act_one := by simp [group]
  act_mul := by
    rintro ⟨i, a⟩ ⟨j, c, d⟩ ⟨k, e, f⟩
    cases i <;> cases j <;> simp [group, mul]

private def first : Level Elem (Bool × Bool) :=
  ⟨(false, false), [(false, false, false), (false, true, false),
    (true, false, false), (true, true, false)]⟩

private def second : Level Elem (Bool × Bool) :=
  ⟨(true, false), [(false, false, false), (false, false, true)]⟩

private theorem valid : Valid points (fun _ => True) [first, second] := by
  refine .cons ⟨fun _ _ => trivial, ?_, ?_⟩ (.cons ⟨?_, ?_, ?_⟩ (.nil ?_))
  · decide
  · rintro ⟨i, a, b⟩ _
    exact ⟨(i, a, false), by cases i <;> cases a <;> decide, rfl⟩
  · simp [stabiliser, first, second, RightAction.Fixes, points]
  · decide
  · rintro ⟨i, a, b⟩ h
    simp [stabiliser, first, RightAction.Fixes, points] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, by cases b <;> decide, rfl⟩
  · simp [Prod.forall, stabiliser, first, second, RightAction.Fixes, points, group]

/-- Exhaustive kernel reductions, including both ways a nonmember can fail. -/
private theorem decisions :
    order [first, second] = 8 ∧
    (∀ i a b, sift points [first, second] (i, a, b) = true) ∧
    (∀ i a b, sift points [second] (i, a, b) = true ↔ i = false ∧ a = false) ∧
    order ([] : List (Level Elem (Bool × Bool))) = 1 ∧
    (∀ i a b, sift points [] (i, a, b) = true ↔ (i, a, b) = group.one) := by
  decide

/-- The nonidentity flip of row one survives the first point. -/
private theorem truncated :
    sift points [first] (false, false, true) = false ∧
    ¬ Valid points (fun _ => True) [first] := by
  refine ⟨rfl, fun V => ?_⟩
  have S : IsSubgroup group (fun _ => True) := ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩
  exact Bool.false_ne_true (V.sift_complete S (g := (false, false, true)) trivial)

private def duplicate : Level Elem (Bool × Bool) :=
  { first with reps := (false, false, true) :: first.reps }

/-- All elements still sift, but the duplicate image inflates the product. -/
private theorem duplicate_image :
    (∀ i a b, sift points [duplicate, second] (i, a, b) = true) ∧
    order [duplicate, second] = 10 ∧
    ¬ Valid points (fun _ => True) [duplicate, second] := by
  refine ⟨by decide, rfl, fun V => ?_⟩
  cases V with
  | cons T _ =>
    have repeated : ¬ (duplicate.reps.map (points.act duplicate.base)).Nodup := by decide
    exact repeated T.distinct

end Example

end Canon.Chain
