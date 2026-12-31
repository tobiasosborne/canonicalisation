import Canon.CosetCheck

/-!
# A compact answer with two independent replay scopes

The group may have a kernel on objects. Build chains on a separate action.
For full coverage enumerate only the unsigned images, then check the index
of the submitted subgroup. No path, coverage assertion or search choice
from the producer is an input to this test.
-/

namespace Canon.Answer

open Composition Chain
open Schreier (Generated InOrbit)

variable {G X P : Type} {K : Group G} {A : RightAction K X} {B : RightAction K P}
  {S : List G} {x : X} {neg : G → Bool} {ls fs : List (Level G P)}

/-- These are assertions. In particular, `fixers` need not generate the full
stabiliser just because a record was constructed. -/
structure Proposal (G X : Type) where
  image : X
  sign : Sign
  transporter : G
  fixers : List G
  order : Nat

variable {q : Proposal G X}

/-- Meaning of the weaker request. The sign refers to the displayed coset. -/
structure Witnessed (A : RightAction K X) (neg : G → Bool) (x : X) (S : List G)
    (q : Proposal G X) : Prop where
  permitted : Generated K S q.transporter
  reaches : A.act x q.transporter = q.image
  inside : ∀ g, Generated K q.fixers g → stabiliser A (Generated K S) x g
  size : HasOrder (Generated K q.fixers) q.order
  sign : q.sign = Coset.resultSign neg q.transporter q.fixers

/-- A stronger claim, including the minimum and *every* transport. -/
structure Complete [LE X] (A : RightAction K X) (neg : G → Bool) (x : X) (S : List G)
    (q : Proposal G X) : Prop extends Witnessed A neg x S q where
  exact : Coset.Exact A (Generated K S) x q.image q.transporter q.fixers

/-- Membership of the displayed coset can be tested by one sift, even when
the subgroup is proper. No word comparison or faithfulness is needed. -/
theorem sift_transport_iff [DecidableEq G] [DecidableEq P]
    (valid : Valid B (Generated K q.fixers) fs) (g : G) :
    sift B fs (K.mul g (K.inv q.transporter)) = true ↔
      ∃ k, Generated K q.fixers k ∧ g = K.mul k q.transporter := by
  rw [valid.sift_iff (Coset.generated_subgroup K q.fixers)]
  constructor
  · intro hg
    exact ⟨_, hg, by rw [K.mul_assoc, K.inv_mul, K.mul_one]⟩
  · rintro ⟨k, hk, rfl⟩
    rwa [K.mul_assoc, K.mul_inv, K.mul_one]

theorem Witnessed.transports (w : Witnessed A neg x S q) {k : G}
    (hk : Generated K q.fixers k) :
    Generated K S (K.mul k q.transporter) ∧ A.act x (K.mul k q.transporter) = q.image := by
  obtain ⟨allowed, fixed⟩ := w.inside k hk
  exact ⟨.mul allowed w.permitted, by
    rw [← A.act_mul, show A.act x k = x from fixed, w.reaches]⟩

theorem Witnessed.displayed_signs (w : Witnessed A neg x S q)
    (mul : ∀ g h, neg (K.mul g h) = (neg g ^^ neg h)) (b : Bool) :
    (∃ k, Generated K q.fixers k ∧ neg (K.mul k q.transporter) = b) ↔
      q.sign.allows b = true := by
  rw [w.sign]
  have neutral : neg K.one = false := by
    rw [← K.one_mul K.one, mul, Bool.xor_self]
  by_cases odd : q.fixers.any neg = true
  · refine iff_of_true ?_ (by simp [Coset.resultSign, odd, Sign.allows])
    by_cases hit : neg q.transporter = b
    · exact ⟨K.one, .one, by rw [K.one_mul, hit]⟩
    obtain ⟨k, hk, negative⟩ := (Coset.any_negative_iff mul).mp odd
    refine ⟨k, hk, ?_⟩
    rw [mul, negative]
    cases h : neg q.transporter <;> cases b <;> simp_all
  · have sign : (Coset.resultSign neg q.transporter q.fixers).allows b = true ↔
        neg q.transporter = b := by
      cases h : neg q.transporter <;> cases b <;> simp [Coset.resultSign, odd, h, Sign.allows]
    rw [sign]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have even := Bool.eq_false_iff.mpr fun h => odd ((Coset.any_negative_iff mul).mpr ⟨k, hk, h⟩)
      rw [mul, even, Bool.false_xor]
    · exact fun hit => ⟨K.one, .one, by rw [K.one_mul, hit]⟩

/-- Both signs of a *reachable* image are already established by a witnessed
zero. This conclusion requires neither minimality nor group coverage. -/
theorem Witnessed.zero (w : Witnessed A neg x S q)
    (mul : ∀ g h, neg (K.mul g h) = (neg g ^^ neg h)) (hz : q.sign = .zero) (b : Bool) :
    ∃ g, Generated K S g ∧ A.act x g = q.image ∧ neg g = b := by
  obtain ⟨k, hk, hit⟩ := (w.displayed_signs mul b).mpr (by rw [hz]; rfl)
  exact ⟨_, (w.transports hk).1, (w.transports hk).2, hit⟩

/-- The displayed image and transport determine the input. A claim accepted for
one object is therefore a false claim about every other object. -/
theorem Witnessed.input_unique {y : X} {T : List G} (w : Witnessed A neg x S q)
    (v : Witnessed A neg y T q) : x = y := by
  have back (z : X) : A.act (A.act z q.transporter) (K.inv q.transporter) = z := by
    rw [A.act_mul, K.mul_inv, A.act_one]
  rw [← back x, w.reaches, ← v.reaches, back]

/-- A positive membership answer is safe at the weaker scope. The candidate
is permitted and reaches the displayed image. -/
theorem Witnessed.sift_sound [DecidableEq G] [DecidableEq P] (w : Witnessed A neg x S q)
    (valid : Valid B (Generated K q.fixers) fs) {g : G}
    (pass : sift B fs (K.mul g (K.inv q.transporter)) = true) :
    Generated K S g ∧ A.act x g = q.image := by
  obtain ⟨k, hk, rfl⟩ := (sift_transport_iff valid g).mp pass
  exact w.transports hk

/-- A negative answer overlooks a real transport exactly when the displayed
subgroup is proper. -/
theorem Witnessed.misses_iff [DecidableEq G] [DecidableEq P] (w : Witnessed A neg x S q)
    (valid : Valid B (Generated K q.fixers) fs) :
    (∃ g, Generated K S g ∧ A.act x g = q.image ∧
      sift B fs (K.mul g (K.inv q.transporter)) = false) ↔
      Generated K q.fixers ≠ stabiliser A (Generated K S) x := by
  constructor
  · rintro ⟨g, hg, reach, miss⟩ full
    refine Bool.false_ne_true (miss.symm.trans ((sift_transport_iff valid g).mpr ?_))
    refine ⟨K.mul g (K.inv q.transporter), ?_, by rw [K.mul_assoc, K.inv_mul, K.mul_one]⟩
    rw [full]
    exact ((Coset.generated_subgroup K S).strip_iff w.permitted
      (w.reaches.trans reach.symm)).mpr hg
  · intro proper
    apply Classical.byContradiction
    intro none
    apply proper
    funext k
    refine propext ⟨w.inside k, fun hk => ?_⟩
    apply Classical.byContradiction
    intro absent
    refine none ⟨K.mul k q.transporter, .mul hk.1 w.permitted, ?_, ?_⟩
    · rw [← A.act_mul, show A.act x k = x from hk.2, w.reaches]
    · rw [K.mul_assoc, K.mul_inv, K.mul_one]
      exact (valid.reject_iff (Coset.generated_subgroup K q.fixers) k).mpr absent

section Contract

variable [LE X] {r : Proposal G X}

/-- One sift decides membership in the *full* transport set. The conclusion
has no hypothesis on the sign, so it also covers a cancelling input. -/
theorem Complete.sift_iff [DecidableEq G] [DecidableEq P] (c : Complete A neg x S q)
    (valid : Valid B (Generated K q.fixers) fs) (g : G) :
    sift B fs (K.mul g (K.inv q.transporter)) = true ↔
      Generated K S g ∧ A.act x g = q.image :=
  (sift_transport_iff valid g).trans (c.exact.transports g).symm

/-- Exactly the attainable signs of *all* permitted transports. -/
theorem Complete.signs (c : Complete A neg x S q)
    (mul : ∀ g h, neg (K.mul g h) = (neg g ^^ neg h)) (b : Bool) :
    (∃ g, Generated K S g ∧ A.act x g = q.image ∧ neg g = b) ↔ q.sign.allows b = true := by
  rw [c.sign]
  exact c.exact.signs mul b

theorem Complete.zero_iff (c : Complete A neg x S q)
    (mul : ∀ g h, neg (K.mul g h) = (neg g ^^ neg h)) :
    q.sign = .zero ↔ ∃ k, stabiliser A (Generated K S) x k ∧ neg k = true := by
  rw [c.sign]
  exact c.exact.zero_iff mul

/-- Any two complete answers to one problem describe the same mathematics.
Their displayed transports and generating lists can still differ. -/
theorem Complete.agree [Std.Antisymm (α := X) (· ≤ ·)] (c : Complete A neg x S q)
    (d : Complete A neg x S r) (mul : ∀ g h, neg (K.mul g h) = (neg g ^^ neg h)) :
    q.image = r.image ∧ q.sign = r.sign ∧ q.order = r.order ∧
      Generated K q.fixers = Generated K r.fixers ∧
      ∀ g, (∃ k, Generated K q.fixers k ∧ g = K.mul k q.transporter) ↔
        ∃ k, Generated K r.fixers k ∧ g = K.mul k r.transporter := by
  have image : q.image = r.image := c.exact.minimum.unique d.exact.minimum
  have group := c.exact.stabiliser.trans d.exact.stabiliser.symm
  have signs (b) : q.sign.allows b = true ↔ r.sign.allows b = true := by
    rw [← c.signs mul b, ← d.signs mul b, image]
  refine ⟨image, ?_, (group ▸ c.size).unique d.size, group, fun g => ?_⟩
  · have pos := signs false
    have neg := signs true
    cases hq : q.sign <;> cases hr : r.sign <;> simp_all [Sign.allows]
  · rw [← c.exact.transports, ← d.exact.transports, image]

end Contract

section Counts

variable {H J : G → Prop} {m n : Nat}

/-- Strict inclusion adds at least one element, even when generators are
redundant and the action on objects is not faithful. -/
theorem order_inclusion (h : HasOrder H m) (j : HasOrder J n) (sub : ∀ g, H g → J g) :
    m ≤ n ∧ (m = n ↔ H = J) := by
  constructor
  · obtain ⟨xs, nd, mem, rfl⟩ := h
    obtain ⟨ys, _, found, rfl⟩ := j
    exact nd.length_le_of_subset fun {g} hg => (found g).mpr (sub g ((mem g).mp hg))
  constructor
  · intro eq
    funext g
    apply propext
    refine ⟨sub g, fun hg => ?_⟩
    obtain ⟨xs, nd, mem, len⟩ := h
    obtain ⟨ys, _, found, size⟩ := j
    apply Classical.byContradiction
    intro absent
    have fresh : (g :: xs).Nodup := List.nodup_cons.mpr ⟨fun h => absent ((mem g).mp h), nd⟩
    have incl : g :: xs ⊆ ys := by
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact (found _).mpr hg
      exact (found _).mpr (sub k ((mem k).mp hk))
    have := fresh.length_le_of_subset incl
    rw [List.length_cons, size, len, eq] at this
    exact absurd this (Nat.not_succ_le_self n)
  · rintro rfl
    exact h.unique j

theorem Witnessed.lower_bound (w : Witnessed A neg x S q)
    (size : HasOrder (stabiliser A (Generated K S) x) n) :
    q.order ≤ n ∧ (q.order = n ↔ Generated K q.fixers = stabiliser A (Generated K S) x) :=
  order_inclusion w.size size w.inside

private theorem finite_stabiliser (size : HasOrder H m) (A : RightAction K X) (x : X) :
    ∃ n, HasOrder (stabiliser A H x) n := by
  classical
  obtain ⟨gs, nd, mem, _⟩ := size
  refine ⟨_, gs.filter (fun g => decide (A.Fixes x g)), nd.filter _, ?_, rfl⟩
  simp only [List.mem_filter, decide_eq_true_eq, mem, stabiliser, implies_true]

end Counts

section Local

variable [DecidableEq G] [DecidableEq P] [DecidableEq X]

/-- Independently sift every submitted map against the original group.
The second validated chain computes the order of the submitted subgroup. -/
def witnesses (B : RightAction K P) (A : RightAction K X) (neg : G → Bool)
    (x : X) (q : Proposal G X) (ls fs : List (Level G P)) : Bool :=
  sift B ls q.transporter && decide (A.act x q.transporter = q.image) &&
    q.fixers.all (fun k => sift B ls k && decide (A.act x k = x)) &&
    decide (q.sign = Coset.resultSign neg q.transporter q.fixers) && decide (order fs = q.order)

theorem witnesses_iff (valid : Valid B (Generated K S) ls)
    (fix : Valid B (Generated K q.fixers) fs) :
    witnesses B A neg x q ls fs = true ↔ Witnessed A neg x S q := by
  have sub := Coset.generated_subgroup K S
  have sz := fix.order_exact (Coset.generated_subgroup K q.fixers)
  simp only [witnesses, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    valid.sift_iff sub]
  constructor
  · rintro ⟨⟨⟨⟨allowed, reaches⟩, inside⟩, sign⟩, count⟩
    exact ⟨allowed, reaches, fun _ => Coset.generated_le (sub.stabiliser A x) inside,
      count ▸ sz, sign⟩
  · intro w
    exact ⟨⟨⟨⟨w.permitted, w.reaches⟩, fun k hk => w.inside k (.gen hk)⟩, w.sign⟩, sz.unique w.size⟩

end Local

/-- The caller counts unsigned images. Odd fixers and invisible permutations
must survive in the subgroup, but require no further image slots. -/
def Fits (A : RightAction K X) (x : X) (S : List G) (budget : Nat) : Prop :=
  ∃ n, HasOrder (InOrbit A x S) n ∧ n ≤ budget

section Coverage

variable [DecidableEq X] {ys : List X} {budget total : Nat}

theorem orbit_fits (run : search (Schreier.steps A S) x budget = some ys) :
    Fits A x S budget := by
  obtain ⟨nd, le, _⟩ := search_exact run
  obtain ⟨_, _, checked⟩ := search_discovery run
  exact ⟨_, ⟨ys, nd, Schreier.checked_orbit checked, rfl⟩, le⟩

theorem exhausted_iff :
    search (Schreier.steps A S) x budget = none ↔ ¬ Fits A x S budget := by
  constructor
  · intro failed
    obtain ⟨zs, nd, big, reach⟩ := search_none_iff.mp failed
    rintro ⟨_, ⟨ys, _, mem, rfl⟩, le⟩
    have incl : zs ⊆ ys := by
      intro z hz
      apply (mem z).mpr
      have path := reach z hz
      clear hz
      induction path with
      | refl => exact .root
      | step _ hf ih =>
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
        exact ih.act (.gen hg)
    exact Nat.not_lt_of_ge (Nat.le_trans (nd.length_le_of_subset incl) le) big
  · intro short
    cases run : search (Schreier.steps A S) x budget with
    | none => rfl
    | some ys => exact False.elim (short (orbit_fits run))

/-- The cardinality test upgrades inclusion to equality. The complete base
is needed only for the chains, never for the object action. -/
theorem index_iff (w : Witnessed A neg x S q) (size : HasOrder (Generated K S) total)
    (run : search (Schreier.steps A S) x budget = some ys) :
    total = ys.length * q.order ↔ Generated K q.fixers = stabiliser A (Generated K S) x := by
  obtain ⟨_, _, checked⟩ := search_discovery run
  obtain ⟨nd, _, _⟩ := search_exact run
  have ht := (BuildChain.representatives_spec checked).1
  have ex := Schreier.checked_orbit checked
  have tr := Transversal.of_orbit (A := A) (H := Generated K S) (b := x)
    (t := _) nd (fun y hy => ht.entry y ((ex y).mp hy))
    (fun g hg => (ex _).mpr ⟨g, hg, rfl⟩)
  obtain ⟨n, actual⟩ := finite_stabiliser size A x
  have product := size.unique (tr.order_mul (Coset.generated_subgroup K S) actual)
  change total = (ys.map _).length * n at product
  rw [List.length_map] at product
  have pos := List.length_pos_of_mem ((ex x).mpr .root)
  rw [product, Nat.mul_right_inj (Nat.ne_of_gt pos), eq_comm, (w.lower_bound actual).2]

end Coverage

section Complete

variable [LE X]

theorem exact_of_minimum {c : X} {t : G} {U : List G}
    (minimum : Minimum A (· ≤ ·) x c t (Generated K S))
    (full : Generated K U = stabiliser A (Generated K S) x) :
    Coset.Exact A (Generated K S) x c t U := by
  refine ⟨minimum, ?_, full⟩
  have sub := Coset.generated_subgroup K S
  intro g
  rw [full]
  constructor
  · rintro ⟨hg, eq⟩
    have member := (sub.strip_iff minimum.permitted (minimum.reaches.trans eq.symm)).mpr hg
    exact ⟨_, member, by rw [K.mul_assoc, K.inv_mul, K.mul_one]⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨sub.mul hk.1 minimum.permitted, by
      rw [← A.act_mul, show A.act x k = x from hk.2, minimum.reaches]⟩

variable [DecidableEq X] [DecidableLE X] {ys : List X} {budget total : Nat}

/-- Test one order identity and compare the candidate to every image. -/
def covered (q : Proposal G X) (total : Nat) (ys : List X) : Bool :=
  ys.all (fun y => decide (q.image ≤ y)) && decide (total = ys.length * q.order)

theorem covered_iff (w : Witnessed A neg x S q) (size : HasOrder (Generated K S) total)
    (run : search (Schreier.steps A S) x budget = some ys) :
    covered q total ys = true ↔ Complete A neg x S q := by
  obtain ⟨_, _, checked⟩ := search_discovery run
  have ex := Schreier.checked_orbit checked
  simp only [covered, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, index_iff w size run]
  constructor
  · rintro ⟨least, full⟩
    exact ⟨w, exact_of_minimum ⟨w.permitted, w.reaches,
      fun g hg => least _ ((ex _).mpr ⟨g, hg, rfl⟩)⟩ full⟩
  · intro c
    refine ⟨?_, c.exact.stabiliser⟩
    intro y hy
    obtain ⟨g, hg, rfl⟩ := (ex _).mp hy
    exact c.exact.minimum.least g hg

end Complete

/-- The replay level comes from the caller, outside the proposal. -/
inductive Request where
  | witnesses
  | complete (images : Nat)
  deriving Repr, DecidableEq

inductive Verdict where
  | rejected
  | inconclusive
  | accepted
  deriving Repr, DecidableEq

section Replay

variable [DecidableEq G] [DecidableEq P] [DecidableEq X] [LE X] [DecidableLE X]
  {budget : Nat}

def replay (B : RightAction K P) (A : RightAction K X) (neg : G → Bool)
    (x : X) (S : List G) (q : Proposal G X) (ls fs : List (Level G P)) (r : Request) : Verdict :=
  if witnesses B A neg x q ls fs then
    match r with
    | .witnesses => .accepted
    | .complete budget =>
      match search (Schreier.steps A S) x budget with
      | none => .inconclusive
      | some ys => if covered q (order ls) ys then .accepted else .rejected
  else .rejected

theorem replay_witnesses_iff (valid : Valid B (Generated K S) ls)
    (fix : Valid B (Generated K q.fixers) fs) :
    replay B A neg x S q ls fs .witnesses = .accepted ↔ Witnessed A neg x S q := by
  simp [replay, witnesses_iff valid fix]

theorem replay_complete_iff (valid : Valid B (Generated K S) ls)
    (fix : Valid B (Generated K q.fixers) fs) :
    replay B A neg x S q ls fs (.complete budget) = .accepted ↔
      Complete A neg x S q ∧ Fits A x S budget := by
  have size := valid.order_exact (Coset.generated_subgroup K S)
  unfold replay
  split
  · rename_i pass
    have w := (witnesses_iff valid fix).mp pass
    cases run : search (Schreier.steps A S) x budget with
    | none => simp [run, exhausted_iff.mp run]
    | some ys => simp [run, covered_iff w size run, orbit_fits run]
  · rename_i failed
    exact iff_of_false (by decide) fun c => failed ((witnesses_iff valid fix).mpr c.1.toWitnessed)

/-- Failure of a local check is rejection, even at budget zero. A valid
witness remains inconclusive if and only if too many images are needed. -/
theorem replay_inconclusive_iff (valid : Valid B (Generated K S) ls)
    (fix : Valid B (Generated K q.fixers) fs) :
    replay B A neg x S q ls fs (.complete budget) = .inconclusive ↔
      Witnessed A neg x S q ∧ ¬ Fits A x S budget := by
  unfold replay
  split
  · rename_i pass
    have w := (witnesses_iff valid fix).mp pass
    cases run : search (Schreier.steps A S) x budget with
    | none => simp [run, w, exhausted_iff.mp run]
    | some ys => simp [run, orbit_fits run]; split <;> decide
  · rename_i failed
    simp [mt (witnesses_iff valid fix).mpr failed]

end Replay

end Canon.Answer
