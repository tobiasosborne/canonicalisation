import Canon.OpenGlue
import Canon.PairCount

/-!
# Certifying a complete census of contractions by orbit mass

We count the underlying matchings before taking signs or imposing linear
relations. In particular a monomial killed by an odd stabiliser still owns
its entire orbit. The group may act with a kernel.
-/

namespace Canon.InvariantMass

open Composition Chain
open CycleSymmetry (Size)
open QuarticCheck (oddProduct mate_size)
open QuarticCounts (Matching)

variable {G X : Type} {K : Group G} {H : G → Prop}
  {A : RightAction K X} {g s n : Nat}

/-- Membership in the orbit, without any condition on the sign. -/
def Orbit (A : RightAction K X) (H : G → Prop) (x y : X) : Prop :=
  ∃ h, H h ∧ A.act x h = y

/-- Orbit–stabiliser with an exact quotient. We need only the order of the
actual stabiliser, not a faithful permutation representation of the group. -/
theorem orbit_mass (finite : Size X n) (S : IsSubgroup K H) (order : HasOrder H g)
    {x : X} (fixers : HasOrder (stabiliser A H x) s) :
    HasOrder (Orbit A H x) (g / s) ∧ g / s * s = g := by
  classical
  obtain ⟨ys, distinct, mem, _⟩ := QuarticCheck.Size.sub finite (Orbit A H x)
  let t (y : X) := if hy : Orbit A H x y then hy.choose else K.one
  have entry (y) (hy : y ∈ ys) : H (t y) ∧ A.act x (t y) = y := by
    have ex := (mem y).mp hy
    simp only [t, ex, dite_true]
    exact ex.choose_spec
  have cover (h) (hh : H h) : A.act x h ∈ ys := (mem _).mpr ⟨h, hh, rfl⟩
  have T := Transversal.of_orbit distinct entry cover
  have eq := (T.order_mul S fixers).unique order
  rw [List.length_map] at eq
  have pos : 0 < s := by
    obtain ⟨hs, _, members, rfl⟩ := fixers
    exact List.length_pos_of_mem ((members _).mpr ⟨S.one, A.act_one x⟩)
  have size : g / s = ys.length := by rw [← eq, Nat.mul_div_cancel _ pos]
  rw [size]
  exact ⟨⟨ys, distinct, mem, rfl⟩, eq⟩

theorem meet {x y z : X} (S : IsSubgroup K H)
    (u : Orbit A H x z) (v : Orbit A H y z) : Orbit A H x y := by
  obtain ⟨a, ha, rfl⟩ := u
  obtain ⟨b, hb, eq⟩ := v
  exact ⟨_, S.mul ha (S.inv hb), by
    rw [← A.act_mul, ← eq, A.act_mul, K.mul_inv, A.act_one]⟩

/-- Each row contains an orbit representative and its full stabiliser order. -/
def mass (g : Nat) (rows : List (X × Nat)) : Nat :=
  (rows.map fun r => g / r.2).sum

/-- One coverage argument works for both unrestricted and filtered censuses.
For a filtered census the predicate needs an independently established size. -/
theorem covers {P : X → Prop} {total : Nat} {rows : List (X × Nat)}
    (finite : Size X n) (whole : HasOrder P total)
    (S : IsSubgroup K H) (order : HasOrder H g)
    (checked : ∀ r ∈ rows, HasOrder (stabiliser A H r.1) r.2)
    (inside : ∀ r ∈ rows, ∀ h, H h → P (A.act r.1 h))
    (distinct : rows.Pairwise fun r t => ¬ Orbit A H r.1 t.1)
    (sum : mass g rows = total) :
    ∀ y, P y → ∃ r ∈ rows, Orbit A H r.1 y := by
  have all := Open.mass_covers (R := Orbit A H)
    (reps := rows.map fun r => (r.1, g / r.2)) whole
    (by
      intro q hq
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      exact (orbit_mass finite S order (checked r hr)).1)
    (by
      rintro q hq _ ⟨h, hh, rfl⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      exact inside r hr h hh)
    (List.pairwise_map.mpr (distinct.imp fun apart _ u v => apart (meet S u v)))
    (by rw [List.map_map]; exact sum)
  intro y hy
  obtain ⟨q, hq, rel⟩ := all y hy
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  exact ⟨r, hr, rel⟩

/-- Relabelling slots induces the mate action. For a signed group the slot
permutation can forget its sign, including an invisible minus identity. -/
def relabel {Y : Type} (p : G → CycleSymmetry.Bij Y Y)
    (unit : p K.one = .refl _) (mul : ∀ a b, p (K.mul a b) = (p a).trans (p b)) :
    RightAction K (Matching Y) where
  act M g := M.map (p g)
  act_one M := by rw [unit]; exact Matching.ext fun _ => rfl
  act_mul M a b := by rw [mul]; exact Matching.ext fun _ => rfl

theorem fixes_iff {Y : Type} {p : G → CycleSymmetry.Bij Y Y}
    {unit : p K.one = .refl _} {mul : ∀ a b, p (K.mul a b) = (p a).trans (p b)}
    {M : Matching Y} {a : G} :
    (relabel p unit mul).Fixes M a ↔ ∀ i, M.mate (p a i) = p a (M.mate i) := by
  constructor
  · intro h i
    have e := congrArg (fun q : Matching Y => q.mate (p a i)) h.symm
    change M.mate (p a i) = p a (M.mate ((p a).inv (p a i))) at e
    rwa [(p a).left] at e
  · intro h
    apply Matching.ext
    intro i
    change p a (M.mate ((p a).inv i)) = M.mate i
    rw [← h, (p a).right]

/-- Arbitrary valences, derivative slots, factor groups and slot characters.
Every fixed-point-free mate involution is covered. -/
theorem matchings {m : Nat} {A : RightAction K (Matching (Fin (2 * m)))}
    {rows : List (Matching (Fin (2 * m)) × Nat)}
    (S : IsSubgroup K H) (order : HasOrder H g)
    (checked : ∀ r ∈ rows, HasOrder (stabiliser A H r.1) r.2)
    (distinct : rows.Pairwise fun r t => ¬ Orbit A H r.1 t.1)
    (sum : mass g rows = oddProduct m) :
    ∀ y, ∃ r ∈ rows, Orbit A H r.1 y := by
  have finite := mate_size (m := m) (CycleSymmetry.Size.fin (2 * m))
  obtain ⟨xs, dis, all, len⟩ := QuarticCheck.Size.enumerate finite
  have whole : HasOrder (fun _ : Matching (Fin (2 * m)) => True) (oddProduct m) :=
    ⟨xs, dis, fun x => iff_true_intro (all x), len⟩
  exact fun y => covers finite whole S order checked (by simp) distinct sum y trivial

/-- The order budgets for 16, 18 and 20 slots, respectively. -/
theorem budgets : oddProduct 8 = 2027025 ∧ oddProduct 9 = 34459425 ∧
    oddProduct 10 = 654729075 := by decide +kernel

end Canon.InvariantMass
