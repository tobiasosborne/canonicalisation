import Canon.OpenClasses
import Canon.Skeleton

/-!
# Forgetting and restoring cuts in Wick contractions

Consider a group acting on diagrams and on markings. Keeping one marking
restricts the allowed group. After the whole diagram has been normalised,
the stabiliser of the diagram acts on its possible markings. Both ways to
form the marked problem remember the same arrows, including invisible ones.
-/

namespace Canon.Wick

open Composition Chain Skeleton

universe u v w

variable {G : Type u} {X : Type v} {Y : Type w} {K : Group G}
  {A : RightAction K X} {B : RightAction K Y} {H : G → Prop}
  {x x' c : X} {y : Y} {t u' g : G}

def Orbit (A : RightAction K X) (H : G → Prop) (x z : X) : Prop :=
  ∃ g, Arrow A H x z g

/-- Cut orbit comparison with the witness, before taking cardinalities. -/
theorem move_cut (sub : IsSubgroup K H) (p : Arrow A H x c t) (q : Arrow A H x' c u') :
    Arrow A (stabiliser B H y) x x' g ↔
      Arrow B (stabiliser A H c) (B.act y t) (B.act y u') (normalise K t g u') := by
  have fix : B.act (B.act y t) (normalise K t g u') = B.act y u' ↔ B.act y g = y := by
    unfold normalise
    rw [B.act_mul, ← K.mul_assoc, ← K.mul_assoc, K.mul_inv, K.one_mul, ← B.act_mul]
    constructor
    · intro h
      have e := congrArg (B.act · (K.inv u')) h
      simpa only [B.act_mul, K.mul_assoc, K.mul_inv, K.mul_one, B.act_one] using e
    · intro h
      rw [h]
  have change := normalise_iff sub p q g
  unfold Arrow stabiliser RightAction.Fixes at *
  grind

/-- This correspondence loses no orbits, in either direction. -/
theorem same_cut (sub : IsSubgroup K H) (p : Arrow A H x c t) (q : Arrow A H x' c u') :
    Orbit A (stabiliser B H y) x x' ↔
    Orbit B (stabiliser A H c) (B.act y t) (B.act y u') := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨_, (move_cut sub p q).mp hg⟩
  · rintro ⟨k, hk⟩
    refine ⟨K.mul (K.mul t k) (K.inv u'), (move_cut sub p q).mpr ?_⟩
    unfold normalise
    rw [← K.mul_assoc, ← K.mul_assoc, K.inv_mul, K.one_mul, K.mul_assoc, K.inv_mul, K.mul_one]
    exact hk

/-- Every marking of c in the prescribed orbit arises from a diagram at
the original fixed split. Inverting its transport restores the split. -/
theorem restore (A : RightAction K X) (c : X)
    {z : Y} (mark : Orbit B H y z) :
    ∃ x t, Arrow A H x c t ∧ B.act y t = z := by
  obtain ⟨t, h, rfl⟩ := mark
  exact ⟨A.act c (K.inv t), t, ⟨h, by rw [A.act_mul, K.inv_mul, A.act_one]⟩, rfl⟩

private theorem multiply (sub : IsSubgroup K H) {m k : Nat}
    (points : HasOrder (Orbit A H x) m) (fixers : HasOrder (stabiliser A H x) k) :
    HasOrder H (m * k) := by
  classical
  obtain ⟨xs, nd, mem, rfl⟩ := points
  let pick (z : X) : G := if e : Orbit A H x z then e.choose else K.one
  have hit : ∀ z ∈ xs, H (pick z) ∧ A.act x (pick z) = z := by
    intro z hz
    have e := (mem z).mp hz
    simp only [pick, dite_eq_left e]
    exact e.choose_spec
  have T := Transversal.of_orbit (A := A) (H := H) (b := x) (t := pick) nd hit
    (fun g hg => (mem _).mpr ⟨g, hg, rfl⟩)
  simpa only [List.length_map] using T.order_mul sub fixers

/-- The two ways of counting a marked orbit agree. The number of diagrams
times the number of placements at fixed diagram equals the number of possible
markings times the number of diagrams at fixed marking. -/
theorem double_count (sub : IsSubgroup K H) {h d m p l : Nat}
    (whole : HasOrder H h) (diagrams : HasOrder (Orbit A H x) d)
    (marks : HasOrder (Orbit B H y) m)
    (placements : HasOrder (Orbit B (stabiliser A H x) y) p)
    (labelled : HasOrder (Orbit A (stabiliser B H y) x) l) :
    d * p = m * l := by
  classical
  let J := stabiliser B (stabiliser A H x) y
  have both : IsSubgroup K J := (sub.stabiliser A x).stabiliser B y
  obtain ⟨xs, nd, full, _⟩ := whole
  let ys := xs.filter (fun g => decide (J g))
  have small : HasOrder J ys.length := by
    refine ⟨ys, nd.filter _, ?_, rfl⟩
    intro g
    simp only [ys, List.mem_filter, decide_eq_true_eq, full]
    exact ⟨And.right, fun e => ⟨e.1.1, e⟩⟩
  have back : HasOrder (stabiliser A (stabiliser B H y) x) ys.length := by
    have eq : stabiliser A (stabiliser B H y) x = J := by
      funext g
      apply propext
      unfold J stabiliser
      grind
    exact eq.symm ▸ small
  have lhs := multiply sub diagrams (multiply (sub.stabiliser A x) placements small)
  have rhs := multiply sub marks (multiply (sub.stabiliser B y) labelled back)
  have pos : 0 < ys.length := by
    have e : K.one ∈ ys := by
      simp only [ys, List.mem_filter, decide_eq_true_eq, full]
      exact ⟨sub.one, both.one⟩
    exact List.length_pos_of_mem e
  have eq := lhs.unique rhs
  rw [← Nat.mul_assoc, ← Nat.mul_assoc] at eq
  exact Nat.eq_of_mul_eq_mul_right pos eq


/-- With one representative of each orbit of placements, the marked
enumeration reaches every diagram in the unmarked orbit. -/
theorem placements_cover (sub : IsSubgroup K H) {m : Nat}
    (marks : HasOrder (Orbit B H y) m)
    (rs : List ((X × G) × Nat))
    (valid : ∀ r ∈ rs, Arrow A H r.1.1 c r.1.2)
    (sizes : ∀ r ∈ rs, HasOrder (Orbit B (stabiliser A H c) (B.act y r.1.2)) r.2)
    (apart : rs.Pairwise fun r s => ¬ Orbit A (stabiliser B H y) r.1.1 s.1.1)
    (mass : (rs.map Prod.snd).sum = m) (image : Orbit A H x c) :
    ∃ r ∈ rs, Orbit A (stabiliser B H y) r.1.1 x := by
  let f (r : (X × G) × Nat) := (B.act y r.1.2, r.2)
  let R := Orbit B (stabiliser A H c)
  have each : ∀ p ∈ rs.map f, HasOrder (R p.1) p.2 := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    exact sizes _ hr
  have within : ∀ p ∈ rs.map f, ∀ z, R p.1 z → Orbit B H y z := by
    intro p hp z hz
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    obtain ⟨g, hg, eq⟩ := hz
    exact ⟨K.mul r.1.2 g, sub.mul (valid r hr).1 hg.1, by rw [← B.act_mul]; exact eq⟩
  have disjoint : (rs.map f).Pairwise fun p q => ∀ z, R p.1 z → ¬ R q.1 z := by
    rw [List.pairwise_map]
    refine apart.imp_of_mem ?_
    intro r s hr hs diff z h₁ h₂
    obtain ⟨a, ha⟩ := h₁
    obtain ⟨b, hb⟩ := h₂
    have fix := sub.stabiliser A c
    exact diff ((same_cut sub (valid r hr) (valid s hs)).mpr ⟨_, ha.then fix (hb.inv fix)⟩)
  have total : ((rs.map f).map Prod.snd).sum = m := by rw [List.map_map]; exact mass
  obtain ⟨g, hg⟩ := image
  obtain ⟨p, hp, ok⟩ := Open.mass_covers marks each within disjoint total (B.act y g)
    ⟨g, hg.1, rfl⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
  exact ⟨r, hr, (same_cut sub (valid r hr) hg).mpr ok⟩

/-! ## Orbit augmentation

Closing a compatible pair at an atom is an equivariant operation.
Transport to an old representative, then choose just one pair from the
orbit under its stabiliser. Any further symmetry of the resulting wiring
is allowed when selecting the next representative.
-/

theorem augment {Z : Type w} (C : RightAction K Z) (sub : IsSubgroup K H)
    (allowed : X → Y → Prop) (close : X → Y → Z)
    (legal : ∀ a b h, H h → allowed a b → allowed (A.act a h) (B.act b h))
    (equiv : ∀ a b h, H h → allowed a b →
      C.act (close a b) h = close (A.act a h) (B.act b h))
    (move : Orbit A H x c) (pair : allowed x y)
    (pick : Y → Prop)
    (reps : ∀ b, allowed c b → ∃ d, pick d ∧ Orbit B (stabiliser A H c) b d) :
    ∃ d, pick d ∧ allowed c d ∧ Orbit C H (close x y) (close c d) := by
  obtain ⟨h, hh, rfl⟩ := move
  have moved := legal x y h hh pair
  obtain ⟨d, picked, k, hk, rfl⟩ := reps _ moved
  have fixed : A.act (A.act x h) k = A.act x h := hk.2
  refine ⟨_, picked, ?_, K.mul h k, sub.mul hh hk.1, ?_⟩
  · simpa only [fixed] using legal _ _ _ hk.1 moved
  · rw [← C.act_mul, equiv _ _ _ hh pair, equiv _ _ _ hk.1 moved, fixed]


/-! ## Exact decomposition at a prescribed split

Legs are unnamed. An internal wire points to a different port of dual
type, and it must be present in both directions. Cutting a wire exposes
the type of each endpoint, not the type at its former partner.
-/

section Wires

open Open

variable {P Q : Type u} {T : Type v} {dual : T → T} {τ : P → T} {σ : Q → T}
  {l : P → P ⊕ T} {r : Q → Q ⊕ T} {m : P ⊕ Q → (P ⊕ Q) ⊕ T}

structure Valid (dual : T → T) (ty : P → T) (wiring : P → P ⊕ T) : Prop where
  leg : ∀ i t, wiring i = .inr t → t = ty i
  wire : ∀ i j, wiring i = .inl j →
    wiring j = .inl i ∧ i ≠ j ∧ dual (ty i) = ty j

def first (τ : P → T) (m : P ⊕ Q → (P ⊕ Q) ⊕ T) (i : P) : P ⊕ T :=
  match m (.inl i) with
  | .inl (.inl j) => .inl j
  | .inl (.inr _) => .inr (τ i)
  | .inr t => .inr t

def second (σ : Q → T) (m : P ⊕ Q → (P ⊕ Q) ⊕ T) (i : Q) : Q ⊕ T :=
  match m (.inr i) with
  | .inl (.inr j) => .inl j
  | .inl (.inl _) => .inr (σ i)
  | .inr t => .inr t

def across (m : P ⊕ Q → (P ⊕ Q) ⊕ T) (i : P) : Option Q :=
  match m (.inl i) with
  | .inl (.inr j) => some j
  | _ => none

def back (m : P ⊕ Q → (P ⊕ Q) ⊕ T) (i : Q) : Option P :=
  match m (.inr i) with
  | .inl (.inl j) => some j
  | _ => none

theorem across_iff {i : P} {j : Q} : across m i = some j ↔ m (.inl i) = .inl (.inr j) := by
  unfold across
  split <;> grind

theorem back_iff {i : Q} {j : P} : back m i = some j ↔ m (.inr i) = .inl (.inl j) := by
  unfold back
  split <;> grind

theorem Valid.first_ok (h : Valid dual (Sum.elim τ σ) m) : Valid dual τ (first τ m) where
  leg i t := by
    unfold first
    split
    · simp
    · exact fun e => (Sum.inr.inj e).symm
    · rename_i s eq
      exact fun e => (Sum.inr.inj e).symm.trans (h.leg _ _ eq)
  wire i j := by
    intro w
    have e : m (.inl i) = .inl (.inl j) := by unfold first at w; split at w <;> grind
    obtain ⟨paired, ne, typed⟩ := h.wire _ _ e
    exact ⟨by simp [first, paired], fun f => ne (congrArg Sum.inl f), typed⟩

theorem Valid.second_ok (h : Valid dual (Sum.elim τ σ) m) : Valid dual σ (second σ m) where
  leg i t := by
    unfold second
    split
    · simp
    · exact fun e => (Sum.inr.inj e).symm
    · rename_i s eq
      exact fun e => (Sum.inr.inj e).symm.trans (h.leg _ _ eq)
  wire i j := by
    intro w
    have e : m (.inr i) = .inl (.inr j) := by unfold second at w; split at w <;> grind
    obtain ⟨paired, ne, typed⟩ := h.wire _ _ e
    exact ⟨by simp [second, paired], fun f => ne (congrArg Sum.inr f), typed⟩

def splitAt (h : Valid dual (Sum.elim τ σ) m) : Cut (first τ m) (second σ m) where
  right := across m
  left := back m
  partner i j := by
    rw [across_iff, back_iff]
    exact ⟨fun e => (h.wire _ _ e).1, fun e => (h.wire _ _ e).1⟩
  open_left i j e := ⟨τ i, by simp only [first, across_iff.mp e]⟩
  open_right i j e := ⟨σ j, by simp only [second, back_iff.mp e]⟩

def DualPairs (dual : T → T) (τ : P → T) (σ : Q → T) (C : Cut l r) : Prop :=
  ∀ i j, C.right i = some j → dual (τ i) = σ j

theorem split_typed (h : Valid dual (Sum.elim τ σ) m) : DualPairs dual τ σ (splitAt h) :=
  fun _ _ e => (h.wire _ _ (across_iff.mp e)).2.2

theorem glue_split (h : Valid dual (Sum.elim τ σ) m) : (splitAt h).glue = m := by
  funext p
  cases p with
  | inl i =>
    cases e : m (.inl i) with
    | inr t => simp [Cut.glue, splitAt, across, first, e]
    | inl j => cases j <;> simp [Cut.glue, splitAt, across, first, e]
  | inr i =>
    cases e : m (.inr i) with
    | inr t => simp [Cut.glue, splitAt, back, second, e]
    | inl j => cases j <;> simp [Cut.glue, splitAt, back, second, e]


theorem left_wire (C : Cut l r) (i j : P) :
    C.glue (.inl i) = .inl (.inl j) ↔ l i = .inl j := by
  cases h : C.right i with
  | none => cases e : l i <;> simp [Cut.glue, h, e]
  | some k =>
    obtain ⟨t, e⟩ := C.open_left i k h
    simp [Cut.glue, h, e]

theorem right_wire (C : Cut l r) (i j : Q) :
    C.glue (.inr i) = .inl (.inr j) ↔ r i = .inl j := by
  cases h : C.left i with
  | none => cases e : r i <;> simp [Cut.glue, h, e]
  | some k =>
    obtain ⟨t, e⟩ := C.open_right k i h
    simp [Cut.glue, h, e]

theorem cross_wire (C : Cut l r) (i : P) (j : Q) :
    C.glue (.inl i) = .inl (.inr j) ↔ C.right i = some j := by
  cases h : C.right i <;> cases e : l i <;> simp [Cut.glue, h, e]

theorem reverse_wire (C : Cut l r) (i : P) (j : Q) :
    C.glue (.inr j) = .inl (.inl i) ↔ C.right i = some j := by
  rw [C.partner]
  cases h : C.left j <;> cases e : r j <;> simp [Cut.glue, h, e]

theorem glue_ok (inv : ∀ t, dual (dual t) = t) (hl : Valid dual τ l)
    (hr : Valid dual σ r) {C : Cut l r} (pairs : DualPairs dual τ σ C) :
    Valid dual (Sum.elim τ σ) C.glue where
  leg i t := by
    cases i with
    | inl i =>
      have typed : ∀ s, l i = .inr s → s = τ i := hl.leg i
      cases h : C.right i <;> cases e : l i <;> simp [Cut.glue, h, e] <;> grind
    | inr j =>
      have typed := hr.leg j
      cases h : C.left j <;> cases e : r j <;> simp [Cut.glue, h, e] <;> grind
  wire i j := by
    cases i <;> cases j
    · simp only [left_wire, ne_eq, Sum.inl.injEq, Sum.elim_inl]
      exact hl.wire _ _
    · rw [cross_wire, reverse_wire]
      exact fun e => ⟨e, by simp, pairs _ _ e⟩
    · rw [reverse_wire, cross_wire]
      intro e
      exact ⟨e, by simp, (congrArg dual (pairs _ _ e)).symm.trans (inv _)⟩
    · simp only [right_wire, ne_eq, Sum.inr.injEq, Sum.elim_inr]
      exact hr.wire _ _

/-- All four pieces of data are recovered without choices. -/
theorem split_glue (hl : Valid dual τ l) (hr : Valid dual σ r) (C : Cut l r) :
    first τ C.glue = l ∧ second σ C.glue = r ∧
    across C.glue = C.right ∧ back C.glue = C.left := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    cases h : C.right i with
    | none => cases e : l i <;> simp [first, Cut.glue, h, e]
    | some j =>
      obtain ⟨t, e⟩ := C.open_left i j h
      simp [first, Cut.glue, h, e, hl.leg i t e]
  · funext i
    cases h : C.left i with
    | none => cases e : r i <;> simp [second, Cut.glue, h, e]
    | some j =>
      obtain ⟨t, e⟩ := C.open_right j i h
      simp [second, Cut.glue, h, e, hr.leg i t e]
  · funext i
    cases h : C.right i <;> cases e : l i <;> simp [across, Cut.glue, h, e]
  · funext i
    cases h : C.left i <;> cases e : r i <;> simp [back, Cut.glue, h, e]

end Wires

end Canon.Wick

