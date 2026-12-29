import Canon.Chain
import Canon.Schreier
import Canon.QuarticCheck.Slots

/-!
# Verifying strong generators by covering point images

An upper bound on the orbit at each level need only include all legal
images. The checker reaches every candidate by generators that fix the
prefix. No order computed by the producer enters this proof.
-/

namespace Canon.Glued

open Composition Chain Schreier QuarticCheck

variable {G X : Type} {K : Group G} {H : G → Prop} {S : List G} {k : Nat}

/-- A statement about the entire subgroup, including any invisible kernel. -/
structure Exact (K : Group G) (H : G → Prop) (S : List G) (k : Nat) : Prop where
  inside : ∀ g ∈ S, H g
  spans : ∀ g, H g → Generated K S g
  size : HasOrder H k

theorem Exact.iff (sub : IsSubgroup K H) (h : Exact K H S k) (g : G) :
    Generated K S g ↔ H g := by
  refine ⟨fun e => ?_, h.spans _⟩
  induction e with
  | one => exact sub.one
  | gen hm => exact h.inside _ hm
  | mul _ _ ih ij => exact sub.mul ih ij
  | inv _ ih => exact sub.inv ih

theorem Exact.card (h : Exact K H S k) : CycleSymmetry.Size {g // H g} k := by
  obtain ⟨_, nd, mem, rfl⟩ := h.size
  exact Size.listed nd mem

section Level

variable (A : RightAction K X)

/-- Current subgroup after the listed base points have been fixed. -/
def fixes (H : G → Prop) (p : List X) (g : G) : Prop :=
  H g ∧ ∀ x ∈ p, A.act x g = x

theorem fixes_subgroup (sub : IsSubgroup K H) (p : List X) : IsSubgroup K (fixes A H p) := by
  refine ⟨⟨sub.one, fun x _ => A.act_one x⟩, ?_, ?_⟩
  · intro g h hg hh
    exact ⟨sub.mul hg.1 hh.1, fun x hx => by rw [← A.act_mul, hg.2 x hx, hh.2 x hx]⟩
  · intro g hg
    refine ⟨sub.inv hg.1, fun x hx => ?_⟩
    exact (congrArg (fun y => A.act y _) (hg.2 x hx).symm).trans
      (by rw [A.act_mul, K.mul_inv, A.act_one])

theorem fixes_more (H : G → Prop) (p : List X) (b : X) :
    fixes A H (p ++ [b]) = stabiliser A (fixes A H p) b := by
  funext g
  apply propext
  simp only [fixes, stabiliser, RightAction.Fixes, List.mem_append, List.mem_singleton]
  grind

@[simp] theorem fixes_empty (H : G → Prop) : fixes A H [] = H := by
  funext g
  simp [fixes]

variable [DecidableEq X]

/-- Search only the points, stopping when the orbit no longer grows. -/
def spread (S : List G) : Nat → List X → List X
  | 0, xs => xs
  | fuel + 1, xs =>
    let ys := (xs ++ xs.flatMap (fun x => S.map (A.act x))).eraseDups
    if ys.length == xs.length then ys else spread S fuel ys

theorem spread_sound {P : G → Prop} (sub : IsSubgroup K P) (inside : ∀ g ∈ S, P g)
    {b : X} (fuel : Nat) (xs : List X)
    (start : ∀ x ∈ xs, ∃ g, P g ∧ A.act b g = x) :
    ∀ x ∈ spread A S fuel xs, ∃ g, P g ∧ A.act b g = x := by
  induction fuel generalizing xs with
  | zero => exact start
  | succ fuel ih =>
    have step : ∀ x ∈ (xs ++ xs.flatMap (fun x => S.map (A.act x))).eraseDups,
        ∃ g, P g ∧ A.act b g = x := by
      intro x hx
      rcases List.mem_append.mp (List.mem_eraseDups.mp hx) with old | new
      · exact start x old
      obtain ⟨y, hy, hx⟩ := List.mem_flatMap.mp new
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      obtain ⟨h, hh, rfl⟩ := start _ hy
      exact ⟨_, sub.mul hh (inside _ hg), (A.act_mul b h g).symm⟩
    rw [spread]
    dsimp only
    split
    · exact step
    · exact ih _ step

/-- At each level the upper bound is tested against the supplied generators
fixing the current prefix. The bottom order can come from another action. -/
def count (S : List G) (upper : List X → X → List X) (bottom : Nat) :
    List X → List X → Option Nat
  | _, [] => some bottom
  | p, b :: bs =>
    let targets := upper p b
    let T := S.filter fun g => p.all fun x => decide (A.act x g = x)
    let hit := spread A T targets.length [b]
    if targets.all (fun y => hit.contains y) then
      (count S upper bottom (p ++ [b]) bs).map (targets.length * ·)
    else none

/-- The suffix supplies generation and order only. A generator at a higher
level need not itself belong to the point stabiliser. -/
structure Covered (K : Group G) (S : List G) (H : G → Prop) (k : Nat) : Prop where
  spans : ∀ g, H g → Generated K S g
  size : HasOrder H k

private theorem level {J : G → Prop} (sub : IsSubgroup K J)
    {b : X} {ys : List X} (nd : ys.Nodup) (bound : ∀ g, J g → A.act b g ∈ ys)
    (hit : ∀ y ∈ ys, ∃ g, (J g ∧ Generated K S g) ∧ A.act b g = y)
    (tail : Covered K S (stabiliser A J b) k) : Covered K S J (ys.length * k) := by
  classical
  let t (y : X) := if h : y ∈ ys then (hit y h).choose else K.one
  have spec (y : X) (hy : y ∈ ys) : (J (t y) ∧ Generated K S (t y)) ∧ A.act b (t y) = y := by
    simp only [t, dite_eq_left hy]
    exact (hit _ hy).choose_spec
  have tr : Chain.Transversal A J ⟨b, ys.map t⟩ :=
    Chain.Transversal.of_orbit nd (fun y hy => ⟨(spec y hy).1.1, (spec y hy).2⟩) bound
  refine ⟨fun g hg => ?_, by simpa using tr.order_mul sub tail.size⟩
  obtain ⟨r, hr, h, hh, rfl⟩ := (tr.split_iff sub _).mp hg
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
  exact .mul (tail.spans h hh) (spec _ hy).1.2

theorem count_sound (sub : IsSubgroup K H) (inside : ∀ g ∈ S, H g)
    {upper : List X → X → List X}
    (nd : ∀ p b, (upper p b).Nodup)
    (bound : ∀ p b g, fixes A H p g → A.act b g ∈ upper p b)
    {p bs : List X} {bottom : Nat}
    (base : Covered K S (fixes A H (p ++ bs)) bottom)
    (ok : count A S upper bottom p bs = some k) :
    Covered K S (fixes A H p) k := by
  induction bs generalizing p k with
  | nil =>
    cases ok
    simpa using base
  | cons b bs ih =>
    rw [count] at ok
    dsimp only at ok
    split at ok
    · rename_i all
      obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp ok
      have tail := ih (p := p ++ [b]) (by simpa using base) hm
      rw [fixes_more] at tail
      have sub' := fixes_subgroup A sub p
      refine level A sub' (nd _ _) (bound _ _) (fun y hy => ?_) tail
      let P := fun g => fixes A H p g ∧ Generated K S g
      have closed : IsSubgroup K P :=
        ⟨⟨sub'.one, .one⟩, fun hg hh => ⟨sub'.mul hg.1 hh.1, .mul hg.2 hh.2⟩,
          fun hg => ⟨sub'.inv hg.1, .inv hg.2⟩⟩
      refine spread_sound A closed ?_ _ [b] ?_ y
        (List.contains_iff_mem.mp (List.all_eq_true.mp all _ hy))
      · intro g hg
        obtain ⟨hg, fix⟩ := List.mem_filter.mp hg
        exact ⟨⟨inside _ hg, fun x hx => of_decide_eq_true (List.all_eq_true.mp fix _ hx)⟩, .gen hg⟩
      · intro x hx
        rw [List.mem_singleton] at hx
        exact ⟨_, closed.one, (A.act_one b).trans hx.symm⟩
    · cases ok

end Level

variable {n : Nat}

/-- Products in written order. QuarticCheck.Move.mul applies the right operand first. -/
def moves (n : Nat) : Group (Move n) where
  one := Move.one n
  mul g h := h.mul g
  inv := Move.inv
  mul_assoc _ _ _ := Move.ext fun _ => by simp
  one_mul _ := Move.ext fun _ => by simp
  mul_one _ := Move.ext fun _ => by simp
  inv_mul _ := Move.ext fun _ => by simp
  mul_inv _ := Move.ext fun _ => by simp

def onVertices (n : Nat) : RightAction (moves n) (Fin n) where
  act v g := g.on v
  act_one := Move.on_one
  act_mul v g h := (Move.on_mul h g v).symm

def onSlots (n : Nat) : RightAction (moves n) (Slot n) where
  act s g := g s
  act_one := Move.one_apply
  act_mul s g h := (Move.mul_apply h g s).symm

end Canon.Glued
