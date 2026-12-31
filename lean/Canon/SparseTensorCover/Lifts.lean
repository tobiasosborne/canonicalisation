import Canon.SparseTensorCover.Action

/-!
A certificate only needs signed lifts of the *generators*. Match a
stabiliser element on every slot and label, then check the remaining
sign kernel separately.
-/

namespace Canon.Sparse.TensorCover
open Embedding Coverage

variable {n m : Nat} {g : Graph} {w : CosetBound.Words n m}
  {gs fs : List (SignedPerm n m)} {c : Coverage.Certificate}

def project (a : SignedPerm n m) := Coverage.table (n+m) (push a)

def Lifts (c : Coverage.Certificate) (fs : List (SignedPerm n m)) :=
  ∀ t ∈ c.generators, ∃ a ∈ fs, project a = t

theorem Lifts.word (h : Lifts c fs) {p : Nat → Nat} (gen : Count.Generated c.generators p) :
    ∃ a, Schreier.Generated (group n m) fs a ∧ ∀ i, i < n+m → p i = push a i := by
  induction gen with
  | one => exact ⟨_, .one, by rw [push_one]; intros; rfl⟩
  | @step z t _ mem ih =>
    obtain ⟨a, ha, eq⟩ := ih
    obtain ⟨b, hb, rfl⟩ := h t mem
    refine ⟨_, .mul ha (.gen hb), fun i hi => ?_⟩
    rw [push_mul, Function.comp_apply, Function.comp_apply, eq i hi, project, act_table]
    unfold push
    split
    · omega
    · split <;> omega

theorem Lifts.onto (h : Lifts c fs) (v : Coverage.Verified (incidence g w) c)
    (size : g.n = n+m) {p : Nat → Nat} (f : Iso (incidence g w) (incidence g w) p) :
    ∃ a, Schreier.Generated (group n m) fs a ∧ ∀ i, i < n+m → p i = push a i := by
  obtain ⟨z, hz, eq⟩ := (v.full _).mp f
  obtain ⟨a, ha, e⟩ := h.word hz
  exact ⟨a, ha, fun i hi => (eq i (show i < g.n by rwa [size])).trans (e i hi)⟩

abbrev Fix (gs : List (SignedPerm n m)) (w : CosetBound.Words n m) :=
  Chain.stabiliser (validWordAction n m) (Schreier.Generated (group n m) gs) w

theorem difference {a b : SignedPerm n m} (eq : ∀ i, i < n+m → push a i = push b i) :
    (group n m).mul a ((group n m).inv b) = (group n m).one ∨
    (group n m).mul a ((group n m).inv b) = negativeId n m := by
  apply kernel
  intro i hi
  rw [push_mul, Function.comp_apply, eq i hi]
  exact congrFun ((push_mul b ((group n m).inv b)).symm.trans
    (by rw [Composition.Group.mul_inv, push_one])) i

/-- All input fixers project to automorphisms. All automorphisms lift,
and the submitted signed generators span every fibre, including the kernel. -/
theorem full (v : Coverage.Verified (incidence g w) c) (size : g.n = n+m)
    (cg : g.Closed) (good : ∀ a ∈ gs, Iso g g (push a))
    (legal : ∀ a ∈ fs, Fix gs w a) (lifts : Lifts c fs)
    (sign : Schreier.Generated (group n m) gs (negativeId n m) → negativeId n m ∈ fs) :
    Schreier.Generated (group n m) fs = Fix gs w := by
  let K := group n m
  have sub : ∀ a, Schreier.Generated K fs a → Fix gs w a :=
    fun _ => Coset.generated_le ((Coset.generated_subgroup K gs).stabiliser _ _) legal
  funext a
  apply propext
  refine ⟨sub a, fun ha => ?_⟩
  have f := incidence_map cg (preserve cg good ha.1) w
  rw [show (validWordAction n m).act w a = w from ha.2] at f
  obtain ⟨b, hb, eq⟩ := lifts.onto v size f
  have diff : Schreier.Generated K fs (K.mul a (K.inv b)) := by
    rcases difference eq with one | neg
    · rw [one]; exact .one
    · have allowed : Schreier.Generated K gs (K.mul a (K.inv b)) :=
        .mul ha.1 (.inv (sub _ hb).1)
      rw [neg] at allowed ⊢
      exact .gen (sign allowed)
  have both := Schreier.Closure.mul diff hb
  rwa [K.mul_assoc, K.inv_mul, K.mul_one] at both

theorem transports {t : SignedPerm n m} {y : CosetBound.Words n m}
    (exactGroup : Schreier.Generated (group n m) fs = Fix gs w)
    (mem : Schreier.Generated (group n m) gs t)
    (hit : (validWordAction n m).act w t = y) (a : SignedPerm n m) :
    Schreier.Generated (group n m) gs a ∧ (validWordAction n m).act w a = y ↔
      ∃ b, Schreier.Generated (group n m) fs b ∧ a = (group n m).mul b t := by
  rw [exactGroup]
  constructor
  · rintro ⟨ha, same⟩
    exact ⟨_, ⟨.mul ha (.inv mem), Composition.relative_transport.mp (same.trans hit.symm)⟩,
      by rw [Composition.Group.mul_assoc, Composition.Group.inv_mul, Composition.Group.mul_one]⟩
  · rintro ⟨b, ⟨hb, fix⟩, rfl⟩
    unfold Composition.RightAction.Fixes at fix
    exact ⟨.mul hb mem, by rw [← Composition.RightAction.act_mul, fix, hit]⟩

end Canon.Sparse.TensorCover
