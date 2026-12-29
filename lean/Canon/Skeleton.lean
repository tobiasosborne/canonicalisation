import Canon.Coset

/-!
# Transport between independently canonicalised objects

Work over the permitted subgroup, including any part invisible on the
objects. Products act in written order. Only the two endpoint results must
be available to answer a transporter query. There is no global choice of
a path and no new search over the group.
-/

namespace Canon.Skeleton

open Composition Chain
open Schreier (Generated)

universe u v w z

variable {G : Type u} {X : Type v} {P : Type w} {K : Group G}
  {A : RightAction K X} {B : RightAction K P} {H : G → Prop}
  {x y z₀ c d : X} {g h t u₀ v₀ : G}

/-- A morphism in the action groupoid retains its group label. -/
def Arrow (A : RightAction K X) (H : G → Prop) (x y : X) (g : G) : Prop :=
  H g ∧ A.act x g = y

theorem Arrow.id (S : IsSubgroup K H) (A : RightAction K X) (x : X) :
    Arrow A H x x K.one := ⟨S.one, A.act_one x⟩

theorem Arrow.then (a : Arrow A H x y g) (S : IsSubgroup K H) (b : Arrow A H y z₀ h) :
    Arrow A H x z₀ (K.mul g h) :=
  ⟨S.mul a.1 b.1, by rw [← A.act_mul, a.2, b.2]⟩

theorem Arrow.inv (a : Arrow A H x y g) (S : IsSubgroup K H) :
    Arrow A H y x (K.inv g) :=
  ⟨S.inv a.1, by rw [← a.2, A.act_mul, K.mul_inv, A.act_one]⟩

/-- All solutions, with free and transitive actions on both ends. -/
theorem bitorsor (S : IsSubgroup K H) (a : Arrow A H x y t) (g : G) :
    (Arrow A H x y g ↔ stabiliser A H x (K.mul g (K.inv t))) ∧
    (Arrow A H x y g ↔ stabiliser A H y (K.mul (K.inv t) g)) := by
  constructor
  · refine ⟨fun b => b.then S (a.inv S), fun b => ?_⟩
    have e := Arrow.then (g := K.mul g (K.inv t)) b S a
    rwa [K.mul_assoc, K.inv_mul, K.mul_one] at e
  · refine ⟨fun b => (a.inv S).then S b, fun b => ?_⟩
    have e := a.then S (h := K.mul (K.inv t) g) b
    rwa [← K.mul_assoc, K.mul_inv, K.one_mul] at e

/-- In the order computation, replacing every source fixer by its product
with the witness gives an exact listing of the transporter without repeats.
Only the proof uses such a list. -/
theorem order (S : IsSubgroup K H) (a : Arrow A H x y t) {xs : List G}
    (nd : xs.Nodup) (full : ∀ k, k ∈ xs ↔ stabiliser A H x k) :
    let ys := xs.map fun k => K.mul k t
    ys.Nodup ∧ ys.length = xs.length ∧ ∀ g, g ∈ ys ↔ Arrow A H x y g := by
  have recover (k : G) : K.mul (K.mul k t) (K.inv t) = k := by
    rw [K.mul_assoc, K.mul_inv, K.mul_one]
  refine ⟨List.pairwise_map.mpr ?_, List.length_map _, ?_⟩
  · exact List.Pairwise.imp (fun {k l} ne e => ne (by rw [← recover k, e, recover])) nd
  · intro g
    rw [List.mem_map, (bitorsor S a g).1, ← full]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rwa [recover]
    · exact fun hg => ⟨_, hg, by rw [K.mul_assoc, K.inv_mul, K.mul_one]⟩

/-- The arrow in canonical coordinates. -/
def normalise (K : Group G) (t g u₀ : G) : G := K.mul (K.mul (K.inv t) g) u₀

theorem normalise_iff (S : IsSubgroup K H) (p : Arrow A H x c t)
    (q : Arrow A H y d u₀) (g : G) :
    Arrow A H c d (normalise K t g u₀) ↔ Arrow A H x y g := by
  refine ⟨fun b => ?_, fun a => ((p.inv S).then S a).then S q⟩
  have e := (p.then S b).then S (q.inv S)
  rwa [normalise, K.mul_assoc t _ (K.inv u₀), K.mul_assoc _ u₀, K.mul_inv,
    K.mul_one, ← K.mul_assoc t, K.mul_inv, K.one_mul] at e

theorem normalise_id (K : Group G) (t : G) : normalise K t K.one t = K.one := by
  rw [normalise, K.mul_one, K.inv_mul]

theorem normalise_mul (K : Group G) (t g u₀ h v₀ : G) :
    K.mul (normalise K t g u₀) (normalise K u₀ h v₀) =
      normalise K t (K.mul g h) v₀ := by
  simp only [normalise, K.mul_assoc]
  rw [← K.mul_assoc u₀, K.mul_inv, K.one_mul]

/-- Changing witnesses gives a commuting square, even at nontrivial automorphisms. -/
theorem change_coordinates (K : Group G) (t t' g u₀ u' : G) :
    K.mul (normalise K t g u₀) (K.mul (K.inv u₀) u') =
      K.mul (K.mul (K.inv t) t') (normalise K t' g u') := by
  simp only [normalise, K.mul_assoc]
  rw [← K.mul_assoc u₀, K.mul_inv, K.one_mul, ← K.mul_assoc t', K.mul_inv, K.one_mul]

/-- A representative of the transporter set from the first input to the second. -/
def witness (K : Group G) (t u₀ : G) : G := K.mul t (K.inv u₀)

theorem witness_mul (K : Group G) (t u₀ v₀ : G) :
    K.mul (witness K t u₀) (witness K u₀ v₀) = witness K t v₀ := by
  simp only [witness, K.mul_assoc]
  rw [← K.mul_assoc (K.inv u₀), K.inv_mul, K.one_mul]

theorem witness_inv (K : Group G) (t u₀ : G) :
    K.inv (witness K t u₀) = witness K u₀ t := by
  calc
    _ = K.mul (K.inv (witness K t u₀)) (K.mul (witness K t u₀) (witness K u₀ t)) := by
      rw [witness_mul, show witness K t t = K.one from K.mul_inv t, K.mul_one]
    _ = _ := by rw [← K.mul_assoc, K.inv_mul, K.one_mul]

section Minimum

variable {le : X → X → Prop} [Std.Antisymm le]

theorem same_iff (S : IsSubgroup K H) (p : Minimum A le x c t H)
    (q : Minimum A le y d u₀ H) :
    c = d ↔ ∃ g, Arrow A H x y g := by
  constructor
  · intro eq
    exact ⟨witness K t u₀, S.mul p.permitted (S.inv q.permitted),
      relative_transport.mp (p.reaches.trans (eq.trans q.reaches.symm))⟩
  · rintro ⟨g, a⟩
    have l := p.least _ (S.mul a.1 q.permitted)
    have r := q.least _ (S.mul (a.inv S).1 p.permitted)
    rw [← A.act_mul, a.2, q.reaches] at l
    rw [← A.act_mul, (a.inv S).2, p.reaches] at r
    exact Std.Antisymm.antisymm (r := le) _ _ l r

/-- The order on objects is used only to compare the two orbit representatives. -/
theorem member_iff (S : IsSubgroup K H) (p : Minimum A le x c t H)
    (q : Minimum A le y d u₀ H) (g : G) :
    Arrow A H x y g ↔ c = d ∧ stabiliser A H x (K.mul g (witness K u₀ t)) := by
  by_cases eq : c = d
  · have a : Arrow A H x y (witness K t u₀) :=
      ⟨S.mul p.permitted (S.inv q.permitted),
        relative_transport.mp (p.reaches.trans (eq.trans q.reaches.symm))⟩
    rw [and_iff_right eq, ← witness_inv, (bitorsor S a g).1]
  · exact iff_of_false (fun h => eq ((same_iff S p q).mpr ⟨_, h⟩)) (fun h => eq h.1)

end Minimum

section Executable

variable [DecidableEq G] [DecidableEq P]
  {ls rs : List (Level G P)} {left right : List G}

/-- Different generating lists must describe the same signed subgroup. -/
def compatible (B : RightAction K P) (ls rs : List (Level G P)) (left right : List G) : Bool :=
  left.all (sift B rs) && right.all (sift B ls)

theorem compatible_iff (l : Valid B (Generated K left) ls)
    (r : Valid B (Generated K right) rs) :
    compatible B ls rs left right = true ↔ Generated K left = Generated K right := by
  have sl := Coset.generated_subgroup K left
  have sr := Coset.generated_subgroup K right
  simp only [compatible, Bool.and_eq_true, List.all_eq_true, l.sift_iff sl, r.sift_iff sr]
  constructor
  · rintro ⟨lr, rl⟩
    funext g
    exact propext ⟨Coset.generated_le sr lr, Coset.generated_le sl rl⟩
  · intro eq
    exact ⟨fun g hg => eq ▸ (show Generated K left g from .gen hg),
      fun g hg => eq.symm ▸ (show Generated K right g from .gen hg)⟩

/-- One comparison, one product with the inverse witness, one stabiliser sift. -/
def contains [DecidableEq X] (B : RightAction K P) (ls : List (Level G P))
    (c d : X) (t u₀ g : G) : Bool :=
  decide (c = d) && sift B ls (K.mul g (witness K u₀ t))

theorem contains_iff [LE X] [DecidableEq X] [Std.Antisymm (α := X) (· ≤ ·)]
    (S : IsSubgroup K H) (p : Coset.Exact A H x c t left)
    (q : Coset.Exact A H y d u₀ right) (v : Valid B (Generated K left) ls) (g : G) :
    contains B ls c d t u₀ g = true ↔ Arrow A H x y g := by
  rw [contains, Bool.and_eq_true, decide_eq_true_eq,
    v.sift_iff (Coset.generated_subgroup K left), p.stabiliser, member_iff S p.minimum q.minimum]

end Executable

/-- The full sign set is encoded by the primary witness and the sign of the
source stabiliser generators. In particular zero is a nonempty transporter set. -/
theorem signs {left : List G} {neg : G → Bool}
    (S : IsSubgroup K H) (a : Arrow A H x y t) (gen : Generated K left = stabiliser A H x)
    (mul : ∀ a b, neg (K.mul a b) = (neg a ^^ neg b)) (b : Bool) :
    (∃ g, Arrow A H x y g ∧ neg g = b) ↔
      (Coset.resultSign neg t left).allows b = true := by
  have odd := Coset.any_negative_iff (kept := left) mul
  rw [gen] at odd
  by_cases h : left.any neg = true
  · refine iff_of_true ?_ (by simp [Coset.resultSign, h, Sign.allows])
    obtain ⟨k, hk, nk⟩ := odd.mp h
    by_cases hit : neg t = b
    · exact ⟨_, a, hit⟩
    · exact ⟨K.mul k t, Arrow.then hk S a, by rw [mul, nk]; cases b <;> simp_all⟩
  · have out : (Coset.resultSign neg t left).allows b = true ↔ neg t = b := by
      cases hb : neg t <;> cases b <;> simp [Coset.resultSign, h, hb, Sign.allows]
    rw [out]
    refine ⟨?_, fun hit => ⟨_, a, hit⟩⟩
    rintro ⟨g, hg, rfl⟩
    have even : neg (K.mul g (K.inv t)) = false := Bool.eq_false_iff.mpr fun ng =>
      h (odd.mpr ⟨_, (bitorsor S a g).1.mp hg, ng⟩)
    have e := mul (K.mul g (K.inv t)) t
    rwa [K.mul_assoc, K.inv_mul, K.mul_one, even, Bool.false_xor, eq_comm] at e

/-! ## Descent of coefficient data

The following laws use only the underlying sets of the fibres, so they
work with signs, permuted coordinates or linear maps. They require a
genuine action on the data. A projective phase cannot silently be treated
as an ordinary character.
-/

/-- A local system on the action groupoid. -/
structure Fibres (A : RightAction K X) (H : G → Prop) where
  fibre : X → Type w
  carry : ∀ {x y : X} {g : G}, Arrow A H x y g → fibre x → fibre y
  id : ∀ (S : IsSubgroup K H) (x : X) (r : fibre x), carry (Arrow.id S A x) r = r
  comp : ∀ {x y z : X} {g h : G} (S : IsSubgroup K H)
    (a : Arrow A H x y g) (b : Arrow A H y z h) (r : fibre x),
      carry (a.then S b) r = carry b (carry a r)

namespace Fibres

variable {Y : Type z} (F : Fibres A H)

/-- A readout may depend on the representative and on a vector in its fibre. -/
def InvariantAt (f : ∀ x, F.fibre x → Y) (c : X) : Prop :=
  ∀ {g : G} (a : Arrow A H c c g) (r : F.fibre c), f c (F.carry a r) = f c r

/-- All paths to a representative give the same answer precisely if its
stabiliser acts trivially on the readout. -/
theorem independent_iff (S : IsSubgroup K H) (f : ∀ x, F.fibre x → Y) (c : X) :
    F.InvariantAt f c ↔
      ∀ {x : X} {g h : G} (a : Arrow A H x c g) (b : Arrow A H x c h)
        (r : F.fibre x), f c (F.carry a r) = f c (F.carry b r) := by
  constructor
  · intro inv x g h a b r
    have e := inv ((b.inv S).then S a) (F.carry b r)
    rw [← F.comp S b] at e
    simpa only [← K.mul_assoc h, K.mul_inv, K.one_mul] using e
  · intro same g a r
    rw [same a (Arrow.id S A c), F.id S]

/-- Pull a family of readouts on representatives back to every object. -/
def extend {rep : X → X} {path : X → G}
    (walk : ∀ x, Arrow A H x (rep x) (path x)) (f : ∀ x, F.fibre x → Y) :
    ∀ x, F.fibre x → Y := fun x r => f (rep x) (F.carry (walk x) r)

def Invariant (f : ∀ x, F.fibre x → Y) : Prop :=
  ∀ {x y : X} {g : G} (a : Arrow A H x y g) (r : F.fibre x),
    f y (F.carry a r) = f x r

/-- The extension is invariant as soon as the representatives classify
orbits and every local readout respects the full residual stabiliser. -/
theorem extend_invariant (S : IsSubgroup K H) {rep : X → X} {path : X → G}
    (walk : ∀ x, Arrow A H x (rep x) (path x))
    (same : ∀ {x y : X} {g : G}, Arrow A H x y g → rep x = rep y)
    (f : ∀ x, F.fibre x → Y) (inv : ∀ x, F.InvariantAt f (rep x)) :
    F.Invariant (F.extend walk f) := by
  intro x y g a r
  unfold extend
  rw [← F.comp S a]
  have aux {d : X} (b : Arrow A H x d (K.mul g (path y))) (e : d = rep x) :
      f d (F.carry b r) = f (rep x) (F.carry (walk x) r) := by
    subst d
    exact (F.independent_iff S f _).mp (inv x) b (walk x) r
  exact aux (a.then S (walk y)) (same a).symm

theorem extend_agrees {rep : X → X} {path : X → G}
    (walk : ∀ x, Arrow A H x (rep x) (path x))
    (same : ∀ {x y : X} {g : G}, Arrow A H x y g → rep x = rep y)
    (f : ∀ x, F.fibre x → Y) (inv : ∀ x, F.InvariantAt f (rep x)) (x : X) :
    F.extend walk f (rep x) = f (rep x) := by
  have aux {d : X} (b : Arrow A H (rep x) d (path (rep x))) (e : d = rep x) :
      (fun r => f d (F.carry b r)) = f (rep x) := by
    subst d
    exact funext (inv x b)
  exact aux (walk (rep x)) (same (walk x)).symm

/-- Restricting to representatives loses no invariant information. -/
theorem extend_unique {rep : X → X} {path : X → G}
    (walk : ∀ x, Arrow A H x (rep x) (path x)) (f k : ∀ x, F.fibre x → Y)
    (hk : F.Invariant k) (agrees : ∀ x, k (rep x) = f (rep x)) :
    k = F.extend walk f := by
  funext x r
  exact (hk (walk x) r).symm.trans (congrFun (agrees x) _)

end Fibres

end Canon.Skeleton
