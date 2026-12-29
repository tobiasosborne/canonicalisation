import Canon.AnswerReplay
import Canon.OpenBoundary
import Canon.Skeleton

/-!
# Transport cosets and signs at prescribed boundary permutations

A leg exchange is a meaningful action on an open coefficient. At a *fixed*
leg map only the pointwise kernel can reverse the sign. This module gives
the query semantics independently of the implementation of a lift.
-/

namespace Canon.Answer

open Chain Composition
open Schreier (Generated)

variable {G B X : Type} {K : Group G} {L : Group B} {A : RightAction K X}
  {neg : G → Bool} {S : List G} {x : X} {q : Proposal G X}

/-- A partial subgroup describes exactly as many distinct displayed
transports as it has elements. No faithfulness on the objects is needed. -/
theorem Witnessed.coset_order (w : Witnessed A neg x S q) :
    HasOrder (fun g => ∃ k, Generated K q.fixers k ∧ g = K.mul k q.transporter) q.order := by
  obtain ⟨ks, nd, mem, len⟩ := w.size
  refine ⟨ks.map (K.mul · q.transporter), List.pairwise_map.mpr ?_, ?_, by rw [List.length_map, len]⟩
  · exact nd.imp fun {_ _} ne eq => ne (Open.cancel_right eq)
  · intro g
    simp only [List.mem_map, mem]
    exact exists_congr fun _ => and_congr_right' eq_comm

variable {ρ : Open.Hom K L} {H : G → Prop} {t : G} {y : X}
  {lift : B → Option G} {kernel : List G}

/-- A successful lift must belong to the requested subgroup. Failure means
the boundary permutation is outside its image. -/
structure Lifts (ρ : Open.Hom K L) (H : G → Prop) (lift : B → Option G) : Prop where
  sound : ∀ b k, lift b = some k → H k ∧ ρ.map k = b
  available : ∀ b, ρ.Image H b → (lift b).isSome

/-- The order of multiplication matters. Strip the known transport from the
right of the requested boundary map, then lift that residual on the input. -/
def withLegs (ρ : Open.Hom K L) (neg : G → Bool) (lift : B → Option G)
    (kernel : List G) (t : G) (b : B) : Option Sign :=
  (lift (L.mul b (L.inv (ρ.map t)))).map fun k =>
    Coset.resultSign neg (K.mul k t) kernel

theorem residual_iff (sub : IsSubgroup K H) (base : Skeleton.Arrow A H x y t) (b : B) :
    ρ.Image (stabiliser A H x) (L.mul b (L.inv (ρ.map t))) ↔
      ∃ g, Skeleton.Arrow A H x y g ∧ ρ.map g = b := by
  constructor
  · rintro ⟨k, hk, eq⟩
    exact ⟨_, Skeleton.Arrow.then hk sub base, by
      rw [ρ.map_mul, eq, L.mul_assoc, L.inv_mul, L.mul_one]⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨_, (Skeleton.bitorsor sub base g).1.mp hg, by rw [ρ.map_mul, ρ.map_inv]⟩

theorem withLegs_none_iff (sub : IsSubgroup K H) (base : Skeleton.Arrow A H x y t)
    (lifts : Lifts ρ (stabiliser A H x) lift) (b : B) :
    withLegs ρ neg lift kernel t b = none ↔
      ¬ ∃ g, Skeleton.Arrow A H x y g ∧ ρ.map g = b := by
  rw [← residual_iff sub base, withLegs]
  cases found : lift (L.mul b (L.inv (ρ.map t))) with
  | none =>
    exact iff_of_true rfl fun hb => by
      have := lifts.available _ hb
      simp [found] at this
  | some k =>
    exact iff_of_false (by simp) fun miss => miss ⟨k, lifts.sound _ _ found⟩

private theorem leg_kernel (ρ : Open.Hom K L) :
    stabiliser (A.diagonal ρ.translation) H (x, L.one) = ρ.Kernel (stabiliser A H x) := by
  funext k
  apply propext
  simp only [stabiliser, RightAction.diagonal, Prod.mk.injEq, Open.Hom.Kernel, RightAction.Fixes,
    Open.Hom.translation, L.one_mul, and_assoc]

private theorem leg_arrow (ρ : Open.Hom K L) (b : B) (g : G) :
    Skeleton.Arrow (A.diagonal ρ.translation) H (x, L.one) (y, b) g ↔
      Skeleton.Arrow A H x y g ∧ ρ.map g = b := by
  simp only [Skeleton.Arrow, RightAction.diagonal, Open.Hom.translation, Prod.mk.injEq,
    L.one_mul, and_assoc]

/-- Every sign of every transport with this precise action on the legs.
The lift function need only provide one witness when possible. -/
theorem withLegs_signs (sub : IsSubgroup K H) (base : Skeleton.Arrow A H x y t)
    (lifts : Lifts ρ (stabiliser A H x) lift)
    (gen : Generated K kernel = ρ.Kernel (stabiliser A H x))
    (mul : ∀ a b, neg (K.mul a b) = (neg a ^^ neg b)) {b : B} {s : Sign}
    (found : withLegs ρ neg lift kernel t b = some s) (bit : Bool) :
    (∃ g, Skeleton.Arrow A H x y g ∧ ρ.map g = b ∧ neg g = bit) ↔ s.allows bit = true := by
  obtain ⟨k, hit, rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨hk, right⟩ := lifts.sound _ k hit
  have move : Skeleton.Arrow (A.diagonal ρ.translation) H (x, L.one) (y, b) (K.mul k t) :=
    (leg_arrow ρ b _).mpr ⟨Skeleton.Arrow.then hk sub base, by
      rw [ρ.map_mul, right, L.mul_assoc, L.inv_mul, L.mul_one]⟩
  rw [← Skeleton.signs sub move (gen.trans (leg_kernel ρ).symm) mul bit]
  simp only [leg_arrow, and_assoc]

/-- The sign changes within a nonempty prescribed fibre exactly when
some odd symmetry fixes the entire boundary. -/
theorem withLegs_zero_iff (gen : Generated K kernel = ρ.Kernel (stabiliser A H x))
    (mul : ∀ a b, neg (K.mul a b) = (neg a ^^ neg b)) {b : B} {s : Sign}
    (found : withLegs ρ neg lift kernel t b = some s) :
    s = .zero ↔ ∃ k, ρ.Kernel (stabiliser A H x) k ∧ neg k = true := by
  obtain ⟨k, _, rfl⟩ := Option.map_eq_some_iff.mp found
  rw [← gen, ← Coset.any_negative_iff mul]
  cases h : kernel.any neg <;> cases e : neg (K.mul k t) <;> simp [Coset.resultSign, h, e]

end Canon.Answer
