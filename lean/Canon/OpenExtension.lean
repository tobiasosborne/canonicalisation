import Canon.OpenCount
import Canon.Wick

/-!
# Projecting a paired action when adding a wire

The action on the endpoints need not be a direct product. Normalising
the first endpoint also moves the second. A subgroup fixing the new
first endpoint can then be used on the second.
-/

namespace Canon.Wick

open Composition Chain Skeleton

universe u v w

variable {G : Type u} {X : Type v} {Y : Type w} {K : Group G}
    {A : RightAction K X} {B : RightAction K Y} {H : G → Prop}

/-- Only coverage is needed. The partner search can use any subgroup
fixing the anchor, for example just the individual generators fixing it. -/
theorem project_pair (sub : IsSubgroup K H)
    (legal : X → Y → Prop)
    (move : ∀ a b h, H h → legal a b → legal (A.act a h) (B.act b h))
    (anchors : X → Prop) (partners : X → Y → Prop)
    (first : ∀ a b, legal a b → ∃ d, anchors d ∧ Orbit A H a d)
    (second : ∀ d e, anchors d → legal d e →
      ∃ z, partners d z ∧ Orbit B (stabiliser A H d) e z)
    (x : X) (y : Y) (ok : legal x y) :
    ∃ t, H t ∧ anchors (A.act x t) ∧ partners (A.act x t) (B.act y t) ∧
      legal (A.act x t) (B.act y t) := by
  obtain ⟨_, anchor, g, hg, rfl⟩ := first _ _ ok
  have good := move _ _ g hg ok
  obtain ⟨_, partner, h, hh, rfl⟩ := second _ _ anchor good
  have fixed : A.act (A.act x g) h = A.act x g := hh.2
  have gh := sub.mul hg hh.1
  refine ⟨K.mul g h, gh, ?_, ?_, move _ _ _ gh ok⟩
  · rw [← A.act_mul, fixed]
    exact anchor
  · rw [← A.act_mul, fixed, ← B.act_mul]
    exact partner

end Canon.Wick

namespace Canon.Open.Matching

variable {l r : Nat} {T : Type} {a : Fin l → T} {b : Fin r → T} {f : Matching l r}

/-- Counting matched slots from either side gives the same answer. -/
theorem balanced (f : Matching l r) :
    (List.ofFn f.right).countP Option.isSome = (List.ofFn f.left).countP Option.isSome := by
  have nd : ((List.finRange l).filterMap f.right).Nodup := by
    refine List.pairwise_filterMap.mpr ((List.nodup_finRange l).imp ?_)
    intro i k ne j eq j' eq' h
    subst j'
    exact ne (Option.some.inj (((f.partner i j).mp eq).symm.trans ((f.partner k j).mp eq')))
  have perm : ((List.finRange l).filterMap f.right).Perm
      ((List.finRange r).filter fun j => (f.left j).isSome) := by
    apply (List.perm_ext_iff_of_nodup nd ((List.nodup_finRange r).filter _)).mpr
    intro j
    simp [List.mem_filterMap, f.partner, Option.isSome_iff_exists]
  have h := perm.length_eq
  rw [List.length_filterMap_eq_countP, ← List.countP_eq_length_filter] at h
  have right : List.ofFn f.right = (List.finRange l).map f.right := by
    rw [List.finRange, List.map_ofFn]; rfl
  have left : List.ofFn f.left = (List.finRange r).map f.left := by
    rw [List.finRange, List.map_ofFn]; rfl
  rw [left, right, List.countP_map, List.countP_map]
  exact h

theorem Typed.force_left (full : f.Typed a b l) (i : Fin l) :
    ∃ j, f.right i = some j := by
  have h : (List.ofFn f.right).countP Option.isSome = (List.ofFn f.right).length := by
    rw [full.2, List.length_ofFn]
  exact Option.isSome_iff_exists.mp (List.countP_eq_length.mp h _ (List.mem_ofFn.mpr ⟨i, rfl⟩))

theorem Typed.force_right (full : f.Typed a b r) (j : Fin r) :
    ∃ i, f.left j = some i := by
  have h : (List.ofFn f.left).countP Option.isSome = (List.ofFn f.left).length := by
    rw [← balanced f, full.2, List.length_ofFn]
  exact Option.isSome_iff_exists.mp (List.countP_eq_length.mp h _ (List.mem_ofFn.mpr ⟨j, rfl⟩))

end Canon.Open.Matching
