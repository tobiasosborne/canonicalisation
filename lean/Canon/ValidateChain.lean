import Canon.BuildChain

/-!
# Checking arbitrary supplied transversals

Reconstruct a chain from the original action on precisely the proposed base.
At every level sift into the reference *suffix*, and compare orbit images.
No dependence on identical Schreier trees, strong generators or traversal order.
-/

namespace Canon.ValidateChain

open Chain Composition
open Schreier (Generated)

variable {G P : Type} {K : Group G} {A : RightAction K P} {H : G → Prop}
  {S : List G} {ls ref : List (Level G P)} {points : List P}

theorem fits_of_valid (V : Valid A H ls) (all : ∀ x, x ∈ points) :
    BuildChain.Fits A points.length (ls.map Level.base) H := by
  induction V with
  | nil terminal => exact terminal
  | cons _ _ ih => exact ⟨⟨points, Nat.le_refl _, fun _ _ => all _⟩, ih⟩

variable [DecidableEq G] [DecidableEq P]

def compare (A : RightAction K P) : List (Level G P) → List (Level G P) → Bool
  | [], [] => true
  | R :: rs, L :: ls =>
    let targets := L.reps.map (A.act L.base)
    decide (L.base = R.base) && L.reps.all (sift A (R :: rs)) && decide targets.Nodup &&
      R.reps.all (fun r => decide (A.act R.base r ∈ targets)) && compare A rs ls
  | _, _ => false

theorem compare_iff (V : Valid A H ref) (sub : IsSubgroup K H) :
    compare A ref ls = true ↔ ls.map Level.base = ref.map Level.base ∧ Valid A H ls := by
  induction V generalizing ls with
  | nil terminal =>
    cases ls with
    | nil => exact iff_of_true rfl ⟨rfl, .nil terminal⟩
    | cons => simp [compare]
  | @cons H R rs T tail ih =>
    cases ls with
    | nil => simp [compare]
    | cons L ls =>
      have sift_ok := (Valid.cons T tail).sift_iff sub
      simp only [compare, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, sift_ok,
        ih (sub.stabiliser A R.base), List.map_cons, List.cons.injEq]
      constructor
      · rintro ⟨⟨⟨⟨eq, members⟩, nd⟩, hit⟩, bases, valid⟩
        rw [← eq] at hit valid
        refine ⟨⟨eq, bases⟩, .cons ⟨members, nd, ?_⟩ valid⟩
        intro g hg
        obtain ⟨r, hr, e⟩ := T.cover _ hg
        rw [← eq] at e
        rw [← e]
        exact List.mem_map.mp (hit r hr)
      · rintro ⟨⟨eq, bases⟩, chain⟩
        cases chain with
        | cons TL VL =>
          rw [eq] at VL
          refine ⟨⟨⟨⟨eq, TL.member⟩, TL.distinct⟩, ?_⟩, bases, VL⟩
          intro r hr
          rw [← eq]
          exact List.mem_map.mpr (TL.cover _ (T.member _ hr))

def validate (A : RightAction K P) (budget : Nat) (S : List G) (ls : List (Level G P)) : Bool :=
  match BuildChain.build A budget (ls.map Level.base) S with
  | none => false
  | some ref => compare A ref ls

theorem validate_sound {budget : Nat} (ok : validate A budget S ls = true) :
    Valid A (Generated K S) ls := by
  unfold validate at ok
  split at ok
  · contradiction
  · rename_i h
    exact ((compare_iff (BuildChain.build_valid h) (BuildChain.generated_subgroup K S)).mp ok).2

theorem validate_iff (all : ∀ x, x ∈ points) :
    validate A points.length S ls = true ↔ Valid A (Generated K S) ls := by
  refine ⟨validate_sound, fun V => ?_⟩
  obtain ⟨ref, built⟩ := Option.isSome_iff_exists.mp
    (BuildChain.build_isSome_iff.mpr (fits_of_valid V all))
  rw [validate, built]
  exact (compare_iff (BuildChain.build_valid built) (BuildChain.generated_subgroup K S)).mpr
    ⟨(BuildChain.build_bounds built).1.symm, V⟩

end Canon.ValidateChain
