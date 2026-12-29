import Canon.Linear.Lines

/-!
# Certifying a short list of transported generators

The source of a relation includes the marked factor and slots. One
representative of each such orbit suffices under the equivariance
hypothesis below. Any other generating family with the same span works
as well. The original sums may contain cancellations and repetitions.
-/
namespace Canon.Linear
open Coefficients Composition Chain Skeleton

/-- Collect an arbitrary list including zero coefficients. -/
def collect : Row → Row
  | [] => []
  | t :: ts => merge (· + ·) (keep t.1 t.2 []) (collect ts)

theorem eval_collect (r : Row) : eval (collect r) = eval r := by
  funext f
  induction r with
  | nil => rfl
  | cons t ts ih =>
    rw [collect, eval_merge, ih, keep]
    split <;> simp only [eval_cons, eval_nil] <;> grind

theorem ordered_collect (r : Row) : ordered (collect r) := by
  induction r with
  | nil => rfl
  | cons t ts ih =>
    rw [collect]
    refine ordered_merge ?_ ih
    unfold keep
    split
    · rfl
    · rename_i nz; exact ordered_mk nz (by simp) rfl

variable {n : Nat} {T : Table} {S D : List Row}

theorem Exact.change (h : Exact n S T)
    (toD : ∀ r ∈ S, Span D (eval r)) (toS : ∀ r ∈ D, Span S (eval r)) :
    Exact n D T :=
  ⟨h.shape, fun f _ hr => (toS _ hr).vanish (h.models f),
    fun i => Span.of_rows toD (h.derived i)⟩

theorem Exact.uncollect (h : Exact n (S.map collect) T) : Exact n S T := by
  refine h.change ?_ ?_
  · intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    rw [eval_collect]
    exact .row hs
  · intro r hr
    rw [← eval_collect r]
    exact .row (List.mem_map_of_mem hr)

universe u v w z

namespace Columns
variable {G : Type u} {X : Type v} {K : Group G} {A : RightAction K X} {H : G → Prop}
  {L : Line A H Rat} {C : Section A H} (B : Columns L C)

/-- These are the exact sparse, sorted rows to feed to the verifier. -/
def compile (D : List (List (Term L.fibres))) := (D.map B.transport).map collect

def reduce (T : Table) (x : List (Term L.fibres)) := normal T (collect (B.transport x))

theorem compiled_iff (S : IsSubgroup K H) {D : List (List (Term L.fibres))}
    (ok : Exact n (B.compile D) T) (sorted : Sorted T) (x y : List (Term L.fibres)) :
    ((whole L.equations).impose (homogeneous (weight L) D)).Equal x y ↔
      B.reduce T x = B.reduce T y := by
  have ex := ok.uncollect
  rw [B.mixed_iff S D ex, reduce, reduce,
    ← ex.list_iff (ordered_normal sorted (ordered_collect _)) (ordered_normal sorted (ordered_collect _)),
    ← ex.normal_iff, ex.equivalent, ex.equivalent]
  simp only [eval_collect]

/-- Supply a complete set of marked sources under any action, with
equivariance up to the old equations and a scalar. The representative
itself need not be a surviving monomial. -/
theorem sources {M : Type w} {Y : Type z} {J : Group M} {R : RightAction J Y} {P : M → Prop}
    (S : IsSubgroup K H) (identity : Y → List (Term L.fibres))
    (all chosen : List Y) (sub : chosen ⊆ all)
    (cover : ∀ y ∈ all, ∃ x ∈ chosen, ∃ g, Arrow R P x y g)
    (moves : ∀ x y g, Arrow R P x y g → ∃ q,
      (whole L.equations).Equal (identity y) ((identity x).map (weight L q)))
    (ok : Exact n (B.compile (chosen.map identity)) T) :
    Exact n (B.compile (all.map identity)) T := by
  refine ok.change ?_ ?_
  · intro r hr
    exact .row (List.map_subset _ (List.map_subset _ (List.map_subset _ sub)) hr)
  · intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht
    obtain ⟨x, hx, g, hg⟩ := cover y hy
    obtain ⟨q, hq⟩ := moves x y g hg
    have mem : collect (B.transport (identity x)) ∈ B.compile (chosen.map identity) :=
      List.mem_map_of_mem (List.mem_map_of_mem (List.mem_map_of_mem hx))
    refine Eq.mp (congrArg (Span _) ?_) ((Span.row mem).smul q)
    rw [eval_collect, eval_collect, (B.original S _ _).mp hq]
    exact funext fun f => (B.linear.project_scale _ _ f).symm

end Columns
end Canon.Linear
