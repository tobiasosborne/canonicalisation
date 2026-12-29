import Canon.Glued.Curvature

/-!
# One orbit inside the space of all literal contractions

Each signed invariant function on a single diagram extends by zero to
a functional satisfying all four literal curvature relations. No atlas file
or coverage assumption on other diagrams is required.
-/

namespace Canon.Glued

open Lean.Grind QuarticCheck Matching Quartic.Compact
open Quartic.Ordinary (point contraction)

variable {n : Nat} {M N : Matching n} {t : Move n} {ts : Terms}

private theorem representatives (N : Matching n) :
    ∃ (k : Nat) (D : Fin k → Matching n), (∃ i, D i = N) ∧
      ∀ M, ∃ i, Same (D i) M ∧ ∀ j, Same (D j) M → j = i := by
  classical
  let pick (P : Matching n → Prop) (h : ∃ M, P M) := if P N then N else Classical.choose h
  let rep (M : Matching n) := pick (Same M) ⟨M, Same.refl M⟩
  have reaches (M : Matching n) : Same M (rep M) := by
    unfold rep pick
    split
    · assumption
    · exact Classical.choose_spec _
  have agrees {M K : Matching n} (e : Same M K) : rep M = rep K := by
    have eq : Same M = Same K := funext fun _ => propext
      ⟨fun h => Same.trans e.symm h, fun h => Same.trans e h⟩
    unfold rep
    congr 1
  obtain ⟨xs, _, _, ⟨index⟩⟩ := Size.sub (QuarticCheck.matching_size n) fun M => rep M = M
  let D (i : Fin xs.length) := (index.inv i).val
  have atRep (M : Matching n) (h : rep M = M) : D (index ⟨M,h⟩) = M :=
    congrArg Subtype.val (index.left _)
  have fixed (M : Matching n) : rep (rep M) = rep M := (agrees (reaches M)).symm
  have self : rep N = N := by unfold rep pick; exact ite_eq_left (Same.refl _)
  refine ⟨_, D, ⟨_, atRep _ self⟩, fun M => ?_⟩
  let i := index ⟨rep M, fixed M⟩
  have hi : D i = rep M := atRep _ (fixed M)
  refine ⟨i, by rw [hi]; exact (reaches _).symm, fun j e => ?_⟩
  have hj : D j = rep M := (index.inv j).property.symm.trans (agrees e)
  exact index.symm.inj (Subtype.ext (hj.trans hi.symm))

theorem extend_literal {f : Choice n → Rat} (hf : Riemann N f) :
    ∃ F, Curved F ∧ along F N = f ∧ ∀ M, ¬ Same N M → F M = 0 := by
  classical
  obtain ⟨k, D, ⟨i, hi⟩, unique⟩ := representatives N
  let row (j : Fin k) := if j = i then f else fun _ => 0
  have good (j) : Riemann (D j) (row j) := by
    unfold row
    split
    · rename_i e
      rw [e, hi]
      exact hf
    · exact (riemann_subspace _).zero
  refine ⟨glue unique row, glue_curved unique good, ?_, ?_⟩
  · rw [← hi, glue_along unique good, show row i = f by simp [row]]
  · intro M outside
    obtain ⟨j, ⟨g, hg⟩, _⟩ := unique M
    have ne : j ≠ i := fun e => outside ⟨g, by rwa [e, hi] at hg⟩
    rw [glue_eq unique good hg, show row j = fun _ => 0 by simp [row, ne], flip_zero]

/-- Every equation or inequation on the local space has the same meaning
when tested against the four defining relations on actual mate words. -/
theorem literal_iff (path : Maps t M N) :
    Reduction N t ts ↔ ∀ F, Curved F →
      F M = lsum ts fun z => z.2 * F (contraction N z.1) := by
  refine ⟨fun h => h.literal path, fun eq f hf => ?_⟩
  obtain ⟨F, good, restrict, _⟩ := extend_literal hf
  have e : F M = value ts (along F N) := eq F good
  rw [good.transport path.inv, parity_inv, show t.inv.inv = t from Move.ext fun _ => rfl, restrict] at e
  exact e

/-- Assign arbitrary values to the reported single contractions, extending
them by zero off this diagram. -/
theorem literal_free (basis : Quartic.Ordinary.Basis N (ts.map Prod.fst))
    (q : Fin ts.length → Rat) :
    ∃ F, Curved F ∧ (∀ i : Fin ts.length, F (contraction N ts[i].1) = q i) ∧
      ∀ M, ¬ Same N M → F M = 0 := by
  obtain ⟨f, hf, vals, _⟩ := basis_indexed basis q
  obtain ⟨F, good, eq, zero⟩ := extend_literal hf
  exact ⟨F, good, fun i => (congrFun eq _).trans (vals i), zero⟩

/-- Any two equivalent raw mate words admit expansions on the same row.
In particular the entire orbit is covered even when only one input is
replayed. -/
theorem literal_basis (basis : Quartic.Ordinary.Basis N (ts.map Prod.fst)) (same : Same M N) :
    ∃ a : Fin ts.length → Rat,
      (∀ F, Curved F → F M =
        lsum (List.finRange ts.length) fun i => a i * F (contraction N ts[i].1)) ∧
      ∀ b : Fin ts.length → Rat, (∀ F, Curved F → F M =
        lsum (List.finRange ts.length) fun i => b i * F (contraction N ts[i].1)) → b = a := by
  obtain ⟨t, path⟩ := same
  let eval := fun f : Choice n → Rat => flip (parity t) (f (t.carry fun _ => 0))
  have lin : Linear eval :=
    ⟨fun _ _ => flip_add _ _ _, fun _ _ => (mul_flip _ _ _).symm⟩
  obtain ⟨a, read, only⟩ := (basis_indexed basis).expand (riemann_subspace N)
    (fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩) (List.nodup_finRange _) List.mem_finRange lin
  have atN (F : Matching n → Rat) (hf : Curved F) : F M = eval (along F N) := by
    rw [hf.transport path.inv, parity_inv, show t.inv.inv = t from Move.ext fun _ => rfl]
  refine ⟨a, fun F hf => (atN F hf).trans (read _ (hf.riemann N)), fun b hb => only b ?_⟩
  intro f hf
  obtain ⟨F, good, eq, _⟩ := extend_literal hf
  rw [← eq, ← atN F good]
  exact hb _ good

end Canon.Glued
