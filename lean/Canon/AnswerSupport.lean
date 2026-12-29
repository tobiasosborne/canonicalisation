import Canon.AnswerReplay

/-!
# Chain support and motion outside it

A chain may discard points fixed by every allowed generator. A candidate
permutation must independently fix those points for a projected membership
test to be sound. The action on words keeps its original domains.
-/

namespace Canon.Answer.Support

open Composition Chain Embedding
open Schreier (Generated)

variable {G P : Type} {K : Group G} {B : RightAction K P} {keep : P → Bool}
  {g h : G} {S : List G}

def Outside (B : RightAction K P) (keep : P → Bool) (g : G) : Prop :=
  ∀ p, keep p = false → B.act p g = p

theorem subgroup (B : RightAction K P) (keep : P → Bool) :
    IsSubgroup K (Outside B keep) := by
  refine ⟨fun p _ => B.act_one p, ?_, ?_⟩
  · intro g h fixed still p drop
    rw [← B.act_mul, fixed p drop, still p drop]
  · intro g fixed p drop
    calc
      _ = B.act (B.act p g) (K.inv g) := congrArg (B.act · (K.inv g)) (fixed p drop).symm
      _ = p := by rw [B.act_mul, K.mul_inv, B.act_one]

theorem outside (all : ∀ s ∈ S, Outside B keep s) (hg : Generated K S g) :
    Outside B keep g :=
  Coset.generated_le (subgroup B keep) all hg

/-- The active points are invariant, so products can be computed without
ever passing through a discarded point. -/
theorem invariant (fixed : Outside B keep g) {p : P} (live : keep p = true) :
    keep (B.act p g) = true := by
  cases dropped : keep (B.act p g) with
  | true => rfl
  | false =>
    exfalso
    have inv := (subgroup B keep).inv fixed _ dropped
    rw [B.act_mul, K.mul_inv, B.act_one] at inv
    exact Bool.false_ne_true (dropped.symm.trans ((congrArg keep inv.symm).trans live))

def view (B : RightAction K P) (keep : P → Bool) (g : G) (p : {p // keep p = true}) : P :=
  B.act p.val g

theorem view_mul (fixed : Outside B keep g) (h : G) (p : {p // keep p = true}) :
    view B keep (K.mul g h) p =
      view B keep h ⟨view B keep g p, invariant fixed p.property⟩ :=
  (B.act_mul _ _ _).symm

theorem injective
    (faithful : ∀ {g h}, (∀ p, B.act p g = B.act p h) → g = h)
    (left : Outside B keep g) (right : Outside B keep h)
    (eq : view B keep g = view B keep h) : g = h := by
  apply faithful
  intro p
  cases live : keep p with
  | false => rw [left p live, right p live]
  | true => exact congrFun eq ⟨p, live⟩

def Projected (B : RightAction K P) (keep : P → Bool) (S : List G)
    (v : {p // keep p = true} → P) : Prop :=
  ∃ h, Generated K S h ∧ view B keep h = v

/-- Checking just the projected action would allow an outsider acting on
two omitted points. The additional test is both necessary and sufficient. -/
theorem membership_iff
    (faithful : ∀ {g h}, (∀ p, B.act p g = B.act p h) → g = h)
    (all : ∀ s ∈ S, Outside B keep s) :
    Generated K S g ↔ Outside B keep g ∧ Projected B keep S (view B keep g) := by
  constructor
  · exact fun hg => ⟨outside all hg, g, hg, rfl⟩
  · rintro ⟨fixed, h, hh, eq⟩
    exact injective faithful (outside all hh) fixed eq ▸ hh

theorem projected_order {n : Nat}
    (faithful : ∀ {g h}, (∀ p, B.act p g = B.act p h) → g = h)
    (all : ∀ s ∈ S, Outside B keep s)
    (size : HasOrder (Generated K S) n) :
    HasOrder (Projected B keep S) n := by
  obtain ⟨gs, nd, mem, rfl⟩ := size
  refine ⟨gs.map (view B keep), ?_, ?_, List.length_map _⟩
  · apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    apply List.pairwise_iff_getElem.mp nd i j hi hj lt
    exact injective faithful (outside all ((mem _).mp (List.getElem_mem hi)))
      (outside all ((mem _).mp (List.getElem_mem hj))) eq
  · intro v
    simp only [Projected, List.mem_map, mem]

/-! ## A smaller executable base for signed permutations -/

variable {n m : Nat}

def active (S : List (SignedPerm n m)) (p : Point n m) : Bool :=
  match p with
  | .sign _ => true
  | _ => S.any (fun s => decide ((pointAction n m).act p s ≠ p))

/-- It is safe to find the support by scanning the supplied position
pullback, even though membership uses its inverse. -/
theorem position_active_iff (S : List (SignedPerm n m)) (p : Fin n) :
    active S (.position p) = true ↔ ∃ s ∈ S, s.position.pull p ≠ p := by
  have fixed (a : Perm n) : a.push p = p ↔ a.pull p = p := by
    constructor
    · exact fun h => (congrArg a.pull h.symm).trans (a.pull_push p)
    · exact fun h => (congrArg a.push h.symm).trans (a.push_pull p)
  simp only [active, List.any_eq_true, decide_eq_true_eq, pointAction,
    Point.position.injEq, ne_eq, fixed]

theorem fixes_outside (S : List (SignedPerm n m)) :
    ∀ s ∈ S, Outside (pointAction n m) (active S) s := by
  intro s hs p drop
  have still (h : (S.any (fun s => decide ((pointAction n m).act p s ≠ p))) = false) :
      (pointAction n m).act p s = p := by
    exact Decidable.byContradiction fun ne =>
      Bool.false_ne_true (h.symm.trans (List.any_eq_true.mpr ⟨s, hs, decide_eq_true ne⟩))
  cases p with
  | sign _ => contradiction
  | position _ | label _ => exact still drop

def base (S : List (SignedPerm n m)) := (points n m).filter (active S)

def build (S : List (SignedPerm n m)) : Option (CosetCheck.Levels n m) :=
  BuildChain.build (pointAction n m) (points n m).length (base S) S

theorem build_complete (S : List (SignedPerm n m)) : ∃ ls, build S = some ls := by
  apply BuildChain.build_complete mem_points (Nat.le_refl _)
  intro g hg fixed
  apply fixes_points
  intro p hp
  cases live : active S p with
  | false => exact outside (fixes_outside S) hg p live
  | true => exact fixed p (List.mem_filter.mpr ⟨hp, live⟩)

/-- The resulting sifts test the full maps, including omitted coordinates. -/
theorem build_exact {S : List (SignedPerm n m)} {ls : CosetCheck.Levels n m}
    (done : build S = some ls) :
    (∀ g, sift (pointAction n m) ls g = true ↔ Generated (group n m) S g) ∧
    HasOrder (Generated (group n m) S) (order ls) ∧
    HasOrder (Projected (pointAction n m) (active S) S) (order ls) := by
  obtain ⟨sift, size⟩ := BuildChain.build_exact done
  exact ⟨sift, size, projected_order faithful (fixes_outside S) size⟩

/-- Only exactly equal input lists may take the cheap reuse branch here. -/
def chains (S U : List (SignedPerm n m)) :
    Option (CosetCheck.Levels n m × CosetCheck.Levels n m) := do
  let ls ← build S
  if S = U then return (ls, ls)
  return (ls, ← build U)

theorem chains_valid (S U : List (SignedPerm n m)) :
    ∃ ls fs, chains S U = some (ls, fs) ∧
      Valid (pointAction n m) (Generated (group n m) S) ls ∧
      Valid (pointAction n m) (Generated (group n m) U) fs := by
  obtain ⟨ls, groupOK⟩ := build_complete S
  by_cases same : S = U
  · subst U
    exact ⟨ls, ls, by simp [chains, groupOK], BuildChain.build_valid groupOK,
      BuildChain.build_valid groupOK⟩
  · obtain ⟨fs, fixOK⟩ := build_complete U
    exact ⟨ls, fs, by simp [chains, groupOK, same, fixOK], BuildChain.build_valid groupOK,
      BuildChain.build_valid fixOK⟩

end Canon.Answer.Support
