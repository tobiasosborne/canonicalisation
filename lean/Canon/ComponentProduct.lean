import Canon.SharedSign

/-!
# Products of heterogeneous signed symmetry groups

Each factor can be repeated independently or with exchanges. A visible
move records all the local permutations and just one sign for the total
product. Formula trees and flags are executable. Groups live in the proof.
-/

namespace Canon.Component
open Composition Chain Open SignedImage

/-- Only the mathematical interpretation evaluates factorials. -/
inductive Formula where
  | num (k : Nat)
  | mul (x y : Formula)
  | pow (x : Formula) (n : Nat) (exchange : Bool)
  deriving Repr, DecidableEq

def Formula.value : Formula → Nat
  | .num k => k
  | .mul x y => x.value * y.value
  | .pow x n b => x.value ^ n * (if b then CycleSymmetry.factorial n else 1)

structure Stats where
  visible : Formula
  bare : Bool
  odd : Bool
  deriving Repr, DecidableEq

def Stats.order (s : Stats) : Formula := .mul s.visible (.num (factor s.bare))

def Stats.unit : Stats := ⟨.num 1,false,false⟩

def Stats.product (s t : Stats) : Stats :=
  ⟨.mul s.visible t.visible, s.bare || t.bare, s.odd || t.odd⟩

def Stats.repeat (s : Stats) (n : Nat) (e : Option Bool) : Stats :=
  ⟨.pow s.visible n e.isSome, decide (0 < n) && s.bare,
    (decide (0 < n) && s.odd) || (decide (1 < n) && e.getD false)⟩

/-- Form products with arbitrary degrees in their factors. -/
structure Model where
  T : Type
  group : Group T
  project : Hom group group
  neg : T → Bool
  members : T → Prop

private def trivialGroup : Group Unit where
  one := ()
  mul _ _ := ()
  inv _ := ()
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul _ := rfl
  mul_inv _ := rfl

def Model.unit : Model :=
  ⟨Unit,trivialGroup,⟨id,fun _ _ => rfl⟩,fun _ => false,fun _ => True⟩

def Model.product (a b : Model) : Model :=
  ⟨a.T × b.T, pair a.group b.group, a.project.both b.project, fun x => a.neg x.1 ^^ b.neg x.2,
    Both a.members b.members⟩

def Model.direct (a : Model) : Nat → Model
  | 0 => .unit
  | n+1 => a.product (direct a n)

def Model.repeat (a : Model) (n : Nat) : Option Bool → Model
  | none => a.direct n
  | some e => ⟨Wreath.Move a.T n, Wreath.group a.group n, visible a.project n,
      Wreath.sign a.neg e, Wreath.Copies a.members n⟩

def Model.moves (a : Model) := Image a.project a.neg a.members

structure Exact (a : Model) (s : Stats) : Prop where
  summary : Summary a.project a.neg a.members s.visible.value s.bare
  odd : (∃ g, a.members g ∧ a.neg g = true) ↔ s.odd = true

namespace Exact

variable {a b : Model} {s t : Stats}

theorem order (h : Exact a s) : HasOrder a.moves s.order.value := h.summary.order

theorem odd_iff (h : Exact a s) : (∃ x, a.moves (x,true)) ↔ s.odd = true := by
  rw [← h.odd]
  exact ⟨by rintro ⟨_,g,hg,_,neg⟩; exact ⟨g,hg,neg⟩,
    by rintro ⟨g,hg,neg⟩; exact ⟨_,g,hg,rfl,neg⟩⟩

theorem unit : Exact Model.unit Stats.unit := by
  refine ⟨⟨⟨trivial,fun _ _ => trivial,fun _ => trivial⟩,fun _ _ => rfl,
    ⟨[()],by exact (show List.Nodup [()] by simp),fun x => ?_,rfl⟩,?_⟩,?_⟩
  · exact iff_of_true (by cases x; exact .head _) ⟨(),trivial,rfl⟩
  · exact ⟨fun ⟨_,_,h⟩ => h,fun h => False.elim (Bool.false_ne_true h)⟩
  · exact ⟨fun ⟨_,_,h⟩ => h,fun h => False.elim (Bool.false_ne_true h)⟩

theorem product (h : Exact a s) (k : Exact b t) :
    Exact (a.product b) (s.product t) := by
  refine ⟨h.summary.product k.summary,?_⟩
  change (∃ g : a.T × b.T, (a.members g.1 ∧ b.members g.2) ∧ (a.neg g.1 ^^ b.neg g.2) = true) ↔
    (s.odd || t.odd) = true
  rw [Bool.or_eq_true, ← h.odd, ← k.odd]
  have neutral {m : Model} {u : Stats} (v : Exact m u) : m.neg m.group.one = false := by
    rw [← m.group.one_mul m.group.one,v.summary.mul,Bool.xor_self]
  constructor
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,neg⟩
    by_cases e : a.neg x = true
    · exact .inl ⟨x,hx,e⟩
    · exact .inr ⟨y,hy,by simpa [e] using neg⟩
  · rintro (⟨x,hx,odd⟩|⟨y,hy,odd⟩)
    · exact ⟨(x,b.group.one),⟨hx,k.summary.subgroup.one⟩,by simp [odd,neutral k]⟩
    · exact ⟨(a.group.one,y),⟨h.summary.subgroup.one,hy⟩,by simp [odd,neutral h]⟩

private theorem congrStats (h : Exact a s) (size : s.visible.value = t.visible.value)
    (bare : s.bare = t.bare) (odd : s.odd = t.odd) : Exact a t := by
  refine ⟨?_,?_⟩
  · rw [← size,← bare]
    exact h.summary
  · rw [← odd]
    exact h.odd

theorem copies (h : Exact a s) (n : Nat) (e : Option Bool) :
    Exact (a.repeat n e) (s.repeat n e) := by
  cases e with
  | some e =>
    refine ⟨h.summary.power n e,?_⟩
    exact (Wreath.odd_iff h.summary.subgroup h.summary.mul e n).trans (by
      simp only [Stats.repeat,Option.getD_some,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,h.odd])
  | none =>
    change Exact (a.direct n) _
    induction n with
    | zero =>
      exact unit.congrStats (by simp [Stats.unit,Stats.repeat,Formula.value]) rfl rfl
    | succ n ih =>
      apply (h.product ih).congrStats
      · simp [Stats.product,Stats.repeat,Formula.value,Nat.pow_succ,Nat.mul_comm]
      · simp [Stats.product,Stats.repeat]
      · simp [Stats.product,Stats.repeat]

end Exact
end Canon.Component
