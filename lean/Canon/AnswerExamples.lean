import Canon.AnswerBoundary
import Canon.AnswerStrategy

/-! Small checks of the public evidence boundary by kernel reduction. -/

namespace Canon.Answer.Examples

open Embedding

/-- The nontrivial element acts only on the two sign points. -/
def hidden : Problem := ⟨0, 0, [], [⟨true, [], []⟩]⟩

def odd : SignedPerm 0 0 := ⟨Perm.one 0, Perm.one 0, true⟩

def partialClaim : WordProposal 0 0 :=
  ⟨⟨[], by simp [ValidWord]⟩, .positive, (group 0 0).one, [], 1⟩

def fullClaim : WordProposal 0 0 := { partialClaim with sign := .zero, fixers := [odd], order := 2 }

/-- A real subgroup of order one can miss cancellation. The two sign points
do not cost a second unsigned image. -/
theorem hidden_boundary :
    check hidden partialClaim .witnesses = .accepted ∧
    check hidden partialClaim (.complete 1) = .rejected ∧
    check hidden fullClaim (.complete 0) = .inconclusive ∧
    check hidden fullClaim (.complete 1) = .accepted ∧
    check hidden { fullClaim with order := 1 } .witnesses = .rejected ∧
    check hidden { fullClaim with sign := .negative } .witnesses = .rejected := by
  decide +kernel

/-- Removing the generator invalidates the previously accepted odd map. -/
theorem changed_action :
    check {hidden with generators := []} fullClaim .witnesses = .rejected := by
  decide +kernel

private def swap : Perm 2 := Perm.ofTable (xs := [1, 0]) (by decide +kernel)

private def unusedCycle : Perm 5 := Perm.ofTable (xs := [0, 1, 3, 4, 2]) (by decide +kernel)

def coupled : SignedPerm 2 5 := ⟨swap, unusedCycle, true⟩

def input : CosetBound.Words 2 5 := ⟨[1, 0], by simp [ValidWord]⟩

/-- A two-cycle on the object need not come from an involution. -/
theorem check_the_square :
    (validWordAction 2 5).act ((validWordAction 2 5).act input coupled) coupled = input ∧
    choose (validWordAction 2 5) input [coupled] = .cosets ∧
    choose (validWordAction 2 5) input [⟨swap, Perm.one 5, true⟩] =
      .involution ⟨swap, Perm.one 5, true⟩ := by
  decide +kernel

end Canon.Answer.Examples
