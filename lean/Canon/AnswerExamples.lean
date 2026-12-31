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

/-- One antisymmetric swap takes the caller's word to the least word. -/
def flipped (x : Word) : Problem := ⟨2, 2, x, [⟨true, [1, 0], [0, 1]⟩]⟩

def flip : SignedPerm 2 2 := ⟨swap, Perm.one 2, true⟩

def flipClaim : WordProposal 2 2 :=
  ⟨⟨[0, 1], by simp [ValidWord]⟩, .negative, flip, [], 1⟩

private theorem flipped_valid {x : Word} (hx : validInput 2 2 x [] = true) :
    (flipped x).Valid := by
  refine ⟨(validInput_iff.mp hx).1, fun g hg => ?_⟩
  rw [List.mem_singleton.mp hg]
  exact (by decide +kernel : [1, 0].Perm (List.range 2) ∧ [0, 1].Perm (List.range 2))

/-- What `check` computes once the action has been validated. The kernel does
not unfold the sort in that validation. -/
private def core {p : Problem} (hp : p.Valid) (q : WordProposal p.n p.m) (r : Request) : Verdict :=
  match Support.chains (encodeAll hp.2) q.fixers with
  | some (ls, fs) => replay (pointAction p.n p.m) (validWordAction p.n p.m) SignedPerm.negative
      (CosetCheck.input hp) (encodeAll hp.2) q ls fs r
  | none => .rejected

private theorem check_core {p : Problem} (hp : p.Valid) (q : WordProposal p.n p.m) (r : Request) :
    check p q r = core hp q r := by
  simp only [check, dite_eq_left (validInput_iff.mpr hp)]
  rfl

/-- Each mutation keeps the rest of an accepted claim. In order, the budget
is one image short, the input is another word of the same size, a map outside
the group reaches the same image, and an allowed map moves the input. -/
theorem flipped_boundary :
    check (flipped [1, 0]) flipClaim (.complete 2) = .accepted ∧
    check (flipped [1, 0]) flipClaim (.complete 1) = .inconclusive ∧
    check (flipped [0, 1]) flipClaim .witnesses = .rejected ∧
    check (flipped [1, 0]) { flipClaim with
      sign := .positive, transporter := { flip with negative := false } } .witnesses = .rejected ∧
    check (flipped [1, 0]) { flipClaim with
      sign := .zero, fixers := [flip], order := 2 } .witnesses = .rejected := by
  exact ⟨(check_core (flipped_valid (by decide)) _ _).trans (by decide +kernel),
    (check_core (flipped_valid (by decide)) _ _).trans (by decide +kernel),
    (check_core (flipped_valid (by decide)) _ _).trans (by decide +kernel),
    (check_core (flipped_valid (by decide)) _ _).trans (by decide +kernel),
    (check_core (flipped_valid (by decide)) _ _).trans (by decide +kernel)⟩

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
