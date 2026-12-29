import Canon.CosetStates
import Canon.TensorAction

/-!
# Checked canonical forms for tensor monomials

The structural form is retained on cancellation. Equality of forms
detects unsigned transport. With a specified sign one must also compare
the two oriented answers. This holds even in the presence of odd loops.
-/

namespace Canon.Tensor

structure Result where
  sign : Sign
  counts : CosetCheck.Counts
  kinds : List Nat
  image : Word
  deriving Repr, DecidableEq

abbrev Proof (x : Term) := CompactCoset.Proof x.action.n x.action.m

def result (x : Term) (q : Proof x) (a : CosetCheck.Counts) : Result :=
  ⟨q.claim.sign.twistBy x.parity, a, x.frame.kinds, q.claim.image.val⟩

def check (x : Term) (q : Proof x) : Option Result :=
  if validate x then (CompactCoset.check x.action q).map (result x q) else none

/-- The semantics uses a fixed frame and counts both initial and final
graded shuffles. The sign of reversing a shuffle equals its forward sign. -/
def Transport (x y : Term) (b : Bool) : Prop :=
  y.frame = x.frame ∧ x.reaches (twist b y.start)

structure Verified (x : Term) (q : Proof x) (a : Result) : Prop where
  typed : Valid x
  sorted : x.ordered.Pairwise (before x.ctx)
  path : SortPath x.ctx x.factors x.ordered x.parity
  group : CosetCheck.Verified x.action q.claim a.counts
  output : a = result x q a.counts
  answer : Canonical x.frame.steps x.start a.image a.sign

variable {x y : Term} {q : Proof x} {r : Proof y} {a c : Result}

theorem check_verified (ok : check x q = some a) : Verified x q a := by
  unfold check at ok
  split at ok
  · rename_i h
    obtain ⟨u,pass,rfl⟩ := Option.map_eq_some_iff.mp ok
    have v := CompactCoset.check_verified pass
    refine ⟨validate_iff.mp h, layout_sorted _ _, layout_path _ _, v, rfl, ?_⟩
    change Canonical x.frame.steps x.start q.claim.image.val (q.claim.sign.twistBy x.parity)
    refine ⟨fun s hs => v.answer.1 (twist x.parity s) ((reaches_iff v.valid).mp hs), fun b => ?_⟩
    change x.reaches (q.claim.image.val,b) ↔ _
    rw [reaches_iff v.valid, twist, v.answer.2]
    cases q.claim.sign <;> cases b <;> cases x.parity <;> rfl
  · contradiction

theorem Verified.sign (v : Verified x q a) :
    a.sign = q.claim.sign.twistBy x.parity := congrArg Result.sign v.output

theorem Verified.image (v : Verified x q a) :
    a.image = q.claim.image.val := congrArg Result.image v.output

theorem Verified.frame (v : Verified x q a) :
    a.kinds = x.frame.kinds := congrArg Result.kinds v.output

theorem Verified.zero (v : Verified x q a) : a.sign = .zero ↔ q.claim.sign = .zero := by
  rw [v.sign]
  cases q.claim.sign <;> cases x.parity <;> simp [Sign.twistBy]

theorem Verified.zero_iff (v : Verified x q a) :
    a.sign = .zero ↔ Transport x x true := by
  obtain ⟨d,h⟩ := verify_exists x.action v.group.valid
  have u := verify_iff.mp h
  rw [Transport, and_iff_right rfl, reaches_iff v.group.valid, v.zero, (v.group.agree u).2,
    u.zero_iff]
  simp [twist, Term.start, Term.action]

private theorem transported (v : Verified x q a) (w : Verified y r c) (same : y.frame = x.frame)
    {b : Bool} (h : Reach x.action.steps x.action.root (y.word,b)) :
    a.image = c.image ∧ c.sign = (q.claim.sign.twistBy b).twistBy y.parity := by
  obtain ⟨d,hd⟩ := verify_exists x.action v.group.valid
  have u := verify_iff.mp hd
  have steps : y.action.steps = x.action.steps := congrArg (List.map Generator.step)
    (congrArg Frame.generators same)
  have ans := w.group.answer
  rw [steps] at ans
  have both := (u.reroot h).unique ans
  rw [v.image, w.image, w.sign, (v.group.agree u).1, (v.group.agree u).2, both.1, both.2]
  exact ⟨rfl,rfl⟩

/-- Equivalence, including signs, between two independently checked
monomials. Both choices of b work exactly in the cancelling case. -/
theorem Verified.transport_iff (v : Verified x q a) (w : Verified y r c)
    (ctx : y.ctx = x.ctx) (b : Bool) :
    Transport x y b ↔ a.kinds = c.kinds ∧ a.image = c.image ∧ c.sign = a.sign.twistBy b := by
  have frames : y.frame = x.frame ↔ a.kinds = c.kinds := by
    rw [v.frame,w.frame]
    exact ⟨fun eq => congrArg Frame.kinds eq.symm, fun eq => by
      change Frame.mk y.ctx y.frame.kinds = Frame.mk x.ctx x.frame.kinds
      rw [ctx,eq]⟩
  rw [Transport, ← frames, reaches_iff v.group.valid]
  refine and_congr_right (fun same => ?_)
  change Reach x.action.steps x.action.root (y.word, (y.parity ^^ b) ^^ x.parity) ↔ _
  constructor
  · intro h
    obtain ⟨im,sg⟩ := transported v w same h
    refine ⟨im, ?_⟩
    rw [sg,v.sign]
    cases q.claim.sign <;> cases x.parity <;> cases y.parity <;> cases b <;> rfl
  · rintro ⟨im,sg⟩
    obtain ⟨d,hd⟩ := verify_exists x.action v.group.valid
    obtain ⟨e,he⟩ := verify_exists y.action w.group.valid
    have u := verify_iff.mp hd
    have t := verify_iff.mp he
    rw [v.image, w.image, (v.group.agree u).1, (w.group.agree t).1] at im
    have mem : ∃ z, Reach x.action.steps x.action.root (y.word,z) :=
      (u.same_image_iff t (congrArg Frame.generators same)).mp im
    obtain ⟨z,hz⟩ := mem
    by_cases zero : q.claim.sign = .zero
    · exact (v.group.both_iff ⟨z,hz⟩).mpr zero _
    · have eq := (transported v w same hz).2.symm.trans sg
      rw [v.sign] at eq
      have unique : z = ((y.parity ^^ b) ^^ x.parity) := by
        revert eq zero
        cases q.claim.sign <;> cases z <;> cases x.parity <;> cases y.parity <;> cases b <;>
          simp [Sign.twistBy]
      exact unique ▸ hz

end Canon.Tensor
