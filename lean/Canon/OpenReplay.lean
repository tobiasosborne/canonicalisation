import Canon.OpenPolynomial
import Canon.CompactCoset

/-!
# Replay of a list of marked gluing classes

The caller supplies the colours, the number of joined pairs and both
groups. The untrusted list supplies only matching tables and compact
coset certificates. Derive every word action from the same caller input.
-/

namespace Canon.Open.Replay

open Embedding CosetCheck
open Schreier (Generated InOrbit)

structure Interface (l r h d : Nat) where
  left : Fin l → Nat
  right : Fin r → Nat
  pairs : Nat
  numbering : Perm (l+r)
  first : List (SignedPerm l h)
  second : List (SignedPerm r d)

abbrev Proposal (l r h d : Nat) :=
  Matching l r × CompactCoset.Proof (l+r) (l+r+1+h+d)

abbrev Result (l r h d : Nat) := Entry (Matching l r) (l+r) (l+r+1+h+d)

variable {l r h d : Nat} (p : Interface l r h d)

def action (f : Matching l r) :=
  problem (gluing p.numbering h d)
    (pairGenerators (group l h) (group r d) p.first p.second)
    (gluingWord p.numbering h d f)

def allowed (f : Matching l r) : Bool :=
  decide (∀ i j, f.right i = some j → p.left i = p.right j) &&
    decide ((List.ofFn f.right).countP Option.isSome = p.pairs)

def preserves (a : Fin l → Nat) (s : SignedPerm l h) :=
  decide (∀ i, a (s.position.push i) = a i)

private theorem preserves_ok {a : Fin l → Nat} {s : SignedPerm l h}
    (ok : preserves a s = true) : Preserves a s := by
  unfold Preserves
  exact of_decide_eq_true ok

private def replay : List (Proposal l r h d) → Option (List (Result l r h d))
  | [] => some []
  | (f, q) :: rest =>
    if allowed p f then
      (CompactCoset.check (action p f) q).bind fun counts =>
        (replay rest).map fun tail => ⟨f, q.claim, counts⟩ :: tail
    else none

def total := typedFast p.left p.right p.pairs

theorem total_eq : total p = typedCount p.left p.right p.pairs := typedFast_eq _ _ _

def check (xs : List (Proposal l r h d)) : Option (List (Result l r h d)) :=
  if p.first.all (preserves p.left) && p.second.all (preserves p.right) then
    (replay p xs).bind fun reps =>
      if reps.Pairwise (fun x y => x.claim.image ≠ y.claim.image) ∧
        (reps.map fun x => x.counts.orbit).sum = total p then some reps else none
  else none

def Related (x y : Matching l r) : Prop :=
  ∃ g, Both (Generated (group l h) p.first) (Generated (group r d) p.second) g ∧
    (Matching.action h d).act x g = y

structure Verified (reps : List (Result l r h d)) : Prop where
  inside : ∀ x ∈ reps, x.object.Typed p.left p.right p.pairs
  certificates : ∀ x ∈ reps, CosetCheck.Verified (action p x.object) x.claim x.counts
  mass : (reps.map fun x => x.counts.orbit).sum = total p
  separate : reps.Pairwise fun x y => ¬Related p x.object y.object
  cover : ∀ f, f.Typed p.left p.right p.pairs → ∃ x ∈ reps, Related p x.object f

variable {p} {xs : List (Proposal l r h d)} {reps : List (Result l r h d)}

private theorem replay_ok (pass : replay p xs = some reps) :
    ∀ x ∈ reps, x.object.Typed p.left p.right p.pairs ∧
      CosetCheck.Verified (action p x.object) x.claim x.counts := by
  induction xs generalizing reps with
  | nil => cases pass; simp
  | cons x xs ih =>
    obtain ⟨f, q⟩ := x
    rw [replay] at pass
    split at pass <;> try contradiction
    rename_i ok
    obtain ⟨a, cert, rest⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨ys, more, rfl⟩ := Option.map_eq_some_iff.mp rest
    simp only [allowed, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact List.forall_mem_cons.mpr ⟨⟨ok, CompactCoset.check_verified cert⟩, ih more⟩

theorem check_verified (pass : check p xs = some reps) : Verified p reps := by
  unfold check at pass
  split at pass <;> try contradiction
  rename_i good
  obtain ⟨ys, replayed, pass⟩ := Option.bind_eq_some_iff.mp pass
  split at pass <;> try contradiction
  rename_i result
  cases pass
  have inside := fun x hx => (replay_ok replayed x hx).1
  have cert := fun x hx => (replay_ok replayed x hx).2
  obtain ⟨diff, mass⟩ := result
  obtain ⟨first, second⟩ := Bool.and_eq_true_iff.mp good
  refine ⟨inside, cert, mass, diff.imp_of_mem ?_, fun _ =>
    typed_gluings_exhaust (ν := p.numbering)
      (fun _ hs => preserves_ok (List.all_eq_true.mp first _ hs))
      (fun _ hs => preserves_ok (List.all_eq_true.mp second _ hs))
      inside cert diff (mass.trans (total_eq p))⟩
  rintro x y hx hy ne ⟨g, hg, eq⟩
  apply ne
  apply (same_image_iff (φ := gluing p.numbering h d)
    (S := pairGenerators (group l h) (group r d) p.first p.second)
    (x := gluingWord p.numbering h d x.object) (y := gluingWord p.numbering h d y.object)
    (cert x hx) (cert y hy)).mpr
  refine ⟨g, (pair_generated p.first p.second).symm ▸ hg, ?_⟩
  change (validWordAction _ _).act (Matching.word p.numbering h d x.object)
    ((gluing p.numbering h d).map g) = Matching.word p.numbering h d y.object
  rw [← word_moves, eq]

end Canon.Open.Replay
