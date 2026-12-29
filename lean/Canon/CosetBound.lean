import Canon.Embedding
import Canon.Coset
import Canon.Search

/-!
# The independent position and label orbit bound

A candidate may choose *different* subgroup elements for the two projections
and for different coordinates. This is a relaxation, even for diagonal groups.
The checker computes the minima from scratch, without a producer's orbit table.
-/

namespace Canon.CosetBound

open Composition Embedding Schreier

abbrev Words (n m : Nat) := {w : Word // ValidWord n m w}

variable {n m : Nat} {G : Type} {K : Group G}

def orbit (A : RightAction K (Fin n)) (D : List G) (x : Fin n) : List (Fin n) :=
  (search (steps A D) x n).getD []

theorem mem_orbit (A : RightAction K (Fin n)) (D : List G) (x y : Fin n) :
    y ∈ orbit A D x ↔ InOrbit A x D y := by
  unfold orbit
  cases h : search (steps A D) x n with
  | none =>
    obtain ⟨ys, nd, big, _⟩ := search_none_iff.mp h
    have le := nd.length_le_of_subset (show ys ⊆ List.finRange n from fun {_} _ =>
      List.mem_finRange _)
    rw [List.length_finRange] at le
    exact absurd le (Nat.not_le.mpr big)
  | some ys =>
    obtain ⟨_, _, checked⟩ := search_discovery h
    exact checked_orbit checked y

def positions (n m : Nat) : RightAction (group n m) (Fin n) where
  act i a := a.position.push i
  act_one _ := rfl
  act_mul _ _ _ := rfl

def labels (n m : Nat) : RightAction (group n m) (Fin m) where
  act i a := a.label.push i
  act_one _ := rfl
  act_mul _ _ _ := rfl

def candidates (D : List (SignedPerm n m)) (x : Words n m) (i : Fin n) : List (Fin m) :=
  (orbit (positions n m) D i).flatMap fun j =>
    orbit (labels n m) D (readWord x.property j)

variable {D : List (SignedPerm n m)} {x b : Words n m}

theorem mem_candidates (i : Fin n) (k : Fin m) :
    k ∈ candidates D x i ↔ ∃ p q, Generated (group n m) D p ∧ Generated (group n m) D q ∧
      q.label.push (readWord x.property (p.position.push i)) = k := by
  simp only [candidates, List.mem_flatMap, mem_orbit, InOrbit]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, q, hq, rfl⟩
    exact ⟨p, q, hp, hq, rfl⟩
  · rintro ⟨p, q, hp, hq, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, q, hq, rfl⟩

/-- Require the actual projected minimum, not just some admissible bound. -/
def check (D : List (SignedPerm n m)) (x b : Words n m) : Bool :=
  (List.finRange n).all fun i =>
    decide ((candidates D x i).min? = some (readWord b.property i))

theorem check_iff : check D x b = true ↔ ∀ i,
    readWord b.property i ∈ candidates D x i ∧
    ∀ k ∈ candidates D x i, readWord b.property i ≤ k := by
  simp only [check, List.all_eq_true, List.mem_finRange, forall_const, decide_eq_true_eq,
    List.min?_eq_some_iff]

private def minimumAt (D : List (SignedPerm n m)) (x : Words n m) (i : Fin n) : Fin m :=
  (candidates D x i).min?.getD (readWord x.property i)

def compute (D : List (SignedPerm n m)) (x : Words n m) : Words n m :=
  ⟨tabulate (minimumAt D x), tabulate_valid _⟩

theorem compute_checked (D : List (SignedPerm n m)) (x : Words n m) :
    check D x (compute D x) = true := by
  apply List.all_eq_true.mpr
  intro i _
  apply decide_eq_true
  have ne : candidates D x i ≠ [] :=
    List.ne_nil_of_mem ((mem_candidates i (readWord x.property i)).mpr
      ⟨_, _, .one, .one, rfl⟩)
  simp only [compute, read_tabulate, minimumAt, List.min?_eq_some_min ne, Option.getD_some]

private theorem lex_of_pointwise {u v : Fin n → Fin m} (le : ∀ i, u i ≤ v i) :
    tabulate u ≤ tabulate v := by
  induction n with
  | zero => simp [tabulate]
  | succ n ih =>
    unfold tabulate
    rw [List.ofFn_succ, List.ofFn_succ, List.cons_le_cons_iff]
    rcases Nat.lt_or_eq_of_le (le 0) with lt | eq
    · exact .inl lt
    · exact .inr ⟨eq, ih (u := fun i => u i.succ) (v := fun i => v i.succ)
        (fun i => le i.succ)⟩

theorem lower (ok : check D x b = true) {h : SignedPerm n m}
    (hh : Generated (group n m) D h) : b ≤ (validWordAction n m).act x h := by
  change b.val ≤ tabulate ((wordAction n m).act (readWord x.property) h)
  rw [← tabulate_read b.property]
  apply lex_of_pointwise
  intro i
  exact ((check_iff.mp ok) i).2 _ ((mem_candidates _ _).mpr
    ⟨(group n m).inv h, h, .inv hh, hh, rfl⟩)

theorem bound_valid {H : SignedPerm n m → Prop} {P : Type}
    {ls : List (Chain.Level (SignedPerm n m) P)} :
    Coset.BoundValid (validWordAction n m) H ls x check :=
  fun _ _ _ _ _ ok _ hh => lower ok hh

end Canon.CosetBound
