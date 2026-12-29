import Canon.Linear.Triangular

/-!
# One verified stage

Compose the new rules into the old ones. Recheck shape on the composed
table. Check just the new input equations, since the composition theorem
preserves vanishing of every earlier input. Extend the residue witness
using the designated original rows of this stage.
-/
namespace Canon.Linear
open Residues Std

structure Certified (n : Nat) (S : List Row) (T : Table) : Prop where
  bounded : ∀ r ∈ S, Bounded n r
  sorted : Sorted T
  exact : Exact n S T

variable {n : Nat} {T U : Table} {S D : List Row} {o : Order} {m : Int}

theorem Reduced.size (h : Reduced n T) : (pivots n T).length = T.size := by
  have same (i : Nat) : i ∈ T.keys ↔ i ∈ pivots n T := by
    rw [HashMap.mem_keys, HashMap.mem_iff_isSome_getElem?, Option.isSome_iff_ne_none]
    exact ⟨h.pivot, fun hi => (mem_pivots.mp hi).2⟩
  rw [← HashMap.length_keys]
  exact Nat.le_antisymm ((pivot_nodup n T).length_le_of_subset fun i => (same i).mpr)
    (HashMap.nodup_keys.length_le_of_subset fun i => (same i).mp)

theorem Certified.rank (h : Certified n S T) : QuarticCheck.HasDim (Span S) T.size :=
  h.exact.shape.size ▸ h.exact.rank h.bounded

theorem Certified.dimension (h : Certified n S T) :
    QuarticCheck.HasDim (Solutions n S) (n - T.size) := by
  have := rank_nullity n T
  rw [h.exact.shape.size] at this
  rw [show n - T.size = (free n T).length by omega]
  exact h.exact.nullity

/-- All rules are tested against the *same* table. -/
def shape (n : Nat) (T : Table) : Bool :=
  T.toList.all fun p => decide (p.1 < n) && ordered p.2 &&
    p.2.all fun t => decide (t.1 < p.1) && T[t.1]?.isNone

theorem shape_ok (ok : shape n T) : Reduced n T ∧ Sorted T := by
  have key (i : Nat) (r : Row) (e : T[i]? = some r) :=
    List.all_eq_true.mp ok (i, r) (HashMap.mem_toList_iff_getElem?_eq_some.mpr e)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Option.isNone_iff_eq_none] at key
  exact ⟨fun i r e => ⟨(key i r e).1.1, (key i r e).2⟩, fun i r e => (key i r e).1.2⟩

def disjoint (T U : Table) := U.toList.all fun p => T[p.1]?.isNone
def extend (T U : Table) : Table := T.map (fun _ r => normal U r) ∪ U

theorem lift_extend (ok : disjoint T U) (f : Values) :
    lift (extend T U) f = lift T (lift U f) := by
  funext i
  cases h : U[i]? with
  | none =>
    cases e : T[i]? with
    | none =>
      have a : (extend T U)[i]? = none := by simp [extend, HashMap.getElem?_union, h, e]
      rw [lift_free a, lift_free e, lift_free h]
    | some r =>
      have a : (extend T U)[i]? = some (normal U r) := by
        simp [extend, HashMap.getElem?_union, h, e]
      rw [lift_pivot a, lift_pivot e, eval_normal]
  | some r =>
    have e : T[i]? = none := Option.isNone_iff_eq_none.mp
      (List.all_eq_true.mp ok (i,r) (HashMap.mem_toList_iff_getElem?_eq_some.mpr h))
    have a : (extend T U)[i]? = some r := by simp [extend, HashMap.getElem?_union, h]
    rw [lift_pivot a, lift_free e, lift_pivot h]

def equations (n : Nat) (D : List Row) (T : Table) :=
  D.all fun r => ordered r && (r.all fun t => decide (t.1 < n)) && (normal T r).isEmpty

theorem equations_ok (ok : equations n D T) :
    (∀ r ∈ D, Bounded n r) ∧ (∀ f, Models D (lift T f)) := by
  simp only [equations, List.all_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.isEmpty_iff] at ok
  exact ⟨fun _ hr => (ok _ hr).1.2, fun _ _ hr => vanishes (ok _ hr).2 _⟩

abbrev Choice := Nat × Nat
abbrev Rule := Nat × Row

structure Stage where
  rules : List Rule
  selected : List Choice

structure State where
  table : Table
  basis : Echelon

structure Valid (n : Nat) (S : List Row) (o : Order) (m : Int) (a : State) : Prop where
  cert : Certified n S a.table
  stored : Stored S o m a.basis

def select (o : Order) (m : Int) (off : Nat) (rs : Array Row) :
    Echelon → List Choice → Option Echelon
  | a, [] => some a
  | a, (i,j) :: ps => do
    if i < off || o[j]? != some a.size then none else
    let r ← rs[i - off]?
    let b ← Residues.insert o m a r
    select o m off rs b ps

theorem selected {a b : Echelon} {off : Nat} {ps : List Choice} (h : Stored S o m a)
    (sub : D ⊆ S) (ok : select o m off D.toArray a ps = some b) :
    Stored S o m b := by
  induction ps generalizing a with
  | nil => rw [select] at ok; obtain rfl := Option.some.inj ok; exact h
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    rw [select] at ok
    split at ok
    · contradiction
    · obtain ⟨r, hr, more⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨a', step, tail⟩ := Option.bind_eq_some_iff.mp more
      rw [List.getElem?_toArray] at hr
      exact ih (inserted h (sub (List.mem_of_getElem? hr)) step).1 tail

def ascending : List Rule → Bool
  | [] => true
  | [_] => true
  | x :: y :: xs => decide (x.1 < y.1) && ascending (y :: xs)

def step (n : Nat) (o : Order) (m : Int) (off : Nat) (a : State) (D : List Row) (s : Stage) :
    Option State := do
  let U := HashMap.ofList s.rules
  let V := extend a.table U
  if !ascending s.rules || s.rules.length != s.selected.length ||
     !disjoint a.table U || !shape n U || !shape n V || !equations n D V then none else
  let b ← select o m off D.toArray a.basis s.selected
  if V.size == b.size then some ⟨V,b⟩ else none

theorem step_ok {off : Nat} {a b : State} {s : Stage} (hm : 1 < m) (h : Valid n S o m a)
    (ok : step n o m off a D s = some b) : Valid n (S ++ D) o m b := by
  let U := HashMap.ofList s.rules
  let V := extend a.table U
  unfold step at ok
  dsimp only at ok
  split at ok
  · contradiction
  · rename_i passed
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at passed
    obtain ⟨⟨⟨⟨_, disj⟩, _⟩, form⟩, eq⟩ := passed
    obtain ⟨b', hs, checked⟩ := Option.bind_eq_some_iff.mp ok
    change (if V.size == b'.size then some (State.mk V b') else none) = some b at checked
    split at checked
    · rename_i count
      obtain rfl := Option.some.inj checked
      have stored : Stored (S ++ D) o m b' :=
        selected (h.stored.weaken (fun _ h => List.mem_append_left _ h))
          (fun _ h => List.mem_append_right _ h) hs
      obtain ⟨red, sorted⟩ := shape_ok form
      obtain ⟨bound, models⟩ := equations_ok eq
      have bounded := List.forall_mem_append.mpr ⟨h.cert.bounded, bound⟩
      refine ⟨⟨bounded, sorted, stored.exact hm red bounded ?_
        (red.size.trans (eq_of_beq count))⟩, stored⟩
      intro f
      change ∀ r ∈ S ++ D, eval r (lift (extend a.table (HashMap.ofList s.rules)) f) = 0
      rw [List.forall_mem_append]
      refine ⟨?_, models f⟩
      rw [lift_extend disj]
      exact h.cert.exact.models _
    · contradiction

end Canon.Linear
