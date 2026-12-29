import Canon.Linear.Stage

/-!
# Verifying every prefix of an explicit system

Table zero is the unquotiented space. Entry k thereafter concerns
exactly the rows of the first k stages. A successful result is tied to
the caller's equations, including every row outside the pivot selection.
-/
namespace Canon.Linear
open Residues
universe u v

structure System where
  columns : Nat
  stages : List (List Row)

structure Proof where
  modulus : Int
  stages : List Stage

def orderOf (p : Proof) : Order :=
  let keys := (p.stages.flatMap Stage.selected).map Prod.snd
  Std.HashMap.ofList (keys.zipIdx)

def initial : State := ⟨∅, #[]⟩

theorem initial_ok (n : Nat) (o : Order) (m : Int) : Valid n [] o m initial := by
  refine ⟨⟨by simp, ?_, ?_⟩, Stored.empty [] o m⟩
  · intro i r e; simp [initial] at e
  · refine ⟨?_, by simp [Models], fun i => ?_⟩
    · intro i r e; simp [initial] at e
    · have h : defect initial.table i = fun _ => 0 := by
        funext f
        rw [defect, lift_free (T := initial.table) (by simp [initial])]
        grind
      rw [h]; exact .zero

def run (n : Nat) (o : Order) (m : Int) :
    Nat → State → List (List Row) → List Stage → Option (List Table)
  | _, a, [], [] => some [a.table]
  | off, a, d :: ds, s :: ss => do
    let b ← step n o m off a d s
    let rest ← run n o m (off + d.length) b ds ss
    return a.table :: rest
  | _, _, _, _ => none

def check (x : System) (p : Proof) : Option (List Table) :=
  if 1 < p.modulus ∧ p.modulus < 2 ^ 31 then
    run x.columns (orderOf p) p.modulus 0 initial x.stages p.stages
  else none

variable {n : Nat} {S : List Row} {o : Order} {m : Int} {t : List Table}

private theorem run_ok {off : Nat} {a : State} {ds : List (List Row)} {ss : List Stage}
    (hm : 1 < m) (h : Valid n S o m a) (ok : run n o m off a ds ss = some t) :
    t.length = ds.length + 1 ∧ ∀ k, k ≤ ds.length →
      ∃ V, t[k]? = some V ∧ Certified n (S ++ (ds.take k).flatten) V := by
  induction ds generalizing S a off ss t with
  | nil =>
    cases ss with
    | cons => contradiction
    | nil =>
      rw [run] at ok
      obtain rfl := Option.some.inj ok
      refine ⟨rfl, fun k le => ?_⟩
      have : k = 0 := Nat.eq_zero_of_le_zero le
      exact ⟨a.table, by simp [this], by simpa using h.cert⟩
  | cons d ds ih =>
    cases ss with
    | nil => contradiction
    | cons s ss =>
      rw [run] at ok
      obtain ⟨b,hb,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨us,tail,out⟩ := Option.bind_eq_some_iff.mp rest
      obtain rfl := Option.some.inj out
      obtain ⟨len,good⟩ := ih (step_ok hm h hb) tail
      refine ⟨by simp [len], fun k le => ?_⟩
      cases k with
      | zero => exact ⟨a.table, rfl, by simpa using h.cert⟩
      | succ k =>
        obtain ⟨V,hV,hc⟩ := good k (Nat.le_of_succ_le_succ le)
        exact ⟨V, hV, by simpa [List.append_assoc] using hc⟩

variable {x : System} {p : Proof} {V : Table}

/-- The acceptance theorem for typed input. -/
theorem checked (ok : check x p = some t) :
    t.length = x.stages.length + 1 ∧ ∀ k, k ≤ x.stages.length →
      ∃ V, t[k]? = some V ∧ Certified x.columns (x.stages.take k).flatten V := by
  unfold check at ok
  split at ok
  · rename_i h
    simpa using run_ok h.1 (initial_ok _ _ _) ok
  · contradiction

theorem result (ok : check x p = some t) (last : t.getLast? = some V) :
    Certified x.columns x.stages.flatten V := by
  obtain ⟨len, all⟩ := checked ok
  obtain ⟨U, hU, cert⟩ := all _ (Nat.le_refl _)
  rw [List.getLast?_eq_getElem?, len, Nat.add_sub_cancel, hU] at last
  obtain rfl := Option.some.inj last
  simpa using cert

theorem Certified.normal_iff (c : Certified n S V) (r s : Row) :
    Equivalent S r s ↔ normal V (collect r) = normal V (collect s) := by
  rw [← c.exact.list_iff (ordered_normal c.sorted (ordered_collect _))
    (ordered_normal c.sorted (ordered_collect _)), c.exact.equivalent, c.exact.equivalent]
  simp only [eval_collect]

theorem normal_decides (ok : check x p = some t) (last : t.getLast? = some V) (r s : Row) :
    Equivalent x.stages.flatten r s ↔ normal V (collect r) = normal V (collect s) :=
  (result ok last).normal_iff r s

/-- Apply the executable verifier directly to the system generated
from weighted terms. All nontrivial loop contributions have already
been removed by the scalar-line theorem. -/
theorem accepted_mixed {G : Type u} {X : Type v} {K : Composition.Group G}
    {A : Composition.RightAction K X} {H : G → Prop}
    {L : Coefficients.Line A H Rat} {C : Skeleton.Section A H} (B : Columns L C)
    (sub : Chain.IsSubgroup K H) (D : List (List (Coefficients.Term L.fibres)))
    (rows : x.stages.flatten = B.compile D)
    (ok : check x p = some t) (last : t.getLast? = some V) (a b : List (Coefficients.Term L.fibres)) :
    ((Coefficients.whole L.equations).impose (homogeneous (weight L) D)).Equal a b ↔
      B.reduce V a = B.reduce V b := by
  have cert := result ok last
  rw [rows] at cert
  exact B.compiled_iff sub cert.exact cert.sorted a b

end Canon.Linear
