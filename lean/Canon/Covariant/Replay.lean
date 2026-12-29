import Canon.Covariant.Identities

/-!
# Reconstruct the quotient from marked curvature identities

The producer supplies column *words*, source *words* and a separate
linear certificate. The checker generates the terms, carries them to
columns and collects coefficients before calling the linear verifier.
-/
namespace Canon.Covariant
open Linear QuarticCheck

inductive Source where
  | marked (m : Mark) (t : Factor) (rest : Word)
  | four (w : Word)

def expand : Source → Option Expression
  | .marked m t rest => do
    let (a,b) ← jets m t
    return close rest (fresh (t :: rest)) a b
  | .four w => some (alternate w)

/-- The physical interpretation is separate from the exact formal
quotient. A model must implement closure of the relevant tensor laws
and, for each dimension row, a four-dimensional assignment sum. -/
def Interprets (f : Word → Rat) : Source → Prop
  | .marked m t rest => ∀ x y, jets m t = some (x,y) → Closing f rest (fresh (t :: rest)) x y
  | .four w => Four f w

variable {f : Word → Rat} {s : Source} {x : Expression}

theorem expand_ok (h : Interprets f s) (e : expand s = some x) : value f x = 0 := by
  cases s with
  | marked m t rest =>
    obtain ⟨⟨a,b⟩, law, out⟩ := Option.bind_eq_some_iff.mp e
    obtain rfl := Option.some.inj out
    exact close_ok (jets_ok law) (h a b law)
  | four w =>
    obtain rfl := Option.some.inj e
    exact alternate_ok h

abbrev Directory := Std.HashMap Word (Nat × Rat)

def register : Directory → List (Word × Nat) → Option Directory
  | D, [] => some D
  | D, (w,i) :: ws => do
    let (k,q) ← canonical w
    if q == 0 || D.contains k then none else register (D.insert k (i,q)) ws

def Represents (f : Word → Rat) (g : Values) (D : Directory) :=
  ∀ k i q, D[k]? = some (i,q) → q ≠ 0 ∧ g i = q * f k

def values (cols : List Word) (f : Word → Rat) : Values :=
  fun i => (cols[i]?.map f).getD 0

variable {D E : Directory} {g : Values} {w : Word} {r : Row}

theorem registered (h : Symmetric f) {cols : List Word}
    (ok : register ∅ cols.zipIdx = some D) : Represents f (values cols f) D := by
  suffices ext : ∀ ws : List (Word × Nat), ws ⊆ cols.zipIdx →
      ∀ E, Represents f (values cols f) E → register E ws = some D →
        Represents f (values cols f) D from
    ext _ (fun _ h => h) ∅ (by intro k i q e; simp at e) ok
  intro ws
  induction ws with
  | nil =>
    intro _ E good eq
    obtain rfl := Option.some.inj eq
    exact good
  | cons p ps ih =>
    obtain ⟨v,j⟩ := p
    intro sub E good eq
    obtain ⟨⟨k,q⟩, canon, more⟩ := Option.bind_eq_some_iff.mp eq
    have read : cols[j]? = some v := List.mem_zipIdx_iff_getElem?.mp (sub List.mem_cons_self)
    change (if q == 0 || E.contains k then none else register (E.insert k (j,q)) ps) = some D at more
    split at more
    · contradiction
    · rename_i pass
      refine ih (fun _ hp => sub (List.mem_cons_of_mem _ hp)) _ ?_ more
      intro a i c e
      rw [Std.HashMap.getElem?_insert] at e
      split at e
      · rename_i hit
        obtain rfl := eq_of_beq hit
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at pass
        exact ⟨pass.1, by simpa [values, read] using transport h canon⟩
      · exact good a i c e

def single (D : Directory) (w : Word) : Option Row := do
  let (k,q) ← canonical w
  if q == 0 then return []
  let (i,a) ← D[k]?
  return [(i,q/a)]

theorem single_ok (h : Symmetric f) (rep : Represents f g D) (ok : single D w = some r) :
    eval r g = f w := by
  obtain ⟨⟨k,q⟩,canon,more⟩ := Option.bind_eq_some_iff.mp ok
  have tr := transport h canon
  dsimp only at more
  split at more
  · rename_i z
    obtain rfl := Option.some.inj more
    rw [tr, eq_of_beq z, Rat.zero_mul]; rfl
  · obtain ⟨⟨i,a⟩,e,out⟩ := Option.bind_eq_some_iff.mp more
    obtain rfl := Option.some.inj out
    obtain ⟨nz,hg⟩ := rep _ _ _ e
    simp only [eval_cons, eval_nil, hg, Rat.add_zero, ← Rat.mul_assoc, Rat.div_mul_cancel nz, tr]

def terms (D : Directory) : Expression → Option Row
  | [] => some []
  | (w,q) :: xs => do
    let r ← single D w
    let s ← terms D xs
    return merge (· + ·) (scale q r) s

theorem terms_ok (h : Symmetric f) (rep : Represents f g D) (ok : terms D x = some r) :
    eval r g = value f x := by
  induction x generalizing r with
  | nil => obtain rfl := Option.some.inj ok; rfl
  | cons p ps ih =>
    obtain ⟨w,q⟩ := p
    obtain ⟨v,hv,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨u,hu,out⟩ := Option.bind_eq_some_iff.mp more
    obtain rfl := Option.some.inj out
    rw [eval_merge, eval_scale, single_ok h rep hv, ih hu]
    rfl

structure Problem where
  columns : List Word
  stages : List (List Source)

def generate (D : Directory) (s : Source) : Option Row := (expand s).bind (terms D)

def reconstruct (p : Problem) : Option Linear.System := do
  let d ← register ∅ p.columns.zipIdx
  let stages ← p.stages.mapM (List.mapM (generate d))
  return ⟨p.columns.length, stages⟩

private theorem produced {α β : Type} {xs : List α} {ys : List β} {a : α → Option β} {y : β}
    (h : xs.mapM a = some ys) (mem : y ∈ ys) : ∃ x ∈ xs, a x = some y := by
  induction xs generalizing ys with
  | nil =>
    rw [List.mapM_nil] at h
    obtain rfl := Option.some.inj h
    contradiction
  | cons t ts ih =>
    rw [List.mapM_cons] at h
    obtain ⟨b,hb,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨us,tail,out⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl := Option.some.inj out
    rcases List.mem_cons.mp mem with rfl | m
    · exact ⟨t,List.mem_cons_self,hb⟩
    · obtain ⟨x,hx,e⟩ := ih tail m
      exact ⟨x,List.mem_cons_of_mem _ hx,e⟩

variable {p : Problem} {sys : Linear.System}

def Formal (p : Problem) (f : Word → Rat) : Prop :=
  Symmetric f ∧ (∀ s ∈ p.stages.flatten, ∀ x, expand s = some x → value f x = 0)

theorem formal_model (formal : Formal p f) (ok : reconstruct p = some sys) :
    Models sys.stages.flatten (values p.columns f) := by
  obtain ⟨d,hd,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨ds,hds,out⟩ := Option.bind_eq_some_iff.mp more
  obtain rfl := Option.some.inj out
  intro r hr
  obtain ⟨rows,mem,here⟩ := List.mem_flatten.mp hr
  obtain ⟨stage,hs,eq⟩ := produced hds mem
  obtain ⟨t,ht,step⟩ := produced eq here
  obtain ⟨a,expanded,checked⟩ := Option.bind_eq_some_iff.mp step
  exact (terms_ok formal.1 (registered formal.1 hd) checked).trans
    (formal.2 t (List.mem_flatten.mpr ⟨stage,hs,ht⟩) a expanded)

theorem generated (h : Symmetric f) (model : ∀ s ∈ p.stages.flatten, Interprets f s)
    (ok : reconstruct p = some sys) : Models sys.stages.flatten (values p.columns f) := by
  exact formal_model ⟨h,fun s hs _ e => expand_ok (model s hs) e⟩ ok

def verify (p : Problem) (proof : Linear.Proof) : Option (List Table) := do
  let sys ← reconstruct p
  Linear.check sys proof

/-- Acceptance supplies a certified formal quotient for each prefix of
the regenerated rows. Physical readouts are models of the whole system. -/
theorem verified {proof : Linear.Proof} {ts : List Table} (ok : verify p proof = some ts) :
    ∃ sys, reconstruct p = some sys ∧
      (∀ k, k ≤ sys.stages.length → ∃ t, ts[k]? = some t ∧
        Certified sys.columns (sys.stages.take k).flatten t) ∧
      (∀ f, Symmetric f → (∀ s ∈ p.stages.flatten, Interprets f s) →
        Models sys.stages.flatten (values p.columns f)) := by
  obtain ⟨sys, hs, hc⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨sys,hs,(checked hc).2,fun _ h laws => generated h laws hs⟩

end Canon.Covariant
