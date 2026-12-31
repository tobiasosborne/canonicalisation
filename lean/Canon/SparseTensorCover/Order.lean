import Canon.SparseTensorCover.Verify

/-!
Count the signed stabiliser from the graph order and one membership bit.
No second chain or enumeration of graph automorphisms is needed at runtime.
-/

namespace Canon.Sparse.TensorCover
open Embedding Coverage

variable {n m : Nat} {g : Graph} {w : CosetBound.Words n m}
  {gs : List (SignedPerm n m)} {q : Bundle n m}

private def vertexMap (a : SignedPerm n m) := (List.range (n+m)).map (push a)

private theorem projected (v : Verified g w gs q) {a} (ha : Fix gs w a) :
    Automorphism (incidence g w) (vertexMap a) := by
  refine ⟨push a, (v.automorphisms _).mpr ⟨a, ha, fun _ _ => rfl⟩, ?_⟩
  change (List.range g.n).map (push a) = _
  rw [v.size]; rfl

private theorem lift_table (v : Verified g w gs q) {t} (ht : Automorphism (incidence g w) t) :
    ∃ a, Fix gs w a ∧ vertexMap a = t := by
  obtain ⟨p, hp, rfl⟩ := ht
  obtain ⟨a, ha, eq⟩ := (v.automorphisms _).mp hp
  refine ⟨a, ha, ?_⟩
  change vertexMap a = (List.range g.n).map p
  rw [v.size]
  exact List.map_inj_left.mpr fun _ hi => (eq _ (List.mem_range.mp hi)).symm

/-- Two lifts over the same graph map coincide, or differ by an allowed
pure sign. In particular a trivial sign kernel forces the lift's sign. -/
theorem fibre {a b : SignedPerm n m} (ha : Fix gs w a) (hb : Fix gs w b)
    (same : ∀ i, i < n+m → push a i = push b i) :
    a = b ∨ (Schreier.Generated (group n m) gs (negativeId n m) ∧ a.negative ≠ b.negative) := by
  let K := group n m
  rcases difference same with one | neg
  · have eq := congrArg (K.mul · b) one
    exact .inl (by rwa [K.mul_assoc, K.inv_mul, K.mul_one, K.one_mul] at eq)
  · have allowed : Schreier.Generated K gs (K.mul a (K.inv b)) := .mul ha.1 (.inv hb.1)
    rw [neg] at allowed
    have bit : (a.negative ^^ b.negative) = true := congrArg SignedPerm.negative neg
    exact .inr ⟨allowed, fun h => by simp [h] at bit⟩

private theorem count_lifts (v : Verified g w gs q) (P : SignedPerm n m → Prop)
    (sub : ∀ a, P a → Fix gs w a)
    (onto : ∀ a, Fix gs w a → ∃ b, P b ∧ vertexMap b = vertexMap a)
    (inj : ∀ a b, P a → P b →
      Schreier.Generated (group n m) gs (negativeId n m) → a.negative = b.negative) :
    Size q.cover.order P := by
  classical
  have existsLift (t) (ht : Automorphism (incidence g w) t) : ∃ a, P a ∧ vertexMap a = t := by
    obtain ⟨a, ha, rfl⟩ := lift_table v ht
    exact onto a ha
  let choose (t) := if h : Automorphism (incidence g w) t then
    Classical.choose (existsLift t h) else (group n m).one
  have spec (t) (ht : Automorphism (incidence g w) t) : P (choose t) ∧ vertexMap (choose t) = t := by
    simp only [choose, dite_eq_left ht]
    exact Classical.choose_spec (existsLift t ht)
  refine v.covered.order.transport choose vertexMap (fun t ht => (spec t ht).1)
    (fun a ha => projected v (sub a ha)) (fun t ht => (spec t ht).2) ?_
  intro a ha
  obtain ⟨hb, eq⟩ := spec _ (projected v (sub a ha))
  apply (fibre (sub _ hb) (sub a ha) (fun _ hi =>
    List.map_inj_left.mp eq _ (List.mem_range.mpr hi))).resolve_right
  exact fun h => h.2 (inj _ _ hb ha h.1)

theorem Verified.order (v : Verified g w gs q) : Chain.HasOrder (Fix gs w) q.order := by
  suffices Size q.order (Fix gs w) by
    obtain ⟨xs, nd, len, mem⟩ := this
    exact ⟨xs, nd, mem, len⟩
  obtain ⟨bit, iff, eq⟩ := v.count
  rw [eq]
  split
  · rename_i h
    have both (e : Bool) : Size q.cover.order (fun a => Fix gs w a ∧ a.negative = e) := by
      apply count_lifts v _ (fun _ ha => ha.1) _ (fun _ _ ha hb _ => ha.2.trans hb.2.symm)
      intro a ha
      by_cases same : a.negative = e
      · exact ⟨a, ⟨ha, same⟩, rfl⟩
      have flip : Fix gs w (negativeId n m) :=
        ⟨iff.mp h, (validWordAction n m).act_one w⟩
      have next := ((Coset.generated_subgroup _ gs).stabiliser (validWordAction n m) w).mul ha flip
      have toggled : (a.negative ^^ true) = e := by
        cases bit' : a.negative <;> cases e <;> simp_all
      exact ⟨_, ⟨next, toggled⟩, rfl⟩
    have sum := (both false).add (both true) (fun _ a b => Bool.false_ne_true (a.2.symm.trans b.2))
    exact sum.congr fun a => by cases a.negative <;> simp
  · rename_i h
    exact count_lifts v _ (fun _ ha => ha) (fun a ha => ⟨a, ha, rfl⟩)
      (fun _ _ _ _ mem => False.elim (h (iff.mpr mem)))

end Canon.Sparse.TensorCover
