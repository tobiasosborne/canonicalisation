import Canon.Covariant.Completeness

/-!
# Lifting a basis and individual witnesses to contraction words

Each column has a nonzero transport weight, and no later insertion
overwrites it. Hence a column assignment recovered from the readback
is precisely the supplied assignment throughout the column range.
-/
namespace Canon.Covariant
open Linear QuarticCheck

variable {d D : Directory} {g : Values} {w k : Word} {q : Rat} {i : Nat}
  {xs : List (Word × Nat)} {p : Problem} {sys : Linear.System}
  {proof : Linear.Proof} {ts : List Table} {t : Table}

theorem keeps (ok : register d xs = some D) (found : d[k]? = some (i,q)) :
    D[k]? = some (i,q) := by
  induction xs generalizing d with
  | nil => obtain rfl := Option.some.inj ok; exact found
  | cons a xs ih =>
    obtain ⟨v,j⟩ := a
    obtain ⟨⟨u,b⟩,_,more⟩ := Option.bind_eq_some_iff.mp ok
    change (if b == 0 || d.contains u then none else register (d.insert u (j,b)) xs) = some D at more
    split at more
    · contradiction
    · rename_i pass
      apply ih more
      rw [Std.HashMap.getElem?_insert]
      split
      · rename_i e
        obtain rfl := eq_of_beq e
        have h : d.contains u := by simp [Std.HashMap.contains_eq_isSome_getElem?,found]
        simp [h] at pass
      · exact found

theorem entry (ok : register d xs = some D) (mem : (w,i) ∈ xs) :
    ∃ k q, canonical w = some (k,q) ∧ q ≠ 0 ∧ D[k]? = some (i,q) := by
  induction xs generalizing d with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨v,j⟩ := a
    obtain ⟨⟨u,b⟩,can,more⟩ := Option.bind_eq_some_iff.mp ok
    change (if b == 0 || d.contains u then none else register (d.insert u (j,b)) xs) = some D at more
    split at more
    · contradiction
    · rename_i pass
      rcases List.mem_cons.mp mem with e|h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        simp only [Bool.or_eq_true,beq_iff_eq,not_or] at pass
        exact ⟨u,b,can,pass.1,keeps more (by simp)⟩
      · exact ih more h

theorem column {cols : List Word} (ok : register ∅ cols.zipIdx = some d) (hi : i < cols.length) :
    values cols (extend d g) i = g i := by
  obtain ⟨k,q,can,nz,hd⟩ := entry ok
    (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi))
  simp only [values,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some,
    extend,readback,can,hd]
  rw [Rat.mul_comm,Rat.div_mul_cancel nz]

theorem coordinates (ok : verify p proof = some ts) (last : ts.getLast? = some t)
    (g : Values) :
    ∃ f, Formal p f ∧ ∀ i ∈ free p.columns.length t, values p.columns f i = g i := by
  obtain ⟨sys, hs, hc⟩ := Option.bind_eq_some_iff.mp ok
  have model := (result hc last).exact.models g
  obtain ⟨d,hd,h⟩ := realizes hs model
  refine ⟨extend d (lift t g),h,?_⟩
  · intro i hi
    rw [column hd (mem_free.mp hi).1,lift_free (mem_free.mp hi).2]

variable {x y : Expression} {r s u : Row}

/-- Independent of any quotient proof or claimed rank. -/
theorem equal (ok : reconstruct p = some sys)
    (hx : project p x = some r) (hy : project p y = some s)
    (witness : Linear.equal sys.stages.flatten r s u) :
    ∀ f, Formal p f → value f x = value f y := by
  apply (formal_iff ok hx hy).mpr
  intro g h
  have z : eval r g - eval s g = 0 := (equal_sound witness).vanish h
  grind

/-- A normalised separator on columns is a normalised separator on
raw contractions satisfying all the marked identities. -/
theorem different (ok : reconstruct p = some sys)
    (hx : project p x = some r) (hy : project p y = some s)
    (witness : Linear.different sys.stages.flatten r s u) :
    ∃ f, Formal p f ∧ value f x - value f y = 1 := by
  obtain ⟨f,hf,eq⟩ := extend_model ok (different_sound witness).1
  refine ⟨f,hf,?_⟩
  rw [eq x r hx,eq y s hy]
  simp only [Linear.different,Bool.and_eq_true,beq_iff_eq] at witness
  exact witness.1

end Canon.Covariant
