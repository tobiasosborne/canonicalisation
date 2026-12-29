import Canon.Covariant.Replay

/-!
# Queries after reconstruction

Evaluate arbitrary combinations of named contractions in the checked
basis. A mismatch gives a model of the generated equations, without a
claim that this model itself comes from a metric.
-/
namespace Canon.Covariant
open Linear

def project (p : Problem) (x : Expression) : Option Row := do
  let d ← register ∅ p.columns.zipIdx
  terms d x

variable {p : Problem} {proof : Linear.Proof} {ts : List Table} {t : Table}
  {x y : Expression} {r s : Row} {f : Word → Rat}

theorem projection (h : Symmetric f) (ok : project p x = some r) :
    eval r (values p.columns f) = value f x := by
  obtain ⟨d,hd,hr⟩ := Option.bind_eq_some_iff.mp ok
  exact terms_ok h (registered h hd) hr

theorem query (ok : verify p proof = some ts) (last : ts.getLast? = some t)
    (hx : project p x = some r) (hy : project p y = some s)
    (eq : normal t (collect r) = normal t (collect s))
    (h : Symmetric f) (model : ∀ a ∈ p.stages.flatten, Interprets f a) :
    value f x = value f y := by
  obtain ⟨sys, hs, hc⟩ := Option.bind_eq_some_iff.mp ok
  have ex := result hc last
  rw [← projection h hx, ← projection h hy]
  exact (ex.exact.consequence r s).mp ((ex.normal_iff r s).mpr eq) _ (generated h model hs)

theorem separate (ok : verify p proof = some ts) (last : ts.getLast? = some t)
    (diff : normal t (collect r) ≠ normal t (collect s)) :
    ∃ sys i, reconstruct p = some sys ∧ Models sys.stages.flatten (lift t (unit i)) ∧
      eval r (lift t (unit i)) ≠ eval s (lift t (unit i)) := by
  obtain ⟨sys, hs, hc⟩ := Option.bind_eq_some_iff.mp ok
  have ex := result hc last
  have bad := fun h => diff ((ex.normal_iff r s).mp h)
  rw [ex.exact.normal_iff] at bad
  obtain ⟨i,hi⟩ := Classical.not_forall.mp bad
  exact ⟨sys,i,hs,ex.exact.separator hi⟩

end Canon.Covariant
