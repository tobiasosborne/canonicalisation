import Canon.Covariant.Coordinates
import Canon.Linear.Samples

/-!
# When the formal quotient is exact on a class of geometries

The only input from a geometric evaluator is a square matrix of values
on the free column words. Check it as residues and state explicitly the
remaining obligation of matching those residues to the actual geometries.
The result then covers *every* query, not only the sampled expressions.
-/
namespace Canon.Covariant
open Linear QuarticCheck Linear.Residues

def restrict (ids : List Nat) (g : Values) : Values :=
  fun i => if i ∈ ids then g i else 0

theorem restricted (r : Row) (ids : List Nat) (nd : ids.Nodup) (g : Values) :
    eval r (restrict ids g) = lsum ids (fun i => coeff r i * g i) := by
  calc
    eval r (restrict ids g) = lsum r (fun t => lsum ids (fun i => t.2 * unit i t.1 * g i)) := by
      refine lsum_congr fun t _ => ?_
      unfold restrict
      split
      · rename_i h
        rw [lsum_single nd h fun i _ ne => by simp [unit,ne]]
        simp [unit]
      · rename_i h
        rw [lsum_eq_zero (fun i hi => by
          have ne : i ≠ t.1 := fun e => h (e ▸ hi)
          simp [unit,ne]), Rat.mul_zero]
    _ = _ := by
      rw [lsum_comm]
      refine lsum_congr fun i _ => ?_
      rw [coeff,eval]
      simpa only [Rat.mul_comm (g i)] using
        (lsum_mul r (g i) (fun t => t.2 * unit i t.1))

variable {p : Problem} {sys : Linear.System} {t : Table} {x y : Expression} {r s : Row}
  {proof : Linear.Proof} {ts : List Table} {f : Word → Rat}
  {A : (Word → Rat) → Prop} {m : Int} {vs : List Vec}

theorem agrees (h : Reduced p.columns.length t) (f : Word → Rat) :
    lift t (restrict (free p.columns.length t) (values p.columns f)) =
      lift t (values p.columns f) := by
  funext i
  by_cases lt : i < p.columns.length
  · exact eval_congr fun u hu => ite_eq_left (h.images i lt u hu)
  · have miss : t[i]? = none := by
      cases eq : t[i]? with
      | none => rfl
      | some r => exact absurd (h i r eq).1 lt
    rw [lift_free miss,lift_free miss]
    simp [restrict,values,List.getElem?_eq_none (Nat.le_of_not_gt lt)]

theorem fin_sum (ids : List Nat) (g : Nat → Rat) :
    lsum ids g = lsum (List.finRange ids.length) (fun i => g ids[i]) := by
  have same : (List.finRange ids.length).map ids.get = ids := by
    apply List.ext_getElem <;> simp
  exact (congrArg (fun l => lsum l g) same.symm).trans (lsum_map ..)

def expansion (ids : List Nat) (r : Row) (g : Values) :=
  lsum (List.finRange ids.length) (fun i => coeff r ids[i] * g ids[i])

theorem expansions (ok : reconstruct p = some sys)
    (ex : Exact p.columns.length sys.stages.flatten t)
    (hx : project p x = some r) (hf : Formal p f) :
    value f x = expansion (free p.columns.length t) (normal t (collect r)) (values p.columns f) := by
  have nd : (free p.columns.length t).Nodup := List.nodup_range.filter _
  rw [← projection hf.1 hx,expansion,← fin_sum _ (fun i => coeff (normal t (collect r)) i * values p.columns f i),
    ← restricted _ _ nd,eval_normal,eval_collect,agrees ex.shape,ex.fixed (formal_model hf ok)]

/-- Each row consists of actual evaluations at a single member of A,
after a common rational scaling giving integral coordinates. -/
def Explains (A : (Word → Rat) → Prop) (cols : List Word) (ids : List Nat)
    (m : Int) (vs : List Vec) :=
  ∀ v ∈ vs, ∃ f, A f ∧ ∃ (q : Rat) (z : Fin ids.length → Int),
    ∀ i, (z i : Rat) = q * values cols f ids[i] ∧ z i % m = Residues.entry v i.val % m

theorem determine {ids : List Nat} (samples : Explains A p.columns ids m vs)
    (full : Samples.test m ids.length vs)
    (agree : ∀ f, A f → expansion ids r (values p.columns f) = expansion ids s (values p.columns f)) :
    ∀ g, expansion ids r g = expansion ids s g := by
  let c (i : Fin ids.length) := coeff r ids[i] - coeff s ids[i]
  have zero : ∀ i, c i = 0 := by
    apply Samples.independent full
    intro v hv
    obtain ⟨f,hf,q,z,hz⟩ := samples v hv
    refine ⟨z,fun i => (hz i).2,?_⟩
    have e : q * expansion ids r (values p.columns f) +
        (-q) * expansion ids s (values p.columns f) = 0 := by rw [agree f hf]; grind
    unfold expansion at e
    rw [← lsum_mul,← lsum_mul,← lsum_add] at e
    refine (lsum_congr ?_).trans e
    intro i _
    rw [(hz i).1]; unfold c; grind
  intro g
  refine lsum_congr fun i _ => ?_
  have eq := zero i
  unfold c at eq
  grind

/-- No additional identity on the sampled class, conditional on the
geometric meaning of the sample file. No hypothesis about the completeness
of the source generator or about a character count. -/
theorem geometric_iff (ok : verify p proof = some ts) (last : ts.getLast? = some t)
    (hx : project p x = some r) (hy : project p y = some s)
    (models : ∀ f, A f → Formal p f)
    (samples : Explains A p.columns (free p.columns.length t) m vs)
    (full : Samples.test m (free p.columns.length t).length vs) :
    (∀ f, A f → value f x = value f y) ↔ normal t (collect r) = normal t (collect s) := by
  rw [← query_iff ok last hx hy]
  obtain ⟨sys,hs,hc⟩ := Option.bind_eq_some_iff.mp ok
  have n : sys.columns = p.columns.length := by
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj e
    rfl
  have ex := (result hc last).exact
  rw [n] at ex
  constructor
  · intro test f hf
    rw [expansions hs ex hx hf,expansions hs ex hy hf]
    refine determine samples full ?_ _
    intro a ha
    rw [← expansions hs ex hx (models _ ha),← expansions hs ex hy (models _ ha)]
    exact test a ha
  · exact fun h a ha => h a (models a ha)

/-- A residue computed with any invertible common denominator gives
exactly the hypothesis used by the rank theorem. Multiplication by its
inverse modulo m does not require the coefficient denominator to divide
the evaluator's modulus. -/
def Evaluates (cols : List Word) (ids : List Nat) (m : Int) (f : Word → Rat) (v : Vec) :=
  ∃ (d inv : Int) (z : Fin ids.length → Int), (inv * d) % m = 1 % m ∧
    ∀ i, (z i : Rat) = d * values cols f ids[i] ∧
      z i % m = d * Residues.entry v i.val % m

theorem explains {cols : List Word} {ids : List Nat}
    (ev : ∀ v ∈ vs, ∃ f, A f ∧ Evaluates cols ids m f v) :
    Explains A cols ids m vs := by
  intro v hv
  obtain ⟨f,hf,d,inv,z,unit,read⟩ := ev v hv
  refine ⟨f,hf,(inv : Rat) * d,fun i => inv * z i,fun i => ?_⟩
  constructor
  · rw [Rat.intCast_mul,(read i).1,Rat.mul_assoc]
  · rw [times inv (read i).2,← Int.mul_assoc,Int.mul_comm (inv*d),times _ unit,Int.mul_one]

/-- At least one of the particular supplied evaluations distinguishes
any two different normal forms. -/
theorem sample_separator (ok : verify p proof = some ts) (last : ts.getLast? = some t)
    (hx : project p x = some r) (hy : project p y = some s)
    (models : ∀ f, A f → Formal p f)
    (samples : ∀ v ∈ vs, ∃ f, A f ∧ Evaluates p.columns (free p.columns.length t) m f v)
    (full : Samples.test m (free p.columns.length t).length vs)
    (diff : normal t (collect r) ≠ normal t (collect s)) :
    ∃ v ∈ vs, ∃ f, A f ∧ Evaluates p.columns (free p.columns.length t) m f v ∧
      value f x ≠ value f y := by
  let B (f : Word → Rat) := A f ∧ ∃ v ∈ vs, Evaluates p.columns (free p.columns.length t) m f v
  have within : ∀ v ∈ vs, ∃ f, B f ∧ Evaluates p.columns (free p.columns.length t) m f v := by
    intro v hv
    obtain ⟨f,hf,e⟩ := samples v hv
    exact ⟨f,⟨hf,v,hv,e⟩,e⟩
  apply Classical.byContradiction
  intro h
  apply diff
  apply (geometric_iff ok last hx hy (fun f (hb : B f) => models f hb.1) (explains within) full).mp
  rintro f ⟨hf,v,hv,e⟩
  exact Classical.byContradiction fun ne => h ⟨v,hv,f,hf,e,ne⟩

end Canon.Covariant
