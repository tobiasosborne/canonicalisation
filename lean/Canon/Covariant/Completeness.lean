import Canon.Covariant.Dummies
import Canon.Covariant.Queries

/-!
# Exact comparison before monomial transport

The marked sources specify relations between raw words. Formal models
obey all the signed slot moves and those relations. Every solution of
the sparse system gives such a model. This proves the converse for
the formal presentation, without postulating that arbitrary linear
assignments are realised by some metric.
-/
namespace Canon.Covariant
open Linear QuarticCheck

/-- Extend column values to all words. Unknown orbit keys may be assigned
zero because each term used in a row or query has already been found. -/
def extend (d : Directory) (g : Values) : Word → Rat :=
  readback fun k =>
    match d[k]? with
    | none => 0
    | some (i,a) => g i / a

variable {d : Directory} {g : Values} {w : Word} {x y : Expression} {r s : Row}
  {p : Problem} {sys : Linear.System} {f : Word → Rat}

theorem extend_single (ok : single d w = some r) : eval r g = extend d g w := by
  obtain ⟨⟨k,q⟩,canon,more⟩ := Option.bind_eq_some_iff.mp ok
  unfold extend readback
  rw [canon]
  dsimp only at more ⊢
  split at more
  · rename_i z
    obtain rfl := Option.some.inj more
    rw [eq_of_beq z,Rat.zero_mul]; rfl
  · obtain ⟨⟨i,a⟩,e,out⟩ := Option.bind_eq_some_iff.mp more
    obtain rfl := Option.some.inj out
    rw [e,eval_cons,eval_nil]
    dsimp only
    rw [Rat.div_def,Rat.div_def]
    grind

theorem extend_terms (ok : terms d x = some r) : eval r g = value (extend d g) x := by
  induction x generalizing r with
  | nil => obtain rfl := Option.some.inj ok; rfl
  | cons p ps ih =>
    obtain ⟨w,q⟩ := p
    obtain ⟨v,hv,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨u,hu,out⟩ := Option.bind_eq_some_iff.mp more
    obtain rfl := Option.some.inj out
    rw [eval_merge, eval_scale, extend_single hv, ih hu]
    rfl

theorem mapped {α β : Type} {xs : List α} {ys : List β} {a : α → Option β} {x : α}
    (h : xs.mapM a = some ys) (mem : x ∈ xs) : ∃ y ∈ ys, a x = some y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons t ts ih =>
    rw [List.mapM_cons] at h
    obtain ⟨b,hb,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨us,tail,out⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl := Option.some.inj out
    rcases List.mem_cons.mp mem with rfl | m
    · exact ⟨b,List.mem_cons_self,hb⟩
    · obtain ⟨u,hu,e⟩ := ih tail m
      exact ⟨u,List.mem_cons_of_mem _ hu,e⟩

theorem realizes (ok : reconstruct p = some sys) (model : Models sys.stages.flatten g) :
    ∃ d, register ∅ p.columns.zipIdx = some d ∧ Formal p (extend d g) := by
  obtain ⟨d,hd,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨ds,hds,out⟩ := Option.bind_eq_some_iff.mp more
  obtain rfl := Option.some.inj out
  refine ⟨d,hd,symmetric _,?_⟩
  · intro src mem x eq
    obtain ⟨stage,hm,here⟩ := List.mem_flatten.mp mem
    obtain ⟨rows,hr,gen⟩ := mapped hds hm
    obtain ⟨r,hrow,e⟩ := mapped gen here
    rw [generate,eq,Option.bind_some] at e
    rw [← extend_terms (g := g) e]
    exact model r (List.mem_flatten.mpr ⟨rows,hr,hrow⟩)

theorem extend_model (ok : reconstruct p = some sys) (model : Models sys.stages.flatten g) :
    ∃ f, Formal p f ∧ ∀ x r, project p x = some r → value f x = eval r g := by
  obtain ⟨d,hd,h⟩ := realizes ok model
  refine ⟨extend d g,h,?_⟩
  · intro x r hr
    rw [project,hd] at hr
    exact (extend_terms hr).symm

theorem formal_iff (ok : reconstruct p = some sys)
    (hx : project p x = some r) (hy : project p y = some s) :
    (∀ f, Formal p f → value f x = value f y) ↔
      ∀ g, Models sys.stages.flatten g → eval r g = eval s g := by
  constructor
  · intro all
    -- Every countermodel on columns would pull back to one on words.
    intro g model
    obtain ⟨f,hf,eq⟩ := extend_model ok model
    rw [← eq x r hx, ← eq y s hy]
    exact all f hf
  · intro h f hf
    rw [← projection hf.1 hx, ← projection hf.1 hy]
    exact h _ (formal_model hf ok)

theorem query_iff {proof : Linear.Proof} {ts : List Table} {t : Table}
    (ok : verify p proof = some ts) (last : ts.getLast? = some t)
    (hx : project p x = some r) (hy : project p y = some s) :
    (∀ f, Formal p f → value f x = value f y) ↔ normal t (collect r) = normal t (collect s) := by
  obtain ⟨sys, hs, hc⟩ := Option.bind_eq_some_iff.mp ok
  rw [formal_iff hs hx hy, ← (result hc last).exact.consequence, normal_decides hc last]

end Canon.Covariant
