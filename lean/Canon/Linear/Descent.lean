import Canon.Linear.Sparse
import Canon.ScalarLine

/-!
# Further equations after transport

An additional identity is a weighted list equated to zero, at all
rational multiples. It can contain terms from many different orbits.
Projection sends each term separately, including repeated terms and
terms sent to zero. The only hypothesis on prior reduction is exactness
of its coordinates. For scalar lines this follows from the loop test.
-/
namespace Canon.Linear

open Coefficients Composition Chain Skeleton

universe u v w

variable {I : Type u} {J : Type v} {P : Presentation J}

def project (φ : J → Row) (x : List J) := x.flatMap φ

def Faithful (P : Presentation J) (φ : J → Row) :=
  ∀ a b, P.Equal a b ↔ eval (project φ a) = eval (project φ b)

def homogeneous (act : Rat → I → I) (D : List (List I)) : Presentation I :=
  ⟨fun a b => ∃ d ∈ D, ∃ q, a = d.map (act q) ∧ b = []⟩

def rows (f : I → J) (φ : J → Row) (D : List (List I)) :=
  D.map fun d => project φ (d.map f)

def LinearOn (f : I → J) (φ : J → Row) (act : Rat → I → I) :=
  ∀ q t g, eval (φ (f (act q t))) g = q * eval (φ (f t)) g

theorem project_read (φ : J → Row) (g : Values) (x : List J) :
    eval (project φ x) g = Coefficients.read (fun t => eval (φ t) g) x := by
  induction x with
  | nil => rfl
  | cons t x ih => rw [project, List.flatMap_cons, eval_append, Coefficients.read, ← ih]; rfl

variable {f : I → J} {φ : J → Row} {act : Rat → I → I} {D : List (List I)}

theorem LinearOn.project_scale (lin : LinearOn f φ act) (q : Rat) (d : List I) (g : Values) :
    eval (project φ ((d.map (act q)).map f)) g = q * eval (project φ (d.map f)) g := by
  rw [project_read, project_read, read_map, read_map, read_map, ← read_scale]
  exact congrArg (fun h => Coefficients.read h d) (funext fun t => lin q t g)

/-- A finite span derivation can be realised by *actual lists* in the
imposed presentation. Keep the multiplier arbitrary during induction. -/
theorem realise (lin : LinearOn f φ act) {a : Form} (ha : Span (rows f φ D) a)
    (q : Rat) :
    ∃ z, (P.impose ((homogeneous act D).image f)).Equal z [] ∧
      ∀ g, eval (project φ z) g = q * a g := by
  induction ha generalizing q with
  | row mem =>
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
    exact ⟨(d.map (act q)).map f, .rule (.inr ⟨_,[],⟨d,hd,q,rfl,rfl⟩,rfl,rfl⟩),
      lin.project_scale q d⟩
  | zero => exact ⟨[], .refl _ _, fun _ => (Rat.mul_zero _).symm⟩
  | add _ _ ih jh =>
    obtain ⟨x, ex, hx⟩ := ih q
    obtain ⟨y, ey, hy⟩ := jh q
    refine ⟨x ++ y, .add ex ey, fun g => ?_⟩
    rw [project_read, read_append, ← project_read, ← project_read, hx, hy]
    exact (Rat.mul_add ..).symm
  | smul k _ ih =>
    obtain ⟨x, ex, hx⟩ := ih (q * k)
    exact ⟨x, ex, fun g => (hx g).trans (Rat.mul_assoc ..)⟩

theorem Faithful.impose (base : Faithful P φ) (lin : LinearOn f φ act)
    {n : Nat} {T : Table} (ok : Exact n (rows f φ D) T) (x y : List J) :
    (P.impose ((homogeneous act D).image f)).Equal x y ↔
      Equivalent (rows f φ D) (project φ x) (project φ y) := by
  constructor
  · intro h
    rw [ok.consequence]
    intro g model
    rw [project_read, project_read]
    refine read_equal _ ?_ h
    intro a b rule
    rw [← project_read, ← project_read]
    rcases rule with r | ⟨a,b,⟨d, hd, q, rfl, rfl⟩, rfl, rfl⟩
    · exact congrFun ((base a b).mp (.rule r)) g
    · rw [lin.project_scale, model _ (List.mem_map_of_mem hd), Rat.mul_zero]
      rfl
  · intro h
    obtain ⟨z, ez, hz⟩ := realise (P := P) lin h 1
    have old : P.Equal x (y ++ z) := by
      refine (base _ _).mpr (funext fun g => ?_)
      have v : eval (project φ z) g = 1 * (eval (project φ x) g - eval (project φ y) g) := hz g
      rw [project_read φ g (y ++ z), read_append, ← project_read, ← project_read]
      grind
    exact (old.weaken _).trans (by simpa using Presentation.Equal.add (.refl _ y) ez)

section General

variable {G : Type u} {X : Type v} {K : Group G} {A : RightAction K X} {H : G → Prop}
  {F : Fibres.{u,v,w} A H}

/-- Any complete system of rational coordinates at the representatives
can be used, including one in which a generator expands to many columns. -/
theorem mixed (E : Equations F) (C : Section A H) (S : IsSubgroup K H)
    (φ : AtSite F C → Row) (base : Faithful (reduced E C) φ)
    (act : Rat → Term F → Term F) (lin : LinearOn (send C) φ act)
    (D : List (List (Term F))) {n : Nat} {T : Table}
    (ok : Exact n (rows (send C) φ D) T) (x y : List (Term F)) :
    ((whole E).impose (homogeneous act D)).Equal x y ↔
      ∀ i, coeff (normal T (project φ (x.map (send C)))) i =
        coeff (normal T (project φ (y.map (send C)))) i := by
  rw [mixed_iff E C S, base.impose lin ok, ok.normal_iff]

end General
end Canon.Linear
