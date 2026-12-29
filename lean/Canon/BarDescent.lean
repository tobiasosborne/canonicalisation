import Canon.Bar
import Canon.GaugeDescent

/-!
The bar classifier and the skeleton make the same decision. This theorem
does not impose a particular order on the rows or gauge coordinates.
-/

namespace Canon.Pointed.Bar

open Composition Chain Skeleton Lean.Grind Torus

variable {G X P : Type} {K : Group G} {A : RightAction K X} [IntModule P]
  {a b : X → G → G → P} {ω : G → G → G → P}

private theorem full : IsSubgroup K (fun _ => True) :=
  ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩

theorem twisted_iff :
    Coherent A ω a ↔ Twisted A (fun _ => True) ω a := by
  simp only [Coherent, Twisted, d₂, forall_const]
  constructor <;> intro c x g h k <;> have := c x g h k <;> grind

/-- On a free action every comparison at fixed ambient twist is positive.
There is an explicit witness that uses just the section square. -/
theorem free_witness (T : Section A (fun _ => True))
    (free : ∀ x g, A.act x g = x → g = K.one)
    (norm : Normalised K a) (c : Closed A (fun _ => True) a) :
    Solves A (fun _ => True) a (correction T a) := by
  have loops : OnLoops T a (fun _ _ => 0) := by
    intro r _
    refine ⟨rfl, ?_⟩
    intro g h hg _
    rw [free r g hg.2, (norm r h).1]
    grind
  have result := lift_exact T full c norm loops
  have eq : liftGauge T a (fun _ _ => 0) = correction T a := by
    funext x g
    unfold liftGauge
    grind
  exact eq ▸ result

variable [DecidableEq G] [DecidableEq X]

omit [DecidableEq X] in
theorem global_iff :
    (∃ u, ∀ x g h, b x g h = a x g h + d₁ A (lift₁ K u) x g h) ↔
      ∃ f, Solves A (fun _ => True) (fun x g h => b x g h - a x g h) f := by
  constructor
  · rintro ⟨u, h⟩
    refine ⟨lift₁ K u, fun x => ?_, ?_⟩
    · simp [lift₁, pin, allow₁]
    · intro x g k _ _
      dsimp only
      rw [h, d₁]
      grind
  · rintro ⟨f, hf⟩
    refine ⟨fun (x,g) => f x g, ?_⟩
    have e : lift₁ K (fun (x,g) => f x g) = f := by
      funext x g
      by_cases hg : g = K.one
      · simp [lift₁, pin, allow₁, hg, hf.1]
      · simp [lift₁, pin, allow₁, hg]
    intro x g h
    rw [e, d₁]
    have := hf.2 x g h trivial trivial
    grind

def asRows (f : X → G → G → P) : X × G × G → P := fun (x,g,h) => f x g h

/-- A direct normal form comparison by integer elimination is equivalent
to independent tests on the endomorphism groups of the representatives. -/
theorem classify_on_loops (T : Section A (fun _ => True))
    (roots : Roots P) (rs : Enum (X × G × G)) (cs : Enum (X × G))
    (ha : Coherent A ω a) (hb : Coherent A ω b)
    (na : Normalised K a) (nb : Normalised K b) :
    (plan rs cs (matrix₁ A)).normal roots (asRows a) =
      (plan rs cs (matrix₁ A)).normal roots (asRows b) ↔
      ∃ f, OnLoops T (fun x g h => b x g h - a x g h) f := by
  rw [classify, ← compare_iff T full (twisted_iff.mp ha) (twisted_iff.mp hb) na nb]
  exact global_iff

end Canon.Pointed.Bar
