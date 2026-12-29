import Canon.Blocks
import Canon.OpenBoundary

/-!
# Interpreting counted families as group actions

A representation owes a bijection between the labelled choices and
group elements, respecting the signed image. Under this hypothesis the
multiplicity is the order of the input stabiliser, with no freeness
assumption on the action on words.
-/

namespace Canon.Blocks

open Chain Composition

variable {X G : Type} {K : Group G} {A : RightAction K X} {H : G → Prop}
  {neg : G → Bool} {x : X} {xs : Family X} {a : Answer X}

def Realises (A : RightAction K X) (H : G → Prop) (neg : G → Bool)
    (x : X) (xs : Family X) : Prop :=
  ∃ gs : List G, gs.Nodup ∧ (∀ g, g ∈ gs ↔ H g) ∧
    xs.Perm (gs.map fun g => (A.act x g, neg g))

theorem Exact.action [LE X] [DecidableEq X] (h : Exact xs a) (sub : IsSubgroup K H)
    (real : Realises A H neg x xs) (char : ∀ g u, neg (K.mul g u) = (neg g ^^ neg u)) :
    HasOrder H a.total ∧ HasOrder (stabiliser A H x) a.mass ∧
    ∃ t kept, Coset.Exact A H x a.image t kept ∧ Coset.resultSign neg t kept = a.sign := by
  obtain ⟨gs, nd, mem, perm⟩ := real
  have total : HasOrder H a.total :=
    ⟨gs, nd, mem, (List.length_map _).symm.trans (perm.length_eq.symm.trans h.total)⟩
  have signs (b : Bool) : (∃ g, H g ∧ A.act x g = a.image ∧ neg g = b) ↔
      a.sign.allows b = true := by
    rw [← h.signs, perm.mem_iff]
    simp only [List.mem_map, Prod.mk.injEq, mem]
  obtain ⟨b, hb⟩ := h.attain
  obtain ⟨t, ht, eq, _⟩ := (signs b).mpr ((h.signs _).mp hb)
  have base : Open.Transport A H x a.image t := ⟨ht, eq⟩
  let fibre := gs.filter fun g => decide (A.act x g = a.image)
  let kept := fibre.map (K.mul · (K.inv t))
  have filter (g : G) : g ∈ fibre ↔ Open.Transport A H x a.image g := by
    simp [fibre, Open.Transport, mem]
  have length : fibre.length = a.mass := by
    have size := (perm.filter (fun u : X × Bool => decide (u.1 = a.image))).length_eq.symm.trans h.mass
    rw [List.filter_map, List.length_map] at size
    exact size
  have fixes (g : G) : g ∈ kept ↔ stabiliser A H x g := by
    rw [List.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ((filter _).mp hu).trans sub (base.inv sub)
    · intro hg
      exact ⟨K.mul g t, (filter _).mpr (Open.Transport.trans sub hg base),
        by rw [K.mul_assoc, K.mul_inv, K.mul_one]⟩
  have distinct : kept.Nodup :=
    List.pairwise_map.mpr ((List.Pairwise.filter _ nd).imp fun ne e =>
      ne (Open.cancel_right (K := K) (a := K.inv t) e))
  refine ⟨total, ⟨kept, distinct, fixes, (List.length_map _).trans length⟩, t, kept, ?_⟩
  have full : Schreier.Generated K kept = stabiliser A H x := by
    funext g
    apply propext
    exact ⟨fun h => Coset.generated_le (sub.stabiliser A x) (fun d => (fixes d).mp) h,
      fun hg => .gen ((fixes _).mpr hg)⟩
  have cert : Coset.Exact A H x a.image t kept := by
    refine ⟨⟨ht, eq, ?_⟩, ?_, full⟩
    · intro g hg
      exact h.least _ (perm.mem_iff.mpr (List.mem_map.mpr ⟨g, (mem _).mpr hg, rfl⟩))
    · intro g
      rw [full]
      constructor
      · intro hit
        obtain ⟨z, hz, e, _⟩ := (Open.left_torsor sub base g).mp hit
        exact ⟨z, hz, e⟩
      · rintro ⟨z, hz, rfl⟩
        exact Open.Transport.trans sub hz base
  refine ⟨cert, ?_⟩
  have compare (b) := (cert.signs char b).symm.trans (signs b)
  generalize Coset.resultSign neg t kept = s at *
  generalize a.sign = s' at *
  have p := compare true
  have q := compare false
  cases s <;> cases s' <;> simp_all [Sign.allows]

end Canon.Blocks
