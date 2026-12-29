import Canon.FlagIncidence.Iso
import Canon.QuarticCheck.Count
import Canon.SparseOrder

/-!
# Lifting a sparse generator list

Sparse search uses forward words of arrays. The group library also
allows inverses. Finiteness is needed only to prove that these two
descriptions agree. No group listing is used to lift the generators.
-/

namespace Canon.FlagIncidence

open Sparse Sparse.Coverage
open CycleSymmetry (Bij Size)

variable {k n f : Nat} {D : Diagram k n f} {gs : List Count.Gen}

/-- The two permutations determine an automorphism. -/
theorem finite (D : Diagram k n f) : ∃ r, Size (Transport D D) r := by
  let encode (t : Transport D D) := (t.vertex, t.flag)
  have inj : Function.Injective encode := by
    intro t u e
    have h := Prod.mk.inj e
    exact Transport.ext (fun v => by rw [h.1]) (fun i => by rw [h.2])
  obtain ⟨xs, _, _, size⟩ := QuarticCheck.Size.sub
    (CycleSymmetry.Size.prod (CycleSymmetry.permutation_order n) (CycleSymmetry.permutation_order f))
    (fun p => ∃ t, encode t = p)
  refine ⟨xs.length, CycleSymmetry.Size.via ?_ size⟩
  exact
    { toFun t := ⟨encode t, t, rfl⟩
      inv p := Classical.choose p.property
      left t := inj (Classical.choose_spec (show ∃ u, encode u = encode t from ⟨t, rfl⟩))
      right p := Subtype.ext (Classical.choose_spec p.property) }

private def regular (D : Diagram k n f) :
    Composition.RightAction (Transport.group D) (Transport D D) where
  act := Transport.trans
  act_one _ := rfl
  act_mul _ _ _ := rfl

variable (valid : ∀ a ∈ gs, Iso D.graph D.graph (Count.act a))

/-- Lift the actual arrays in order, preserving repetitions. -/
def liftGenerators : List (Transport D D) :=
  gs.attach.map fun a => ofIso (valid _ a.property)

theorem lift_mem {a : Count.Gen} (ha : a ∈ gs) :
    ofIso (valid a ha) ∈ liftGenerators valid :=
  List.mem_map.mpr ⟨⟨a, ha⟩, List.mem_attach .., rfl⟩

/-- Composition of graph generators gives an isomorphism even before
any completeness or order claim has been checked. -/
theorem generated_iso {p : Nat → Nat} (h : Count.Generated gs p)
    (ok : ∀ a ∈ gs, Iso D.graph D.graph (Count.act a)) : Iso D.graph D.graph p := by
  induction h with
  | one => exact .refl _
  | step _ mem ih => exact ih.trans (ok _ mem)

/-- A positive graph word and its typed lift agree at every real index.
Conversely group inverses add no points to this finite orbit. -/
theorem generated_iff (t : Transport D D) :
    Schreier.Generated (Transport.group D) (liftGenerators valid) t ↔
      ∃ p, Count.Generated gs p ∧ ∀ x, x < n + f → t.push x = p x := by
  constructor
  · intro ht
    classical
    obtain ⟨_, fin⟩ := finite D
    obtain ⟨xs, nd, mem, _⟩ := QuarticCheck.Size.sub fin
      (fun u => ∃ p, Count.Generated gs p ∧ ∀ x, x < n + f → u.push x = p x)
    have root : Transport.refl D ∈ xs :=
      (mem _).mpr ⟨id, .one, fun x _ => congrFun (Transport.push_refl D) x⟩
    refine (mem _).mp (Schreier.closed_act (A := regular D) nd ?_ ht _ root)
    intro u hu a ha
    obtain ⟨p, hp, eq⟩ := (mem _).mp hu
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    refine (mem _).mpr ⟨_, hp.step b.property, fun x hx => ?_⟩
    change (u.trans (ofIso (valid _ b.property))).push x = _
    rw [Transport.push_trans, Function.comp_apply, ofIso_push _ _ (u.inside hx), eq x hx]
    rfl
  · rintro ⟨p, hp, h⟩
    induction hp generalizing t with
    | one =>
      have e : t = .refl D := Transport.faithful fun x hx =>
        (h x hx).trans (congrFun (Transport.push_refl D).symm x)
      rw [e]
      exact .one
    | @step p a hp ha ih =>
      have iso := generated_iso hp valid
      have e : t = (ofIso iso).trans (ofIso (valid a ha)) := by
        apply Transport.faithful
        intro x hx
        rw [h x hx, Transport.push_trans, Function.comp_apply, Function.comp_apply,
          ofIso_push _ _ ((ofIso iso).inside hx), ofIso_push iso x hx]
      rw [e]
      exact .mul (ih _ (ofIso_push iso)) (.gen (lift_mem valid ha))

/-- Completeness of the graph list transfers in both directions. -/
theorem full_iff :
    (∀ t, Schreier.Generated (Transport.group D) (liftGenerators valid) t) ↔
      ∀ p, Iso D.graph D.graph p ↔
        ∃ q, Count.Generated gs q ∧ ∀ x, x < D.graph.n → p x = q x := by
  simp only [D.graph_n]
  constructor
  · intro full p
    constructor
    · intro a
      obtain ⟨q, hq, eq⟩ := (generated_iff valid _).mp (full (ofIso a))
      exact ⟨q, hq, fun x hx => (ofIso_push a x hx).symm.trans (eq x hx)⟩
    · rintro ⟨q, hq, eq⟩
      exact (ofIso (generated_iso hq valid)).iso_of_agree fun x hx =>
        (ofIso_push _ x hx).trans (eq x hx).symm
  · exact fun full t => (generated_iff valid t).mpr ((full t.push).mp t.iso)

/-- An exact table length is needed only to compare functions outside the graph. -/
theorem generated_push_iff (good : Count.Good gs (n + f)) (t : Transport D D) :
    Schreier.Generated (Transport.group D) (liftGenerators valid) t ↔
      Count.Generated gs t.push := by
  rw [generated_iff]
  refine ⟨?_, fun h => ⟨_, h, fun _ _ => rfl⟩⟩
  rintro ⟨p, hp, eq⟩
  have e : t.push = p := by
    funext x
    by_cases h : x < n + f
    · exact eq x h
    · rw [t.outside (by omega), hp.outside good (by omega)]
  rwa [e]

/-- The two generated groups have the same order, even for an incomplete
list. The inverse reads a verified graph map without enumerating the group. -/
def generatedBij (good : Count.Good gs (n + f)) :
    Bij {t // Schreier.Generated (Transport.group D) (liftGenerators valid) t}
      {p // Count.Generated gs p} where
  toFun t := ⟨t.val.push, (generated_push_iff valid good _).mp t.property⟩
  inv p := ⟨ofIso (generated_iso p.property valid), (generated_iff valid _).mpr
    ⟨p.val, p.property, ofIso_push _⟩⟩
  left _ := Subtype.ext (Transport.faithful (ofIso_push _))
  right p := by
    apply Subtype.ext
    funext x
    by_cases h : x < n + f
    · exact ofIso_push _ x h
    · exact ((ofIso (generated_iso p.property valid)).outside (by omega)).trans
        (p.property.outside good (by omega)).symm

/-- Every checked sparse lower bound counts distinct diagram automorphisms
in the lifted subgroup. A lower bound alone gives no completeness claim. -/
theorem lift_bound (good : Count.Good gs (n + f)) {s : Nat} (h : Count.AtLeast gs s) :
    ∃ b : Fin s → Transport D D, Function.Injective b ∧
      ∀ i, Schreier.Generated (Transport.group D) (liftGenerators valid) (b i) := by
  obtain ⟨a, gen, inj⟩ := h
  let b (i : Fin s) := (generatedBij valid good).inv ⟨a i, gen i⟩
  refine ⟨fun i => (b i).val, fun i j e => inj i j ?_, fun i => (b i).property⟩
  exact congrArg Subtype.val ((generatedBij valid good).symm.inj (Subtype.ext e))

end Canon.FlagIncidence
