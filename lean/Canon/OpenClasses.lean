import Canon.CycleSymmetry
import Canon.OpenCheck

/-!
# Complete lists of gluings from accepted certificates

Each accepted certificate reports the size of one class. Classes with distinct
least words are disjoint. If their sizes add up to the number of allowed
gluings, the list is complete. The program that proposed the list plays no
part in this argument.
-/

namespace Canon.Open

open Composition Chain Embedding CosetCheck
open Schreier (Generated InOrbit)

/-! ## Orbits seen through an injective code -/

theorem order_of_code {α β : Type} {code : α → β} (inj : Function.Injective code)
    {P : α → Prop} {k : Nat} (h : HasOrder (fun w => ∃ f, P f ∧ code f = w) k) :
    HasOrder P k := by
  obtain ⟨ys, distinct, mem, rfl⟩ := h
  have lift : ∀ ys : List β, (∀ w ∈ ys, ∃ f, P f ∧ code f = w) →
      ∃ xs : List α, xs.map code = ys ∧ ∀ f ∈ xs, P f := by
    intro ys
    induction ys with
    | nil => exact fun _ => ⟨[], rfl, by simp⟩
    | cons w ys ih =>
      intro all
      obtain ⟨f, hf, rfl⟩ := all w (.head _)
      obtain ⟨xs, rfl, hxs⟩ := ih fun w hw => all w (.tail _ hw)
      exact ⟨f :: xs, rfl, List.forall_mem_cons.mpr ⟨hf, hxs⟩⟩
  obtain ⟨xs, rfl, hxs⟩ := lift ys fun w hw => (mem w).mp hw
  refine ⟨xs, ?_, fun f => ⟨hxs f, fun hf => ?_⟩, List.length_map _ |>.symm⟩
  · exact (List.pairwise_map.mp distinct).imp fun ne eq => ne (congrArg code eq)
  · obtain ⟨f', hf', eq⟩ := List.mem_map.mp ((mem _).mpr ⟨f, hf, rfl⟩)
    exact inj eq ▸ hf'

section Exhaust

variable {G F : Type} {K : Group G} {n m : Nat} {φ : Hom K (group n m)} {S : List G}
  {A : RightAction K F} {code : F → CosetBound.Words n m}

/-- A certificate for the word of an object counts the class of that object. -/
theorem orbit_size (inj : Function.Injective code)
    (moves : ∀ f g, code (A.act f g) = (validWordAction n m).act (code f) (φ.map g))
    {f : F} {c : CosetCheck.Claim n m} {a : Counts}
    (v : CosetCheck.Verified (problem φ S (code f).val) c a) :
    HasOrder (InOrbit A f S) a.orbit := by
  refine order_of_code inj ?_
  have same : (fun w => ∃ f', InOrbit A f S f' ∧ code f' = w) =
      InOrbit (validWordAction n m) (code f) (encodeAll v.valid.2) := by
    funext w
    apply propext
    have allowed : ∀ b, Generated (group n m) (encodeAll v.valid.2) b ↔
        φ.Image (Generated K S) b := fun b => iff_of_eq (congrFun (allowed_eq v.valid) b)
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨φ.map g, (allowed _).mpr ⟨g, hg, rfl⟩, (moves f g).symm⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨g, hg, rfl⟩ := (allowed b).mp hb
      exact ⟨_, ⟨g, hg, rfl⟩, moves f g⟩
  rw [same]
  exact v.orbit

/-- A representative with its accepted claim and counts. -/
structure Entry (F : Type) (n m : Nat) where
  object : F
  claim : CosetCheck.Claim n m
  counts : Counts

/-- A list of accepted representatives with distinct least words is complete
once its certified sizes add up. Each allowed object is in exactly one class. -/
theorem classes_exhaust (inj : Function.Injective code)
    (moves : ∀ f g, code (A.act f g) = (validWordAction n m).act (code f) (φ.map g))
    {P : F → Prop} {total : Nat} (whole : HasOrder P total)
    (closed : ∀ f g, P f → Generated K S g → P (A.act f g))
    {reps : List (Entry F n m)} (inside : ∀ r ∈ reps, P r.object)
    (checked : ∀ r ∈ reps,
      CosetCheck.Verified (problem φ S (code r.object).val) r.claim r.counts)
    (distinct : reps.Pairwise fun r s => r.claim.image ≠ s.claim.image)
    (mass : (reps.map fun r => r.counts.orbit).sum = total) {f : F} (hf : P f) :
    ∃ r ∈ reps, InOrbit A r.object S f ∧
      ∀ s ∈ reps, InOrbit A s.object S f → s.claim.image = r.claim.image := by
  have shared : ∀ r ∈ reps, ∀ s ∈ reps, ∀ y, InOrbit A r.object S y → InOrbit A s.object S y →
      s.claim.image = r.claim.image := by
    rintro r hr s hs y ⟨g, hg, rfl⟩ ⟨h, hh, eq⟩
    refine (same_image_iff (checked s hs) (checked r hr)).mpr ⟨K.mul h (K.inv g), .mul hh (.inv hg), ?_⟩
    show (validWordAction n m).act (code s.object) (φ.map _) = code r.object
    rw [← moves, ← A.act_mul, eq, A.act_mul, K.mul_inv, A.act_one]
  obtain ⟨p, hp, reach⟩ := mass_covers (R := fun f => InOrbit A f S)
    (reps := reps.map fun r => (r.object, r.counts.orbit)) whole
    (by
      intro p hp
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
      exact orbit_size inj moves (checked r hr))
    (by
      rintro p hp y ⟨g, hg, rfl⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
      exact closed _ _ (inside r hr) hg)
    (by
      refine List.pairwise_map.mpr (distinct.imp_of_mem fun hr hs ne y hy hy' => ?_)
      exact ne (shared _ hs _ hr y hy' hy))
    (by rw [List.map_map]; exact mass) f hf
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
  exact ⟨r, hr, reach, fun s hs hy => shared r hr s hs f reach hy⟩

end Exhaust

/-! ## Marked gluings -/

section Gluing

variable {e e' h h' : Nat} {ν : Perm (e + e')}

/-- Accepted gluing certificates with distinct least words and the right total
size list every allowed gluing of two fixed pieces up to marked equivalence. -/
theorem gluings_exhaust {S : List (SignedPerm e h)} {S' : List (SignedPerm e' h')}
    {P : Matching e e' → Prop} {total : Nat} (whole : HasOrder P total)
    (closed : ∀ f a, P f → Both (Generated (group e h) S) (Generated (group e' h') S') a →
      P ((Matching.action h h').act f a))
    {reps : List (Entry (Matching e e') (e + e') (e + e' + 1 + h + h'))}
    (inside : ∀ r ∈ reps, P r.object)
    (checked : ∀ r ∈ reps, CosetCheck.Verified (problem (gluing ν h h')
      (pairGenerators (group e h) (group e' h') S S')
      (gluingWord ν h h' r.object)) r.claim r.counts)
    (distinct : reps.Pairwise fun r s => r.claim.image ≠ s.claim.image)
    (mass : (reps.map fun r => r.counts.orbit).sum = total) {f : Matching e e'} (hf : P f) :
    ∃ r ∈ reps, ∃ a, Both (Generated (group e h) S) (Generated (group e' h') S') a ∧
      (Matching.action h h').act r.object a = f := by
  have both := pair_generated (K := group e h) (K' := group e' h') S S'
  obtain ⟨r, hr, ⟨a, ha, eq⟩, _⟩ := classes_exhaust (φ := gluing ν h h')
    (A := Matching.action h h') (code := Matching.word ν h h') word_injective word_moves whole
    (fun f a hf ha => closed f a hf (both ▸ ha)) inside checked distinct mass hf
  exact ⟨r, hr, a, both ▸ ha, eq⟩

/-! ## Complete gluings of boundaries with one type -/

/-- Every leg on both sides is joined. -/
def Matching.Complete (f : Matching e e') : Prop :=
  (∀ i, (f.right i).isSome) ∧ ∀ j, (f.left j).isSome

theorem Matching.Complete.act {f : Matching e e'} (hf : f.Complete)
    (a : SignedPerm e h × SignedPerm e' h') : ((Matching.action h h').act f a).Complete := by
  constructor
  · intro i
    simpa [Matching.action, matchings] using hf.1 _
  · intro j
    simpa [Matching.action, matchings] using hf.2 _

/-- There are `n!` complete gluings of `n` legs to `n` legs. -/
theorem complete_count (n : Nat) :
    HasOrder (Matching.Complete (e := n) (e' := n)) (CycleSymmetry.factorial n) := by
  obtain ⟨E⟩ := CycleSymmetry.permutation_order n
  let join (b : CycleSymmetry.Bij (Fin n) (Fin n)) : Matching n n :=
    { right := fun i => some (b i)
      left := fun j => some (b.inv j)
      partner := by
        intro i j
        simp only [Option.some.injEq]
        exact ⟨fun eq => eq ▸ b.left i, fun eq => eq ▸ b.right j⟩ }
  have inj : Function.Injective fun k => join (E.inv k) := by
    intro k l eq
    have same : E.inv k = E.inv l := CycleSymmetry.Bij.ext fun i =>
      Option.some.inj (congrFun (congrArg Matching.right eq) i)
    rw [← E.right k, ← E.right l, same]
  refine ⟨List.ofFn fun k => join (E.inv k), ?_, fun f => ?_, List.length_ofFn⟩
  · rw [List.Nodup, List.pairwise_iff_getElem]
    intro k l hk hl lt eq
    simp only [List.getElem_ofFn] at eq
    exact absurd (congrArg Fin.val (inj eq)) (Nat.ne_of_lt lt)
  · rw [List.mem_ofFn]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    · rintro ⟨right, left⟩
      let b : CycleSymmetry.Bij (Fin n) (Fin n) :=
        { toFun := fun i => (f.right i).get (right i)
          inv := fun j => (f.left j).get (left j)
          left := fun i => Option.get_of_eq_some _ ((f.partner _ _).mp (Option.some_get _).symm)
          right := fun j => Option.get_of_eq_some _ ((f.partner _ _).mpr (Option.some_get _).symm) }
      refine ⟨E b, ?_⟩
      rw [E.left]
      exact Matching.ext (funext fun i => Option.some_get _)

/-- For complete gluings of one type the certified sizes must add up to `n!`. -/
theorem complete_gluings_exhaust {n : Nat} {ν : Perm (n + n)} {S : List (SignedPerm n h)}
    {S' : List (SignedPerm n h')}
    {reps : List (Entry (Matching n n) (n + n) (n + n + 1 + h + h'))}
    (inside : ∀ r ∈ reps, r.object.Complete)
    (checked : ∀ r ∈ reps, CosetCheck.Verified (problem (gluing ν h h')
      (pairGenerators (group n h) (group n h') S S')
      (gluingWord ν h h' r.object)) r.claim r.counts)
    (distinct : reps.Pairwise fun r s => r.claim.image ≠ s.claim.image)
    (mass : (reps.map fun r => r.counts.orbit).sum = CycleSymmetry.factorial n)
    {f : Matching n n} (hf : f.Complete) :
    ∃ r ∈ reps, ∃ a, Both (Generated (group n h) S) (Generated (group n h') S') a ∧
      (Matching.action h h').act r.object a = f :=
  gluings_exhaust (complete_count n) (fun _ a hf _ => hf.act a) inside checked distinct mass hf

end Gluing

namespace Examples

/-- One accepted class of size two accounts for both ways to join two
antisymmetric pairs. -/
theorem one_class (f : Matching 2 2) (hf : f.Complete) :
    ∃ a, Both (Generated (group 2 1) (swap true)) (Generated (group 2 1) (swap true)) a ∧
      (Matching.action 1 1).act parallel a = f := by
  obtain ⟨c, v, _⟩ := counts_verified open_antisymmetry.2.2
  obtain ⟨r, hr, a, ha, eq⟩ := complete_gluings_exhaust
    (reps := [⟨parallel, c, ⟨4, 2⟩⟩]) (ν := interleaved)
    (by simp [parallel, Matching.Complete])
    (fun r hr => by cases List.mem_singleton.mp hr; exact v) (by simp)
    (by simp [Counts.orbit, CycleSymmetry.factorial]) hf
  cases List.mem_singleton.mp hr
  exact ⟨a, ha, eq⟩

end Examples

end Canon.Open
