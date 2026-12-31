import Canon.FlagIncidence.Piece
import Canon.FlagIncidence.Quotient

/-!
# Comparing the two independent checks on the caller's pieces

The glued report gives a generating list for the piece with a sublist
for the kernel. Coverage gives two independently generated lists. Compare
subgroups in ambient coordinates, without identifying the lists.
-/

namespace Canon.Glued

open QuarticCheck

variable {n : Nat} {C : Side n} {M : Matching n} {g h : Move n}

/-- Conjugation by a piece symmetry preserves the pointwise kernel. -/
theorem kernel_normal (a : (piece M C).Fix g) (b : (kernel M C).Fix h) :
    (kernel M C).Fix (g.inv.mul (h.mul g)) := by
  obtain ⟨p, q⟩ := kernel_iff.mp b
  have sub := (piece M C).subgroup
  refine kernel_iff.mpr ⟨sub.mul (sub.mul a p) (sub.inv a), fun s hs => ?_⟩
  rw [Move.mul_apply, Move.mul_apply, q _ (legs_map a hs), Move.inv_apply_apply]

/-- Equality in the verifier's boundary image is kernel coset equality. -/
theorem effects_eq_iff (a : (piece M C).Fix g) (b : (piece M C).Fix h) :
    (onLegs n).act (legs M C) g = (onLegs n).act (legs M C) h ↔
      (kernel M C).Fix (h.inv.mul g) := by
  rw [kernel_iff]
  have sub := (piece M C).subgroup
  change (legs M C).map (fun s => g s) = (legs M C).map (fun s => h s) ↔ _
  rw [List.map_inj_left]
  refine ⟨fun e => ⟨sub.mul a (sub.inv b), fun s hs => ?_⟩, fun e s hs => ?_⟩
  · rw [Move.mul_apply, e s hs, Move.inv_apply_apply]
  · have eq := congrArg (fun x => h x) (e.2 s hs)
    rwa [Move.mul_apply, Move.apply_inv_apply] at eq

end Canon.Glued

namespace Canon.FlagIncidence

open QuarticCheck Glued Sparse Schreier

variable {n m : Nat} {C : Glued.Side n} {M : Matching n} {c d : Coverage.Certificate}

namespace Side

/-- Leg numbering is inherited from the same increasing list in both checks. -/
theorem legs_eq (M : Matching n) (C : Glued.Side n) :
    legs M C = (diagram C M).legs.map (embed C) := by
  rw [legs, flags_eq, List.filter_map, Diagram.legs]
  apply congrArg (List.map (embed C))
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  simp [active]

/-- The quotient on leg ranks has exactly the fibres of the verifier's
list of ambient effects. -/
theorem same_effect (a b : Symmetry M C) :
    (onLegs n).act (legs M C) (extend a) = (onLegs n).act (legs M C) (extend b) ↔
      a.onLeg = b.onLeg := by
  have inv : extend b.symm = (extend b).inv := (free M C).inv b
  rw [effects_eq_iff (extend_fix a) (extend_fix b), ← inv, ← extend_trans, kernel_extend,
    Transport.same_coset]

/-- The list of images of ambient legs in the glued checker is the
permutation of local leg ranks written in the original slot coordinates. -/
theorem effect_at (a : Symmetry M C) (r : Fin (diagram C M).legs.length) :
    ((onLegs n).act (legs M C) (extend a))[r.val]? =
      some (embed C ((diagram C M).numbering.inv (a.onLeg r)).val) := by
  change ((legs M C).map (fun s => extend a s))[r.val]? = _
  rw [legs_eq, List.map_map, List.getElem?_map, List.getElem?_eq_getElem r.isLt,
    Option.map_some, Function.comp_apply, extend_embed]
  simp only [Transport.onLeg, CycleSymmetry.Bij.trans, CycleSymmetry.Bij.symm,
    (diagram C M).numbering.left]
  rfl

end Side

/-- Both frame results, keeping the projected generators in certificate order. -/
structure PieceReplay (M : Matching n) (C : Glued.Side n) (c d : Coverage.Certificate) : Prop where
  free : Coverage.Verified (Side.diagram C M).graph c
  pinned : Coverage.Verified (Side.diagram C M).pin.graph d
  group : FrameResult (piece M C) ((Side.free M C).generators free) c.order
  kernelGroup : FrameResult (kernel M C) ((Side.pinned M C).generators pinned) d.order
  image : CycleSymmetry.Size (Effects M C) (c.order / d.order)
  product : c.order / d.order * d.order = c.order

/-- Start with a sparse check on a raw partial word equal to one side
of the split. Even the local degree is forced by the checked length. -/
theorem piece_frame_result {w : Array Nat} (ok : checkPiece m w c d)
    (same : (part M C).toArray = w) : m = Side.count C ∧ PieceReplay M C c d := by
  subst w
  obtain ⟨D, read, v, u, _⟩ := piece_exact ok
  have width := congrArg Array.size (readPiece_iff.mp read).2.2.2
  simp only [pieceWord_size, part, List.size_toArray, List.length_map, Side.flags_length] at width
  have eq := Nat.mul_left_cancel (by decide : 0 < 4) width
  subst m
  cases Option.some.inj (read.symm.trans (Side.read C M))
  have group := (Side.free M C).result v
  have pinned := (Side.pinned M C).result u
  obtain ⟨_, _, _, _, _, _, mul⟩ := piece_orders ok
  exact ⟨rfl, v, u, group, pinned, image_size group.group.card pinned.group.card mul, mul⟩

namespace PieceReplay

/-- Compare the realised leg permutations, all three orders and both generated
subgroups. The glued kernel list consists of the generators that the
kernel frame accepts. -/
structure Agreement (v : PieceReplay M C c d) (r : PieceReport n) : Prop where
  order : c.order = r.order
  kernelOrder : d.order = r.kernelOrder
  image : c.order / d.order = r.image
  boundary : ∀ p, Generated (Transport.legGroup (Side.diagram C M))
      ((checkedGenerators v.free).map Transport.onLeg) p ↔
    ∃ g, Generated (moves n) r.generators g ∧
      ∀ i : Fin (Side.diagram C M).legs.length, ((onLegs n).act (legs M C) g)[i.val]? =
        some (Side.embed C ((Side.diagram C M).numbering.inv (p i)).val)
  group : ∀ g, Generated (moves n) ((Side.free M C).generators v.free) g ↔
    Generated (moves n) r.generators g
  kernelGroup : ∀ g, Generated (moves n) ((Side.pinned M C).generators v.pinned) g ↔
    Generated (moves n) (r.pins M C) g

theorem agree (v : PieceReplay M C c d) {r : PieceReport n} (h : r.Correct M C) :
    v.Agreement r := by
  have a := v.group.group
  have b := v.kernelGroup.group
  refine ⟨a.size.unique h.group.size, b.size.unique h.pinned.size, Size.unique v.image h.image, ?_,
    fun g => (a.iff (piece M C).subgroup g).trans (h.group.iff (piece M C).subgroup g).symm,
    fun g => (b.iff (kernel M C).subgroup g).trans (h.pinned.iff (kernel M C).subgroup g).symm⟩
  intro p
  rw [image_generators v.free]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨Side.extend t, (h.group.iff (piece M C).subgroup _).mpr (Side.extend_fix t),
      Side.effect_at t⟩
  · rintro ⟨g, gen, effect⟩
    have fix := (h.group.iff (piece M C).subgroup g).mp gen
    refine ⟨Side.restrict fix, CycleSymmetry.Bij.ext fun i => ?_⟩
    have eq := Side.effect_at (Side.restrict fix) i
    rw [Side.extend_restrict, effect] at eq
    exact (Side.diagram C M).numbering.symm.inj
      (Subtype.ext (Side.embed_inj C (Option.some.inj eq.symm)))

end PieceReplay

/-- The two raw arrays come from the caller, independent of the closed
matching in the claim. An accepted glued check identifies that matching. -/
theorem gluing_agree {input : Input} {r : Glued.Claim n} {k : Nat} {e f : Coverage.Certificate}
    (checked : Glued.check input C r) (left : checkPiece m input.left.toArray c d)
    (right : checkPiece k input.right.toArray e f) :
    m = Side.count C ∧ k = Side.count (other C) ∧
    ∃ (l : PieceReplay r.input C c d) (s : PieceReplay r.input (other C) e f),
      l.Agreement r.left ∧ s.Agreement r.right := by
  have h := Glued.check_sound checked
  obtain ⟨a, l⟩ := piece_frame_result (M := r.input) (C := C) left
    (congrArg (fun i => i.left.toArray) h.supplied)
  obtain ⟨b, s⟩ := piece_frame_result (M := r.input) (C := other C) right
    (congrArg (fun i => i.right.toArray) h.supplied)
  exact ⟨a, b, l, s, l.agree h.left, s.agree h.right⟩

/-- The full and marked groups of an accepted claim are those of the two
sparse checks on the closed word. The claim is tied to that word only
through its split at the same prefix, which determines the matching. -/
theorem closed_agree {left : Nat} {input : Input} {r : Glued.Claim n} {w : Array Nat}
    (checked : Glued.check input (initial n left) r) (word : mateWord M = w)
    (same : split M (initial n left) = input)
    (full : checkQuartic n n w c) (cut : checkQuartic n left w d) :
    r.input = M ∧ c.order = r.full.order ∧ d.order = r.cut.order ∧
    ∃ (v : Coverage.Verified (quartic M).graph c) (u : Coverage.Verified (quartic M left).graph d),
      (∀ g, Generated (moves n) ((checkedGenerators v).map toMove) g ↔
        Generated (moves n) r.full.generators g) ∧
      (∀ g, Generated (moves n) ((checkedGenerators u).map toMove) g ↔
        Generated (moves n) r.cut.generators g) := by
  have h := Glued.check_sound checked
  have e : r.input = M := h.uniqueInput same
  subst e
  subst w
  obtain ⟨N, eq, v, a⟩ := whole_result full
  obtain ⟨_, P, eq', u, b⟩ := prefix_result cut
  cases Option.some.inj ((readMatching_iff.mpr eq).symm.trans (readMatching_iff.mpr rfl))
  cases Option.some.inj ((readMatching_iff.mpr eq').symm.trans (readMatching_iff.mpr rfl))
  exact ⟨rfl, a.group.size.unique h.full.size, b.group.size.unique h.cut.size, v, u,
    fun g => (a.group.iff (Glued.whole _).subgroup g).trans
      (h.full.iff (Glued.whole _).subgroup g).symm,
    fun g => (b.group.iff (Glued.marked _ _).subgroup g).trans
      (h.cut.iff (Glued.marked _ _).subgroup g).symm⟩

end Canon.FlagIncidence
