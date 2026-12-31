import Canon.Glued.Composition

/-! # Literal open relations and the checked closed expansion -/

namespace Canon.Glued.Descent.Bianchi

open Skeleton Coefficients QuarticCheck Matching Quartic.Compact Lean.Grind
open CycleSymmetry (Bij)

variable {n : Nat} {C : Side n} {M : Matching n} {v : Fin n}

abbrev PieceTerm (M : Matching n) (C : Side n) := Term (fibres M C)
abbrev pieceSpace (M : Matching n) (C : Side n) := Coefficients.whole (equations M C)

def plain (x : Position M C) (r : Rat) : PieceTerm M C := ⟨x, r, fun _ => 0⟩

def localMove (hv : C v = true) (p : Bij (Fin 4) (Fin 4)) : Relabel C :=
  ⟨within v p, fun u => by rw [within, build_on]; rfl, fun s hs => by
    have ne : vertex s ≠ v := fun h => by rw [h, hv] at hs; cases hs
    rw [← slot_eta s, within, build_slot, ite_eq_right ne]
    rfl⟩

def permute (x : Position M C) (hv : C v = true) (p : Bij (Fin 4) (Fin 4)) :=
  (action M C).act x (localMove hv p)

/-- A split-preserving permutation of an active quartet has exactly
its local parity as sign. -/
theorem signed_pair (x : Position M C) (hv : C v = true) (p : Bij (Fin 4) (Fin 4))
    (keep : splitOf (p 0) (p 1) = 0) (r : Rat) :
    (pieceSpace M C).Equal [plain x r]
      [plain (permute x hv p) (flip (splitOf (p 0) (p 2) == splitOf (p 0) (p 1) + 2) r)] := by
  refine .rule (Rule.carry (E := equations M C) (x := id) _ _
    ⟨localMove hv p, ⟨trivial, rfl⟩, ?_⟩)
  change Curvature.move (within v p) (r, fun _ => 0) = (_, fun _ => 0)
  rw [Curvature.move, parity_within]
  refine Prod.ext rfl (funext fun w => ?_)
  change (within v p).turn ((within v p).inv.on w) 0 = 0
  rw [within, build_turn]
  split
  · exact keep
  · rfl

def swapLast : Bij (Fin 4) (Fin 4) :=
  ⟨fun i => #v[0, 1, 3, 2] i, fun i => #v[0, 1, 3, 2] i, by decide, by decide⟩

theorem pair_relations (x : Position M C) (hv : C v = true) (r : Rat) :
    (pieceSpace M C).Equal [plain x r] [plain (permute x hv swapPair) (-r)] ∧
    (pieceSpace M C).Equal [plain x r] [plain (permute x hv swapLast) (-r)] ∧
    (pieceSpace M C).Equal [plain x r] [plain (permute x hv swapPairs) r] :=
  ⟨signed_pair x hv swapPair rfl r, signed_pair x hv swapLast rfl r, signed_pair x hv swapPairs rfl r⟩

private theorem spin_zero : spin (n := n) (fun _ => 0) = Move.one n := by
  refine Move.ext fun s => ?_
  rw [← slot_eta s, spin, build_slot, Move.one_apply]
  rfl

private theorem cyclic_term (x : Position M C) (hv : C v = true) (r : Rat) (k : Fin 3) :
    (pieceSpace M C).Equal [⟨x, r, put (fun _ => 0) v k⟩]
      [plain (permute x hv (turnBy k)) r] := by
  refine .rule (Rule.carry (E := equations M C) (x := id) _ _
    ⟨localMove hv (turnBy k), ⟨trivial, rfl⟩, ?_⟩)
  have z : put (n := n) (fun _ => 0) v 0 = fun _ => 0 := funext fun _ => by simp [put]
  have e : spin (put (fun _ => 0) v k) = within v (turnBy k) := by
    rw [spin_put, z, spin_zero]
    exact Move.ext fun _ => by simp
  change Curvature.move (within v (turnBy k)) (r, put (fun _ => 0) v k) = (r, fun _ => 0)
  rw [← e, Curvature.move, parity_spin, flip_false, spin_carry]

/-- These are the three actual slot orders abcd, acdb and adbc. -/
theorem cyclic_relation (x : Position M C) (hv : C v = true) (r : Rat) :
    (pieceSpace M C).Equal [plain x r, plain (permute x hv cycle) r,
      plain (permute x hv (cycle.trans cycle)) r] [] := by
  have z : put (n := n) (fun _ => 0) v 0 = fun _ => 0 := funext fun _ => by simp [put]
  have h := Presentation.Equal.rule (P := pieceSpace M C) (Rule.within (E := equations M C)
    (x := id) x _ _ (Local.cycle v hv (fun _ => 0) r 0 1 2 (by decide) (by decide) (by decide)))
  simp only [List.map_cons, List.map_nil, z] at h
  exact ((Presentation.Equal.refl (pieceSpace M C) [plain x r]).add
    ((cyclic_term x hv r 1).symm.add (cyclic_term x hv r 2).symm)).trans h

/-- After any legal reductions of the two caller pieces, the distributed
product still has precisely the checked ordinary coordinates. -/
theorem checked {input : Input} {r : Claim n} (v : Verified input C r)
    {a : List (PieceTerm r.input C)} {b : List (PieceTerm r.input (other C))}
    (ha : (pieceSpace r.input C).Equal [plain (base r.input C) 1] a)
    (hb : (pieceSpace r.input (other C)).Equal [plain (base r.input (other C)) 1] b)
    (F : Matching n → Rat) (hf : Curved F) :
    read (Curvature.eval F) ((pairing r.input C).total a b) =
      lsum r.basis fun z => z.2 * F (Quartic.Ordinary.contraction r.rep z.1) := by
  rw [← (Curvature.global_iff F).mpr hf _ _ ((pairing r.input C).respects ha hb),
    ← v.literal v.supplied F hf]
  change read (Curvature.eval F) [⟨join (base r.input C) (base r.input (other C)),
    (1 : Rat) * 1, splice C (fun _ => 0) (fun _ => 0)⟩] = _
  have z : splice C (fun _ => 0) (fun _ => 0) = fun _ => 0 := funext fun _ => by simp [splice]
  simp [join_base, Coefficients.read, Curvature.eval, Curvature.value, z, along, spin_zero, act_one]
  grind

/-- In particular both reductions can be the actual termwise projections
of the descent theorem, with independently chosen sections. -/
theorem reduced_checked {input : Input} {r : Claim n} (v : Verified input C r)
    (L : Section (action r.input C) (fun _ => True))
    (P : Section (action r.input (other C)) (fun _ => True))
    (F : Matching n → Rat) (hf : Curved F) :
    let a := [plain (base r.input C) 1]
    let b := [plain (base r.input (other C)) 1]
    read (Curvature.eval F) ((pairing r.input C).total
      ((a.map (send L)).map (forget L)) ((b.map (send P)).map (forget P))) =
      lsum r.basis fun z => z.2 * F (Quartic.Ordinary.contraction r.rep z.1) :=
  checked v (round_trip (equations _ _) L _) (round_trip (equations _ _) P _) F hf

end Canon.Glued.Descent.Bianchi
