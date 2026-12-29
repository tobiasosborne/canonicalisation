import Canon.Glued.Input

/-!
# Groups seen by a quartic cut

Both sides act in the same ambient slot set, fixing the other pointwise.
For a free boundary an internal symmetry need only send legs to legs.
Pinning every leg gives the kernel.
-/

namespace Canon.Glued
open Composition Chain QuarticCheck Matching

variable {n : Nat} {C : Side n} {M N : Matching n} {g h : Move n}

/-- This is preservation of the ordered cut, even when both sides agree. -/
def Preserves (C : Side n) (g : Move n) : Prop := ∀ v, C (g.on v) = C v

theorem Preserves.inv (p : Preserves C g) : Preserves C g.inv := fun v => by
  rw [← p (g.inv.on v), Move.on_on_inv]

theorem Preserves.mul (p : Preserves C g) (q : Preserves C h) : Preserves C (g.mul h) :=
  fun v => by rw [Move.on_mul, p, q]

theorem Preserves.other (p : Preserves C g) : Preserves (other C) g :=
  fun v => congrArg (!·) (p v)

theorem Preserves.slot (p : Preserves C g) (s : Slot n) : C (vertex (g s)) = C (vertex s) := by
  rw [Move.vertex_apply, p]

/-- Pull a cut forward along the vertex permutation. -/
def moveSide (g : Move n) (C : Side n) : Side n := fun v => C (g.inv.on v)

theorem moveSide_iff : moveSide g C = C ↔ Preserves C g := by
  constructor
  · intro e v
    have := congrFun e (g.on v)
    rwa [moveSide, Move.on_inv_on, eq_comm] at this
  · exact fun p => funext p.inv

theorem moveSide_mul (g h : Move n) (C : Side n) :
    moveSide (g.mul h) C = moveSide g (moveSide h C) := by
  have inv : (g.mul h).inv = h.inv.mul g.inv := Move.ext fun _ => rfl
  funext v
  rw [moveSide, inv, Move.on_mul]
  rfl

def whole (M : Matching n) : Frame n := ⟨M, M.invol, fun _ => 0, fun _ => false⟩

def marked (M : Matching n) (C : Side n) : Frame n :=
  ⟨M, M.invol, fun v => (C v).toNat, fun _ => false⟩

theorem whole_iff : (whole M).Fix g ↔ Maps g M M :=
  ⟨fun p => p.wire, fun h => ⟨h, fun _ => rfl, fun _ h => nomatch h⟩⟩

theorem marked_iff : (marked M C).Fix g ↔ Maps g M M ∧ Preserves C g := by
  constructor
  · intro p
    refine ⟨p.wire, fun v => ?_⟩
    have e : (C (g.on v)).toNat = (C v).toNat := p.colour v
    cases h₁ : C (g.on v) <;> cases h₂ : C v <;> simp_all
  · rintro ⟨f, p⟩
    exact ⟨f, fun v => congrArg Bool.toNat (p v), fun _ h => nomatch h⟩

/-- Colour every vertex with at least one pinned slot individually.
This strengthens the vertex search bound without changing the group. -/
def guarded (M : Matching n) (C : Side n) (pins : Slot n → Bool) : Frame n :=
  ⟨internal M C, internal_twice M C,
    fun v => if (List.finRange 4).any (fun i => pins (slot v i)) then v.val + 1 else 0, pins⟩

theorem guarded_iff {pins : Slot n → Bool} : (guarded M C pins).Fix g ↔
    (∀ s, internal M C (g s) = g (internal M C s)) ∧ (∀ s, pins s = true → g s = s) := by
  refine ⟨fun p => ⟨p.wire, p.pin⟩, fun ⟨wire, pin⟩ => ⟨wire, ?_, pin⟩⟩
  let seen (v : Fin n) := (List.finRange 4).any fun i => pins (slot v i)
  have fixed (v : Fin n) (h : seen v = true) : g.on v = v := by
    obtain ⟨i, _, hi⟩ := List.any_eq_true.mp h
    simpa using congrArg vertex (pin _ hi)
  intro v
  by_cases e : g.on v = v
  · rw [e]
  · have a : seen v ≠ true := fun h => e (fixed _ h)
    have b : seen (g.on v) ≠ true := fun h => e (g.on_inj (fixed _ h))
    change (if seen (g.on v) then (g.on v).val + 1 else 0) = (if seen v then v.val + 1 else 0)
    rw [ite_eq_right a, ite_eq_right b]

/-- An open piece, embedded by the identity off its side. -/
def piece (M : Matching n) (C : Side n) := guarded M C fun s => !C (vertex s)

/-- The subgroup fixing every leg. -/
def kernel (M : Matching n) (C : Side n) := guarded M C fun s =>
  !C (vertex s) || !C (vertex (M s))

theorem piece_iff : (piece M C).Fix g ↔
    (∀ s, internal M C (g s) = g (internal M C s)) ∧
    (∀ s, C (vertex s) = false → g s = s) := by
  simp only [piece, guarded_iff, Bool.not_eq_true']

theorem kernel_iff : (kernel M C).Fix g ↔
    (piece M C).Fix g ∧ ∀ s ∈ legs M C, g s = s := by
  simp only [kernel, guarded_iff, piece_iff, Bool.or_eq_true, Bool.not_eq_true', mem_legs]
  grind

theorem side_of_piece (p : (piece M C).Fix g) : Preserves C g := by
  have fixed (v : Fin n) (hv : C v = false) : g.on v = v := by
    rw [Move.on, (piece_iff.mp p).2 _ (by rwa [vertex_slot]), vertex_slot]
  intro v
  cases h : C v with
  | false => rw [fixed v h, h]
  | true =>
    cases h' : C (g.on v) with
    | true => rfl
    | false => exact absurd (g.on_inj (fixed _ h')) (by intro e; rw [e, h] at h'; cases h')

theorem external_fixed (p : (piece M C).Fix g) : ∀ s, C (vertex s) = false → g s = s :=
  (piece_iff.mp p).2

theorem legs_map (p : (piece M C).Fix g) {s : Slot n} (hs : s ∈ legs M C) : g s ∈ legs M C := by
  obtain ⟨left, right⟩ := mem_legs.mp hs
  have hit := ((side_of_piece p).slot s).trans left
  refine mem_legs.mpr ⟨hit, Bool.eq_false_iff.mpr fun e => ?_⟩
  exact internal_eq.mpr ⟨hit, e⟩ ((piece_iff.mp p).1 s |>.trans
    (congrArg (fun x => g x) (by simp [internal, right])))

theorem on_internal (p : (piece M C).Fix g) {s : Slot n}
    (hs : C (vertex s) = true) (ht : C (vertex (M s)) = true) : M (g s) = g (M s) := by
  have h := (piece_iff.mp p).1 s
  rw [show internal M C s = M s by simp [internal, hs, ht]] at h
  have ne : internal M C (g s) ≠ g s := fun e => M.ne s (g.inj (h.symm.trans e))
  have ok := internal_eq.mp ne
  rw [internal, ok.1, ok.2] at h
  exact h

/-- Any kernel element extends over the attachment by the identity.
An arbitrary piece symmetry need not extend. -/
theorem kernel_marked (p : (kernel M C).Fix g) : (marked M C).Fix g := by
  obtain ⟨q, fixed⟩ := kernel_iff.mp p
  have stays := side_of_piece q
  refine marked_iff.mpr ⟨fun s => ?_, stays⟩
  have here (s : Slot n) (hs : C (vertex s) = true) : M (g s) = g (M s) := by
    cases ht : C (vertex (M s)) with
    | true => exact on_internal q hs ht
    | false => rw [fixed s (mem_legs.mpr ⟨hs, ht⟩), external_fixed q _ ht]
  cases hs : C (vertex s) with
  | true => exact here s hs
  | false =>
    cases ht : C (vertex (M s)) with
    | false => rw [external_fixed q _ hs, external_fixed q _ ht]
    | true =>
      have here' := here (M s) ht
      rw [M.invol] at here'
      rw [← here', M.invol]

end Canon.Glued
