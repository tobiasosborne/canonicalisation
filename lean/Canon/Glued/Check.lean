import Canon.Glued.Canonical
import Canon.Glued.Literal

/-!
# One checker for a gluing, its stabilisers and all its readings

The trusted caller input contains only the two partial wirings and the
joining. All other fields, including the closed mate word, are claims.
-/

namespace Canon.Glued

open QuarticCheck Matching Quartic.Compact
open CycleSymmetry (Size)

variable {n : Nat} {C : Side n} {M N : Matching n} {t : Move n}

/-- Slot permutations are pushforwards, in the coordinates of the caller.
Extend permutations of a piece by the identity off its side. -/
structure GroupReport (n : Nat) where
  order : Nat
  generators : List (Move n)

structure PieceReport (n : Nat) extends GroupReport n where
  image : Nat
  kernelOrder : Nat

structure Signs where
  alternating : Sign
  exchange : Sign
  markedAlternating : Sign
  markedExchange : Sign
  mixed : Sign

structure Claim (n : Nat) where
  input : Matching n
  rep : Matching n
  transport : Move n
  full : GroupReport n
  cut : GroupReport n
  left : PieceReport n
  right : PieceReport n
  orbit : Nat
  placements : Nat
  matchings : Nat
  signs : Signs
  basis : Terms

namespace GroupReport

def Correct (r : GroupReport n) (D : Frame n) :=
  Exact (moves n) D.Fix r.generators r.order

/-- Check the chain in the order of the transported flags. -/
def check (r : GroupReport n) (D : Frame n) (t : Move n) : Bool :=
  D.check ((List.finRange n).map t.inv.on)
    ((List.finRange (4 * n)).map fun s => t.inv s) r.generators == some r.order

theorem sound {r : GroupReport n} {D : Frame n} (ok : r.check D t = true) : r.Correct D := by
  apply D.check_exact _ _ (beq_iff_eq.mp ok)
  · exact fun v => (finRange_perm (f := t.inv.on) (fun _ _ => t.inv.on_inj)).mem_iff.mpr
      (List.mem_finRange v)
  · exact fun s => (finRange_perm (f := fun s => t.inv s) (fun _ _ => t.inv.inj)).mem_iff.mpr
      (List.mem_finRange s)

end GroupReport

namespace PieceReport

/-- Start with vertices incident to a leg. -/
def base (M : Matching n) (C : Side n) :=
  let exposed := fun v => (List.finRange 4).any fun i => !C (vertex (M (slot v i)))
  (List.finRange n).filter exposed ++ (List.finRange n).filter (fun v => !exposed v)

theorem mem_base (M : Matching n) (C : Side n) (v : Fin n) : v ∈ base M C := by
  simp only [base, List.mem_append, List.mem_filter, List.mem_finRange, true_and,
    Bool.not_eq_true']
  exact (show ∀ b : Bool, b = true ∨ b = false by decide) _

def pins (r : PieceReport n) (M : Matching n) (C : Side n) :=
  r.generators.filter (kernel M C).accepts

def check (r : PieceReport n) (M : Matching n) (C : Side n) : Bool :=
  let vs := base M C
  let fs := List.finRange (4 * n)
  r.image * r.kernelOrder == r.order &&
    (piece M C).check vs fs r.generators == some r.order &&
    (kernel M C).check vs fs (r.pins M C) == some r.kernelOrder

structure Correct (r : PieceReport n) (M : Matching n) (C : Side n) : Prop where
  group : r.toGroupReport.Correct (piece M C)
  pinned : Exact (moves n) (kernel M C).Fix (r.pins M C) r.kernelOrder
  image : Size (Effects M C) r.image

theorem sound {r : PieceReport n} (ok : r.check M C = true) : r.Correct M C := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at ok
  have full := (piece M C).check_exact (mem_base M C) List.mem_finRange ok.1.2
  have pinned := (kernel M C).check_exact (mem_base M C) List.mem_finRange ok.2
  exact ⟨full, pinned, image_size full.card pinned.card ok.1.1⟩

end PieceReport

namespace Signs

def check (s : Signs) (C : Side n) (t : Move n) (full cut : GroupReport n) : Bool :=
  s.alternating == reading full.generators t parity &&
  s.exchange == reading full.generators t Glued.exchange &&
  s.markedAlternating == reading cut.generators t parity &&
  s.markedExchange == reading cut.generators t Glued.exchange &&
  s.mixed == reading cut.generators t (selected C)

structure Correct (s : Signs) (M : Matching n) (C : Side n) (t : Move n) : Prop where
  alternating : Signed (whole M).Fix t parity s.alternating
  exchange : Signed (whole M).Fix t Glued.exchange s.exchange
  markedAlternating : Signed (marked M C).Fix t parity s.markedAlternating
  markedExchange : Signed (marked M C).Fix t Glued.exchange s.markedExchange
  mixed : Signed (marked M C).Fix t (selected C) s.mixed

theorem sound {s : Signs} {full cut : GroupReport n}
    (a : full.Correct (whole M)) (b : cut.Correct (marked M C))
    (ok : s.check C t full cut = true) : s.Correct M C t := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨e, f⟩, h⟩, i⟩, j⟩ := ok
  constructor
  · rw [e]; exact reading_exact (whole M).subgroup a _ fun _ _ _ => parity_mul _ _
  · rw [f]; exact reading_exact (whole M).subgroup a _ fun _ _ _ => exchange_mul _ _
  · rw [h]; exact reading_exact (marked M C).subgroup b _ fun _ _ _ => parity_mul _ _
  · rw [i]; exact reading_exact (marked M C).subgroup b _ fun _ _ _ => exchange_mul _ _
  · rw [j]; exact reading_exact (marked M C).subgroup b _ (selected_character C M)

end Signs

/-- Replay against the independently supplied pieces and joining. -/
def check (input : Input) (C : Side n) (r : Claim n) : Bool :=
  split r.input C == input &&
    allFin (4 * n) (fun s => r.rep (r.transport s) == r.transport (r.input s)) &&
    r.orbit * r.full.order == moveCount n &&
    r.placements * r.cut.order == r.full.order &&
    r.matchings * r.cut.order == r.left.order * r.right.order &&
    r.full.check (whole r.input) r.transport &&
    r.cut.check (marked r.input C) r.transport &&
    r.left.check r.input C && r.right.check r.input (other C) &&
    r.signs.check C r.transport r.full r.cut &&
    canonicalCheck r.rep (r.full.generators.map (conjugate r.transport)) &&
    curvatureCheck r.full.generators r.transport r.basis

/-- All conclusions refer to the same closed matching, transport and cut. -/
structure Verified (input : Input) (C : Side n) (r : Claim n) : Prop where
  supplied : split r.input C = input
  path : Maps r.transport r.input r.rep
  canonical : Canonical r.rep
  full : r.full.Correct (whole r.input)
  cut : r.cut.Correct (marked r.input C)
  left : r.left.Correct r.input C
  right : r.right.Correct r.input (other C)
  orbit : Size {N // Same r.input N} r.orbit
  placements : Size (Placements r.input C) r.placements
  matchings : Size (Matchings r.input C) r.matchings
  signs : r.signs.Correct r.input C r.transport
  basis : Quartic.Ordinary.Basis r.rep (r.basis.map Prod.fst)
  reduction : Reduction r.rep r.transport r.basis

variable {input : Input} {r q : Claim n}

theorem check_sound (ok : check input C r = true) : Verified input C r := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e, path⟩, d⟩, p⟩, b⟩, full⟩, cut⟩, left⟩, right⟩, signs⟩, canon⟩, curve⟩ := ok
  have maps : Maps r.transport r.input r.rep := fun s => beq_iff_eq.mp (allFin_iff.mp path s)
  have f := GroupReport.sound full
  have h := GroupReport.sound cut
  have a := PieceReport.sound left
  have z := PieceReport.sound right
  have canonical := canonical_sound (fun g hg => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hg
    exact maps.mul ((whole_iff.mp (f.inside _ hv)).mul maps.inv)) canon
  obtain ⟨basis, reduction⟩ := curvature_sound f maps curve
  exact ⟨e, maps, canonical, f, h, a, z, orbit_size f.card d, placement_size f.card h.card p,
    matching_size a.group.card z.group.card h.card b, Signs.sound f h signs, basis, reduction⟩

namespace Signed

variable {χ : Move n → Bool} {s z : Sign}

theorem paths (h : Signed (whole M).Fix t χ s) (path : Maps t M N) (b : Bool) :
    s.allows b = true ↔ ∃ g, Maps g M N ∧ χ g = b := by
  rw [h.allows]
  constructor
  · exact fun ⟨a, ha, e⟩ => ⟨_, path.mul (whole_iff.mp ha), e⟩
  · rintro ⟨g, hg, e⟩
    obtain ⟨a, ha, rfl⟩ := (transports path _).mp hg
    exact ⟨a, ha, e⟩

theorem atCut (h : Signed (marked M C).Fix t χ s) (path : Maps t M N) (b : Bool) :
    s.allows b = true ↔ ∃ g, (Maps g M N ∧ moveSide g C = moveSide t C) ∧ χ g = b := by
  rw [h.allows]
  constructor
  · exact fun ⟨a, ha, e⟩ => ⟨_, (marked_transports path C _).mpr ⟨_, ha, rfl⟩, e⟩
  · rintro ⟨g, hg, e⟩
    obtain ⟨a, ha, rfl⟩ := (marked_transports path C _).mp hg
    exact ⟨a, ha, e⟩

/-- Precisely the additional cancellation possible on erasing the cut.
This uses the *same* character on both groups. -/
theorem forget (h : Signed (whole M).Fix t χ s) (k : Signed (marked M C).Fix t χ z) :
    s = .zero ↔ z = .zero ∨ ∃ g, Maps g M M ∧ moveSide g C ≠ C ∧ χ g = true := by
  rw [h.zero, k.zero]
  constructor
  · rintro ⟨g, hg, neg⟩
    by_cases hg' : moveSide g C = C
    · exact .inl ⟨_, marked_iff.mpr ⟨whole_iff.mp hg, moveSide_iff.mp hg'⟩, neg⟩
    · exact .inr ⟨_, whole_iff.mp hg, hg', neg⟩
  · rintro (⟨g,hg,neg⟩ | ⟨g,hg,_,neg⟩)
    · exact ⟨_, whole_iff.mpr (marked_iff.mp hg).1, neg⟩
    · exact ⟨_, whole_iff.mpr hg, neg⟩

private theorem eq (h : ∀ b, s.allows b = true ↔ z.allows b = true) : s = z := by
  have pos := h false
  have neg := h true
  cases s <;> cases z <;> simp_all [Sign.allows]

theorem unique {u : Move n} (a : Maps t M N) (b : Maps u M N)
    (h : Signed (whole M).Fix t χ s) (k : Signed (whole M).Fix u χ z) : s = z :=
  eq fun d => (h.paths a d).trans (k.paths b d).symm

theorem uniqueAt {u : Move n} (a : Maps t M N) (b : Maps u M N)
    (same : moveSide t C = moveSide u C)
    (h : Signed (marked M C).Fix t χ s) (k : Signed (marked M C).Fix u χ z) : s = z :=
  eq fun d => by rw [h.atCut a, k.atCut b, same]

end Signed

namespace Verified

/-- No accepted answer can have closed some other mate word. -/
theorem uniqueInput (h : Verified input C r) (same : split M C = input) : r.input = M :=
  split_inj (h.supplied.trans same.symm)

theorem uniqueRep (h : Verified input C r) (k : Verified input C q) : r.rep = q.rep := by
  have path := k.path
  rw [← h.uniqueInput k.supplied] at path
  exact h.canonical.unique k.canonical (path.mul h.path.inv)

theorem uniqueOrders (h : Verified input C r) (k : Verified input C q) :
    r.full.order = q.full.order ∧ r.cut.order = q.cut.order ∧ r.orbit = q.orbit ∧
    r.placements = q.placements ∧ r.matchings = q.matchings ∧
    r.left.order = q.left.order ∧ r.left.kernelOrder = q.left.kernelOrder ∧
    r.left.image = q.left.image ∧ r.right.order = q.right.order ∧
    r.right.kernelOrder = q.right.kernelOrder ∧ r.right.image = q.right.image := by
  have e := h.uniqueInput k.supplied
  exact ⟨Size.unique h.full.card (e.symm ▸ k.full.card),
    Size.unique h.cut.card (e.symm ▸ k.cut.card), Size.unique h.orbit (e.symm ▸ k.orbit),
    Size.unique h.placements (e.symm ▸ k.placements), Size.unique h.matchings (e.symm ▸ k.matchings),
    Size.unique h.left.group.card (e.symm ▸ k.left.group.card),
    Size.unique h.left.pinned.card (e.symm ▸ k.left.pinned.card),
    Size.unique h.left.image (e.symm ▸ k.left.image),
    Size.unique h.right.group.card (e.symm ▸ k.right.group.card),
    Size.unique h.right.pinned.card (e.symm ▸ k.right.pinned.card),
    Size.unique h.right.image (e.symm ▸ k.right.image)⟩

theorem uniqueSigns (h : Verified input C r) (k : Verified input C q) :
    r.signs.alternating = q.signs.alternating ∧ r.signs.exchange = q.signs.exchange ∧
    (moveSide r.transport C = moveSide q.transport C →
      r.signs.markedAlternating = q.signs.markedAlternating ∧
      r.signs.markedExchange = q.signs.markedExchange ∧ r.signs.mixed = q.signs.mixed) := by
  have path := k.path
  have signs := k.signs
  rw [← h.uniqueInput k.supplied, ← h.uniqueRep k] at path
  rw [← h.uniqueInput k.supplied] at signs
  exact ⟨Signed.unique h.path path h.signs.alternating signs.alternating,
    Signed.unique h.path path h.signs.exchange signs.exchange, fun same =>
    ⟨Signed.uniqueAt h.path path same h.signs.markedAlternating signs.markedAlternating,
      Signed.uniqueAt h.path path same h.signs.markedExchange signs.markedExchange,
      Signed.uniqueAt h.path path same h.signs.mixed signs.mixed⟩⟩

/-- The literal relation is about any caller matching with this split,
regardless of which generating sets or transporter the producer sent. -/
theorem literal (h : Verified input C r) (same : split M C = input)
    (F : Matching n → Rat) (hf : Curved F) :
    F M = lsum r.basis fun z => z.2 * F (Quartic.Ordinary.contraction r.rep z.1) := by
  rw [← h.uniqueInput same]
  exact h.reduction.literal h.path _ hf

end Verified
end Canon.Glued
