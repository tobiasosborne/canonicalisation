import Canon.Glued.Cut
import Canon.Answer
import Canon.Quartic.Signed

/-!
# Transport cosets and signs

Local slot signs use the quartic curvature action's parity. Vertex exchange
has its own character. A product of slot signs on just one side makes sense
along paths of a moving cut and is a character on its stabiliser.
-/

namespace Canon.Glued

open Composition Chain Schreier QuarticCheck Matching Quartic.Compact

variable {n : Nat} {C : Side n} {M N : Matching n} {g h t : Move n}

theorem transports (path : Maps t M N) (g : Move n) :
    Maps g M N ↔ ∃ a, (whole M).Fix a ∧ t.mul a = g := by
  constructor
  · intro hg
    exact ⟨_, whole_iff.mpr (path.inv.mul hg), Move.ext fun _ => by simp⟩
  · rintro ⟨a, ha, rfl⟩
    exact path.mul (whole_iff.mp ha)

theorem marked_transports (path : Maps t M N) (C : Side n) (g : Move n) :
    Maps g M N ∧ moveSide g C = moveSide t C ↔ ∃ a, (marked M C).Fix a ∧ t.mul a = g := by
  constructor
  · rintro ⟨hg, same⟩
    have stays : Preserves C (t.inv.mul g) := by
      apply moveSide_iff.mp
      rw [moveSide_mul, same, ← moveSide_mul, show t.inv.mul t = Move.one n from
        Move.ext fun _ => by simp]
      exact moveSide_iff.mpr fun v => congrArg C (Move.on_one v)
    exact ⟨_, marked_iff.mpr ⟨path.inv.mul hg, stays⟩, Move.ext fun _ => by simp⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨fix, stays⟩ := marked_iff.mp ha
    exact ⟨path.mul fix, by rw [moveSide_mul, moveSide_iff.mpr stays]⟩

/-- Sign of the vertex permutation, independent of all local slot signs. -/
def exchange (g : Move n) : Bool :=
  CycleSymmetry.edgeParity Fin.val (List.finRange n) (Move.bij n g).1

theorem exchange_mul (g h : Move n) : exchange (g.mul h) = (exchange g ^^ exchange h) := by
  have e : (Move.bij n (g.mul h)).1 = (Move.bij n h).1.trans (Move.bij n g).1 :=
    CycleSymmetry.Bij.ext (Move.on_mul g h)
  rw [exchange, e, CycleSymmetry.edgeParity_mul (fun _ _ => Fin.ext) (List.nodup_finRange n)
    List.mem_finRange, Bool.xor_comm]
  rfl

/-- Alternating only the slots at selected source vertices. -/
def selected (C : Side n) (g : Move n) : Bool :=
  odds (List.finRange n) fun v => C v && g.odd v

theorem selected_mul (C : Side n) (g h : Move n) :
    selected C (g.mul h) = (selected (moveSide h C) g ^^ selected C h) := by
  rw [selected, selected, selected,
    ← odds_perm (finRange_perm (fun _ _ => h.on_inj)) (fun v => moveSide h C v && g.odd v),
    odds_map, ← odds_xor]
  refine odds_congr fun v _ => ?_
  rw [odd_mul, moveSide, Move.on_inv_on]
  cases C v <;> simp

/-- An inactive quartet contributes no slot sign. -/
theorem inactive_odd (hg : (piece M C).Fix g) (v : Fin n) (hv : C v = false) :
    g.odd v = false := by
  have inside (i : Fin 4) : g.inside v i = i := by
    rw [Move.inside, external_fixed hg _ (by rwa [vertex_slot]), place_slot]
  rw [odd_inversions, show g.inside v = id from funext inside]
  rfl

theorem selected_left (hg : (piece M C).Fix g) : selected C g = parity g := by
  refine odds_congr fun v _ => ?_
  cases hv : C v with
  | false => rw [inactive_odd hg v hv]; rfl
  | true => rfl

theorem selected_right (hg : (piece M (other C)).Fix g) : selected C g = false := by
  refine (odds_congr (q := fun _ => false) fun v _ => ?_).trans (odds_false _)
  cases hv : C v with
  | false => rfl
  | true => rw [inactive_odd hg v (by simp [other, hv])]; rfl

/-- After gluing, the two full characters multiply the side signs. The
mixed reading retains only the sign contributed by the left side. -/
theorem product_signs (a : (piece M C).Fix g) (b : (piece M (other C)).Fix h) :
    parity (h.mul g) = (parity h ^^ parity g) ∧
    exchange (h.mul g) = (exchange h ^^ exchange g) ∧
    selected C (h.mul g) = parity g := by
  refine ⟨parity_mul _ _, exchange_mul _ _, ?_⟩
  rw [selected_mul, moveSide_iff.mpr (side_of_piece a), selected_left a, selected_right b,
    Bool.false_xor]

/-- Only need multiplicativity after a symmetry at the source. -/
def Character (H : Move n → Prop) (χ : Move n → Bool) : Prop :=
  ∀ t g, H g → χ (t.mul g) = (χ t ^^ χ g)

theorem selected_character (C : Side n) (M : Matching n) :
    Character (marked M C).Fix (selected C) := fun t g hg => by
  rw [selected_mul, moveSide_iff.mpr (marked_iff.mp hg).2]

/-- Character value on the coset or zero for an odd stabiliser. -/
def reading (S : List (Move n)) (t : Move n) (χ : Move n → Bool) : Sign :=
  if S.any χ then .zero else if χ t then .negative else .positive

/-- All signs of moves in a transport coset and the condition for zero. -/
structure Signed (H : Move n → Prop) (t : Move n) (χ : Move n → Bool) (value : Sign) : Prop where
  allows : ∀ b, value.allows b = true ↔ ∃ a, H a ∧ χ (t.mul a) = b
  zero : value = .zero ↔ ∃ a, H a ∧ χ a = true

variable {S : List (Move n)} {k : Nat} {H : Move n → Prop} {χ : Move n → Bool}

/-- Exhaustion of the actual subgroup supplies the missing converse to
testing individual negative witnesses. -/
theorem reading_exact (grp : IsSubgroup (moves n) H) (exact : Exact (moves n) H S k)
    (t : Move n) (mul : Character H χ) : Signed H t χ (reading S t χ) := by
  have one : H (Move.one n) := grp.one
  have unit : χ (Move.one n) = false := by
    have e := mul (Move.one n) _ one
    rw [show (Move.one n).mul (Move.one n) = Move.one n from Move.ext fun _ => by simp,
      Bool.xor_self] at e
    exact e
  rw [reading]
  split
  · rename_i some
    obtain ⟨g, hg, odd⟩ := List.any_eq_true.mp some
    have mem := exact.inside g hg
    refine ⟨fun b => ⟨fun _ => ?_, fun _ => rfl⟩, iff_of_true rfl ⟨g, mem, odd⟩⟩
    by_cases e : χ t = b
    · exact ⟨_, one, by rw [mul _ _ one, unit, Bool.xor_false, e]⟩
    · refine ⟨_, mem, ?_⟩
      rw [mul _ _ mem, odd]
      cases a : χ t <;> cases b <;> simp_all
  · rename_i none
    have even (a) (ha : H a) : χ a = false := by
      have e := exact.spans _ ha
      induction e with
      | one => exact unit
      | @gen g hg =>
        exact Bool.eq_false_iff.mpr fun odd => none (List.any_eq_true.mpr ⟨_, hg, odd⟩)
      | @mul g h eg eh ih ij =>
        have hg := (exact.iff grp _).mp eg
        have hh := (exact.iff grp _).mp eh
        exact (mul h g hg).trans (by rw [ih hg, ij hh]; rfl)
      | @inv g eg ih =>
        have hg := (exact.iff grp _).mp eg
        have e := mul g.inv g hg
        rw [show g.inv.mul g = Move.one n from Move.ext fun _ => by simp,
          unit, ih hg, Bool.xor_false] at e
        exact e.symm
    refine ⟨fun b => ?_, iff_of_false (by split <;> simp) ?_⟩
    · have only : (if χ t then Sign.negative else Sign.positive).allows b = true ↔ χ t = b := by
        cases χ t <;> cases b <;> decide
      rw [only]
      exact ⟨fun e => ⟨_, one, by rw [mul _ _ one, unit, Bool.xor_false, e]⟩,
        fun ⟨a, ha, e⟩ => by rwa [mul _ _ ha, even _ ha, Bool.xor_false] at e⟩
    · rintro ⟨a, ha, odd⟩
      rw [even _ ha] at odd
      cases odd

/-- Over the rationals an odd symmetry kills every invariant coefficient,
and when none exists the coefficient one survives. -/
theorem Signed.cancel {s : Sign} (h : Signed H t χ s) : s = .zero ↔
    ∀ q : Rat, (∀ a, H a → flip (χ a) q = q) → q = 0 := by
  rw [h.zero]
  constructor
  · rintro ⟨a, ha, odd⟩ q fixed
    have e := fixed a ha
    rw [odd, flip_true] at e
    grind
  · intro vanish
    apply Classical.byContradiction
    intro no
    apply absurd (vanish 1 ?_) (by decide)
    intro a ha
    have even : χ a = false := Bool.eq_false_iff.mpr fun odd => no ⟨a, ha, odd⟩
    rw [even, flip_false]

end Canon.Glued
