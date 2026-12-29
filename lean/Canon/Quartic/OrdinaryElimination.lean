import Canon.Quartic.OrdinaryModular
import Canon.Quartic.OrdinaryPlanes

/-!
# Elimination modulo two with packed rows

Each row holds the parities of the values of an invariant function at all
binary words. Reduce rows by their leading digits with exclusive ors. A row
is stored at the index of its leading digit, so the stored table is
triangular. Rows start from the labels of the live frequency orbits.
-/

namespace Canon.Quartic.Ordinary

open Lean.Grind Canon.QuarticCheck Canon.Quartic.Compact
open Matching

variable {n : Nat}

/-! ## Elimination by leading digits -/

section Elimination

variable {N : Nat}

/-- Reduce `r` by the stored rows and store what is left at its leading digit. -/
def insert : Nat → Nat → Vector Nat N → Vector Nat N
  | 0, _, rows => rows
  | fuel + 1, r, rows =>
    if r = 0 then rows
    else if h : r.log2 < N then
      let q := rows ⟨r.log2, h⟩
      if q = 0 then Table.set rows ⟨r.log2, h⟩ r else insert fuel (r ^^^ q) rows
    else rows

variable {X : Type} {P : (X → Rat) → Prop} {pt : Nat → X} {keep : Nat}

/-- The digits of `r` are the parities of the values of some member of `P` at
the points marked in `keep`. -/
def Shadow (P : (X → Rat) → Prop) (pt : Nat → X) (keep r : Nat) : Prop :=
  (∀ s, keep.testBit s = false → r.testBit s = false) ∧
    ∃ f, P f ∧ ∀ s, keep.testBit s = true → ∃ a : Int, f (pt s) = a ∧ r.testBit s = odd a

theorem Shadow.xor (hP : Subspace P) {q r : Nat} :
    Shadow P pt keep q → Shadow P pt keep r → Shadow P pt keep (q ^^^ r) := by
  rintro ⟨oq, f, hf, vf⟩ ⟨or, g, hg, vg⟩
  refine ⟨fun s hs => by rw [Nat.testBit_xor, oq s hs, or s hs]; rfl, _, hP.add hf hg,
    fun s hs => ?_⟩
  obtain ⟨a, h1, h2⟩ := vf s hs
  obtain ⟨b, h3, h4⟩ := vg s hs
  exact ⟨a + b, by rw [h1, h3, Rat.intCast_add], by rw [Nat.testBit_xor, h2, h4, odd_add]⟩

/-- Every stored row is a shadow with its leading digit at its own index. -/
def Stored (P : (X → Rat) → Prop) (pt : Nat → X) (keep : Nat) (rows : Vector Nat N) : Prop :=
  ∀ k : Fin N, rows k ≠ 0 → Shadow P pt keep (rows k) ∧ (rows k).log2 = k.val

theorem insert_stored (hP : Subspace P) (fuel : Nat) : ∀ {r : Nat} {rows : Vector Nat N},
    Shadow P pt keep r → Stored P pt keep rows → Stored P pt keep (insert fuel r rows) := by
  induction fuel with
  | zero => exact fun _ h => h
  | succ fuel ih =>
    intro r rows hr h
    rw [insert]
    split
    · exact h
    · split
      · dsimp only
        split
        · intro k hk
          rw [Table.get_set] at hk ⊢
          split
          · rename_i e
            exact ⟨hr, by rw [e]⟩
          · rename_i e
            rw [ite_eq_right e] at hk
            exact h k hk
        · rename_i q
          exact ih (hr.xor hP (h _ q).1) h
      · exact h

/-- A leading digit at each point of a duplicate-free list makes these points
coordinates of a space whose dimension is the length of the list. -/
theorem stored_coordinates (hP : Subspace P) {masks : List Nat} (dim : HasDim P masks.length)
    (nd : masks.Nodup) (marked : ∀ s ∈ masks, keep.testBit s = true) {rows : Vector Nat N}
    (h : Stored P pt keep rows) (full : ∀ s ∈ masks, ∃ hs : s < N, rows ⟨s, hs⟩ ≠ 0) :
    Coordinates P fun (i : Fin masks.length) (f : X → Rat) => f (pt masks[i]) := by
  have mem (i : Fin masks.length) : masks[i] ∈ masks := List.getElem_mem _
  have row (i : Fin masks.length) : ∃ r, Shadow P pt keep r ∧ r ≠ 0 ∧ r.log2 = masks[i] := by
    obtain ⟨hs, ne⟩ := full _ (mem i)
    exact ⟨_, (h _ ne).1, ne, (h _ ne).2⟩
  let r (i : Fin masks.length) := Classical.choose (row i)
  have hr (i : Fin masks.length) : Shadow P pt keep (r i) ∧ r i ≠ 0 ∧ (r i).log2 = masks[i] :=
    Classical.choose_spec (row i)
  let u (i : Fin masks.length) := Classical.choose (hr i).1.2
  have hu (i : Fin masks.length) := Classical.choose_spec (hr i).1.2
  let V (i j : Fin masks.length) : Int :=
    Classical.choose ((hu i).2 _ (marked _ (mem j)))
  have hV (i j : Fin masks.length) : u i (pt masks[j]) = V i j ∧
      (r i).testBit masks[j] = odd (V i j) :=
    Classical.choose_spec ((hu i).2 _ (marked _ (mem j)))
  refine coordinates_of_residues hP dim (s := fun i => masks[i]) (fun i j e => ?_)
    (fun i => (hu i).1) (fun i j => (hV i j).1) (m := 2) (by decide) (fun i => ?_) fun i j lt => ?_
  · exact Fin.ext ((nd.getElem_inj (hi := i.isLt) (hj := j.isLt)).mp e)
  · have := Nat.testBit_log2 (hr i).2.1
    rw [(hr i).2.2, (hV i i).2] at this
    simp only [odd, beq_iff_eq] at this
    omega
  · have small : r i < 2 ^ masks[j] :=
      Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by
        rw [(hr i).2.2]; exact lt))
    have := Nat.testBit_lt_two_pow small
    rw [(hV i j).2] at this
    simp only [odd, beq_eq_false_iff_ne] at this
    omega

end Elimination

/-! ## Rows from live orbits -/

section Gather

variable {N : Nat}

/-- Parities of `ω ^ t`. -/
theorem digit_pow (t : Nat) :
    Digit (pow3 Eis.omega t) (decide (t % 3 ≠ 1)) (decide (t % 3 ≠ 0)) := by
  rw [← pow3_mod]
  have : t % 3 < 3 := Nat.mod_lt _ (by decide)
  generalize t % 3 = k at this
  match k, this with
  | 0, _ => exact ⟨1, 0, rfl, rfl, rfl, rfl⟩
  | 1, _ => exact ⟨0, 1, rfl, rfl, rfl, rfl⟩
  | 2, _ =>
    refine ⟨-1, -1, ?_, ?_, rfl, rfl⟩ <;>
      simp only [pow3, rot, show (Fin.ofNat 3 2 = 0) = False from by decide,
        show (Fin.ofNat 3 2 = 1) = False from by decide, ite_false, Eis.re_mul, Eis.im_mul,
        Eis.omega] <;> decide +kernel

/-- Set digit `e` of one entry. -/
@[inline] def mark (rows : Vector Nat N) (r : Fin N) (e : Nat) : Vector Nat N :=
  Table.set rows r (rows r ||| 1 <<< e)

theorem mark_testBit (rows : Vector Nat N) (r k : Fin N) (e j : Nat) :
    (mark rows r e k).testBit j = ((rows k).testBit j || (decide (k = r) && decide (e = j))) := by
  rw [mark, Table.get_set]
  split
  · rename_i h
    rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, h,
      decide_eq_true (Eq.refl r), Bool.true_and]
  · rename_i h
    rw [decide_eq_false h, Bool.false_and, Bool.or_false]

/-- For every root mark the members of its orbit, except those with exponent
`skip`. One component of `ω ^ t` is odd unless `t = 1`, the other unless `t = 0`. -/
@[specialize] def gather (L : Labels N) (skip : Nat) : Vector Nat N :=
  Fin.foldl N (fun rows e =>
    let l := L.lab e
    if h : l / 3 < N then if l % 3 = skip then rows else mark rows ⟨l / 3, h⟩ e.val
    else rows) (tab fun _ => 0)

theorem gather_testBit (L : Labels N) (skip : Nat) (r e : Fin N) :
    (gather L skip r).testBit e.val =
      (decide (L.lab e / 3 = r.val) && decide (L.lab e % 3 ≠ skip)) := by
  rw [gather, Fin.foldl_eq_finRange_foldl]
  have key (l : List (Fin N)) (rows : Vector Nat N) :
      (l.foldl (fun rows e =>
        let l := L.lab e
        if h : l / 3 < N then if l % 3 = skip then rows else mark rows ⟨l / 3, h⟩ e.val
        else rows) rows r).testBit e.val = ((rows r).testBit e.val ||
        (decide (e ∈ l) && (decide (L.lab e / 3 = r.val) && decide (L.lab e % 3 ≠ skip)))) := by
    induction l generalizing rows with
    | nil => simp
    | cons c l ih =>
      have step : ((if h : L.lab c / 3 < N then if L.lab c % 3 = skip then rows
          else mark rows ⟨L.lab c / 3, h⟩ c.val else rows) r).testBit e.val =
          ((rows r).testBit e.val || (decide (e = c) &&
            (decide (L.lab e / 3 = r.val) && decide (L.lab e % 3 ≠ skip)))) := by
        by_cases ec : e = c
        · subst ec
          rw [decide_eq_true (Eq.refl e), Bool.true_and]
          split
          · split
            · rename_i h
              rw [decide_eq_false (not_not_intro h), Bool.and_false, Bool.or_false]
            · rename_i h
              rw [mark_testBit, decide_eq_true (Eq.refl e.val), Bool.and_true, decide_eq_true h,
                Bool.and_true]
              congr 1
              rw [decide_eq_decide, Fin.ext_iff]
              exact eq_comm
          · rename_i h
            rw [decide_eq_false (fun same => h (by rw [same]; exact r.isLt)), Bool.false_and,
              Bool.or_false]
        · have ne : c.val ≠ e.val := fun h => ec (Fin.ext h.symm)
          rw [decide_eq_false ec, Bool.false_and, Bool.or_false]
          split
          · split
            · rfl
            · rw [mark_testBit, decide_eq_false ne, Bool.and_false, Bool.or_false]
          · rfl
      rw [List.foldl_cons, ih, step, Bool.or_assoc, ← Bool.and_or_distrib_right]
      congr 2
      rw [← Bool.decide_or, decide_eq_decide, List.mem_cons]
  rw [key]
  simp

end Gather

end Canon.Quartic.Ordinary
