import Canon.Quartic.Labels
import Canon.Quartic.OrdinaryElimination
import Canon.QuarticCheck.Atlas

/-!
# Bases of single contractions

A claim lists binary words. Each word selects one contraction, reading the
slots at a vertex as `abcd` or as `acdb`. The checker turns every live orbit
of frequencies into two invariant functions with integral values, evaluates
them modulo two at all words together, and eliminates with exclusive ors. A
leading digit for every claimed word proves that the claimed contractions are
a basis over the rationals.
-/

namespace Canon.Quartic.Ordinary

open Lean.Grind Canon.QuarticCheck Canon.Quartic.Compact
open Matching

variable {n : Nat}

/-- The gathered digits describe the signed coefficients of an orbit. -/
theorem gather_stores (L : Labels (2 ^ n)) (r : Fin (2 ^ n)) :
    Stores n (gather L 1 r, gather L 0 r) (twist n (orbit Eis.omega L r.val)) := by
  intro z hz
  have h1 := gather_testBit L 1 r ⟨z, hz⟩
  have h2 := gather_testBit L 0 r ⟨z, hz⟩
  dsimp only at h1 h2 ⊢
  rw [h1, h2, twist, orbit, dite_eq_left hz]
  apply Digit.flip
  split
  · rename_i h
    rw [decide_eq_true h, Bool.true_and, Bool.true_and]
    exact digit_pow _
  · rename_i h
    rw [decide_eq_false h]
    exact Digit.zero

/-- Eliminate the values of all live orbits at the marked words. The orbit of
a complementary root repeats the same rational functions and is skipped. -/
def pivots (n : Nat) (L : Labels (2 ^ n)) (keep : Nat) : Vector Nat (2 ^ n) :=
  let low := patterns n
  let a := gather L 1
  let b := gather L 0
  Fin.foldl (2 ^ n) (fun rows r =>
    if alive L r && decide (r.val ≤ L.lab ⟨2 ^ n - 1 - r.val, by omega⟩ / 3) then
      let x := transform n low (a r, b r)
      insert (2 ^ n) (x.2 &&& keep) (insert (2 ^ n) (x.1 &&& keep) rows)
    else rows) (tab fun _ => 0)

theorem pivots_stored {M : Matching n} {S : List (Aut M)} (gen : ∀ g : Aut M, Gen S g)
    {L : Labels (2 ^ n)} (ok : consistent (S.map fun g => table g.val) L = true) {keep : Nat}
    (bound : ∀ s, keep.testBit s = true → s < 2 ^ n) :
    Stored (Riemann (F := Rat) M) (point n) keep (pivots n L keep) := by
  have hw : Root Eis.omega := ⟨Eis.omega_spec, Eis.three_ne_zero⟩
  rw [pivots, Fin.foldl_eq_finRange_foldl]
  have key (l : List (Fin (2 ^ n))) (rows : Vector Nat (2 ^ n))
      (h : Stored (Riemann (F := Rat) M) (point n) keep rows) :
      Stored (Riemann (F := Rat) M) (point n) keep (l.foldl (fun rows r =>
        if alive L r && decide (r.val ≤ L.lab ⟨2 ^ n - 1 - r.val, by omega⟩ / 3) then
          let x := transform n (patterns n) (gather L 1 r, gather L 0 r)
          insert (2 ^ n) (x.2 &&& keep) (insert (2 ^ n) (x.1 &&& keep) rows)
        else rows) rows) := by
    induction l generalizing rows with
    | nil => exact h
    | cons r l ih =>
      rw [List.foldl_cons]
      apply ih
      split
      · rename_i live
        rw [Bool.and_eq_true] at live
        dsimp only
        have values := transform_stores (gather_stores L r)
        generalize transform n (patterns n) (gather L 1 r, gather L 0 r) = x at values
        obtain ⟨re, im⟩ := (riemann_split M _).mp (orbit_riemann hw gen ok live.1)
        have sub := riemann_subspace (F := Rat) M
        have off (y s : Nat) (hs : keep.testBit s = false) : (y &&& keep).testBit s = false := by
          rw [Nat.testBit_and, hs, Bool.and_false]
        have on (y s : Nat) (hs : keep.testBit s = true) :
            (y &&& keep).testBit s = y.testBit s := by
          rw [Nat.testBit_and, hs, Bool.and_true]
        refine insert_stored sub _ ⟨off _, _, im, fun s hs => ?_⟩
          (insert_stored sub _ ⟨off _, _, re, fun s hs => ?_⟩ h)
        · obtain ⟨_, b, _, h2, _, h4⟩ := values s (bound s hs)
          exact ⟨b, h2, by rw [on _ s hs, h4]⟩
        · obtain ⟨a, _, h1, _, h3, _⟩ := values s (bound s hs)
          exact ⟨a, h1, by rw [on _ s hs, h3]⟩
      · exact h
  exact key _ _ fun k hk => absurd (tab_apply (fun _ => 0) k) hk

/-! ## Claims -/

/-- Mark the words of a claim. Reject repeated and overlong ones. -/
def select (n : Nat) : List Nat → Nat → Option Nat
  | [], keep => some keep
  | s :: l, keep =>
    if s < 2 ^ n then
      if keep.testBit s then none else select n l (keep ||| 1 <<< s)
    else none

theorem select_spec {l : List Nat} : ∀ {a b : Nat}, select n l a = some b →
    l.Nodup ∧ (∀ s ∈ l, s < 2 ^ n ∧ a.testBit s = false) ∧
      ∀ j, b.testBit j = (a.testBit j || decide (j ∈ l)) := by
  induction l with
  | nil => intro a b h; cases h; simp
  | cons s l ih =>
    intro a b h
    rw [select] at h
    split at h
    · rename_i lt
      split at h
      · cases h
      · rename_i fresh
        obtain ⟨nd, old, marks⟩ := ih h
        have bit (j : Nat) : (a ||| 1 <<< s).testBit j = (a.testBit j || decide (s = j)) := by
          rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
        refine ⟨List.nodup_cons.mpr ⟨fun hs => ?_, nd⟩, fun t ht => ?_, fun j => ?_⟩
        · have := (old s hs).2
          rw [bit] at this
          simp at this
        · rcases List.mem_cons.mp ht with rfl | ht
          · exact ⟨lt, by simpa using fresh⟩
          · have := old t ht
            rw [bit, Bool.or_eq_false_iff] at this
            exact ⟨this.1, this.2.1⟩
        · rw [marks, bit, Bool.or_assoc]
          congr 1
          rw [← Bool.decide_or, decide_eq_decide, List.mem_cons, eq_comm (a := s)]
    · cases h

/-- Decide independence modulo two for the values of all invariant functions. -/
def independent (n : Nat) (L : Labels (2 ^ n)) (masks : List Nat) : Bool :=
  match select n masks 0 with
  | none => false
  | some keep =>
    let rows := pivots n L keep
    masks.all fun s => if h : s < 2 ^ n then rows ⟨s, h⟩ != 0 else false

/-- The values at the claimed words may be prescribed and determine a signed
invariant function. Equivalently these single contractions along `M` are a
basis of all contractions along `M`, modulo the curvature relations. -/
def Basis (M : Matching n) (masks : List Nat) : Prop :=
  Coordinates (Riemann (F := Rat) M) fun (i : Fin masks.length) f => f (point n masks[i])

theorem independent_basis {M : Matching n} {S : List (Aut M)} (gen : ∀ g : Aut M, Gen S g)
    {L : Labels (2 ^ n)} (ok : consistent (S.map fun g => table g.val) L = true)
    {masks : List Nat} (dim : HasDim (Riemann (F := Rat) M) masks.length)
    (h : independent n L masks = true) : Basis M masks := by
  rw [independent] at h
  split at h
  · cases h
  · rename_i keep hk
    obtain ⟨nd, range, marks⟩ := select_spec hk
    simp only [Nat.zero_testBit, Bool.false_or] at marks
    refine stored_coordinates (riemann_subspace M) dim nd
      (fun s hs => by rw [marks, decide_eq_true hs])
      (pivots_stored gen ok fun s hs => ?_) fun s hs => ?_
    · rw [marks] at hs
      exact (range s (_root_.of_decide_eq_true hs)).1
    · have := List.all_eq_true.mp h s hs
      split at this
      · rename_i lt
        exact ⟨lt, by simpa using this⟩
      · cases this

/-- Check a graph row together with its list of binary words. -/
def checkRow (n : Nat) (row : QuarticCheck.Row) (masks : List Nat) : Option Entry :=
  if row.degree = n then
    match realise n row.edges with
    | none => none
    | some M =>
      let d := strong (ends M.val)
      match symmetries M.val d with
      | none => none
      | some (S, k) =>
        let Ts := S.map fun g => table g.val
        let L := label Ts
        if k = row.order ∧ masks.length = row.dim ∧ consistent Ts L ∧
            countFin (2 ^ n) (alive L) = row.dim ∧ independent n L masks then
          some { print := total d, order := row.order, dim := row.dim }
        else none
  else none

/-- An accepted claim is an accepted graph row, and its words are a basis for
the diagram of that row. -/
theorem checkRow_sound {row : QuarticCheck.Row} {masks : List Nat} {e : Entry}
    (h : checkRow n row masks = some e) : QuarticCheck.checkRow n row = some e ∧
      ∃ M : Matching n, (realise n row.edges).map Subtype.val = some M ∧ row.Describes M ∧
        masks.length = row.dim ∧ Basis M masks := by
  rw [checkRow] at h
  split at h
  · rename_i hn
    split at h
    · cases h
    · rename_i M hM
      dsimp only at h
      split at h
      · cases h
      · rename_i S k hs
        split at h
        · rename_i ok
          obtain ⟨order, len, good, count, free⟩ := ok
          have dim : dimension S = some row.dim := by
            rw [dimension]
            exact (ite_eq_left good).trans (congrArg some count)
          have gen := symmetries_exact hs
          have signed : HasDim (Riemann (F := Rat) M.val) masks.length := len ▸
            riemann_rational (dimension_eis ⟨Eis.omega_spec, Eis.three_ne_zero⟩ gen.1 dim)
          refine ⟨?_, M.val, by rw [hM]; rfl,
            ⟨hn, M.property.symm, order ▸ gen.2, dimension_exact gen.1 dim⟩, len,
            independent_basis gen.1 good signed free⟩
          rw [QuarticCheck.checkRow, ite_eq_left hn, hM]
          dsimp only
          rw [hs]
          dsimp only
          rw [ite_eq_left ⟨order, dim⟩]
          exact h
        · cases h
  · cases h

end Canon.Quartic.Ordinary
