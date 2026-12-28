import Canon.Answer
import Canon.Embedding
import Canon.WiringOrbit

/-!
# Checking paired-wiring results

The input, representative and both boundary moves are ordinary lists of port
numbers. Only the input and two moves need decoding. Comparing the claimed
image to the result of the action already validates it as a bijection.
-/

namespace Canon.PairCheck

open Wiring
open CycleSymmetry (Auto Bij Port Size left)

structure Claim where
  parts : List Nat
  image : List Nat
  positions : List Nat
  labels : List Nat
  sign : Sign
  stabiliser : Nat
  orbit : Nat
  deriving Repr, DecidableEq

variable {n : Nat} {xs : List Nat}

/-! ## Consecutive port numbering -/

/-- Even and odd ports of pair `i` are numbered `2*i` and `2*i+1`. -/
def numbering (n : Nat) : Bij (Port n) (Fin (2 * n)) where
  toFun x := ⟨2 * x.1.val + x.2.toNat, by have := x.2.toNat_lt; omega⟩
  inv i := (⟨i.val / 2, by omega⟩, i.val % 2 == 1)
  left x := by
    obtain ⟨i, b⟩ := x
    cases b <;> apply Prod.ext
    all_goals first | apply Fin.ext | skip
    all_goals simp <;> omega
  right i := by
    apply Fin.ext
    by_cases h : i.val % 2 = 1
    · simp [h]; omega
    · have h0 : i.val % 2 = 0 := by omega
      simp [h0]; omega

/-- Write a bijection in left-port order. -/
def numbered (w : Raw n) : Embedding.Perm (2 * n) :=
  let e := ((numbering n).symm.trans w).trans (numbering n)
  ⟨e.toFun, e.inv, e.left, e.right⟩

def table (w : Raw n) : List Nat := (numbered w).table

theorem table_perm (w : Raw n) : (table w).Perm (List.range (2 * n)) :=
  (numbered w).table_perm

theorem table_length (w : Raw n) : (table w).length = 2 * n :=
  (table_perm w).length_eq.trans List.length_range

theorem table_get (w : Raw n) (x : Port n) :
    (table w)[(numbering n x).val]? = some (numbering n (w x)).val := by
  rw [table, Embedding.Perm.get_table]
  change some (numbering n (w ((numbering n).inv (numbering n x)))).val = _
  rw [Bij.left]

theorem table_injective : Function.Injective (table (n := n)) := by
  intro w v eq
  apply Bij.ext
  intro x
  have h := table_get w x
  rw [eq, table_get] at h
  exact (numbering n).inj (Fin.ext (Option.some.inj h.symm))

/-- The finite permutation decoder supplies both inverse laws. -/
private def ofPerm (p : Embedding.Perm (2 * n)) : Raw n :=
  let b : Bij (Fin (2 * n)) (Fin (2 * n)) := ⟨p.push, p.pull, p.pull_push, p.push_pull⟩
  ((numbering n).trans b).trans (numbering n).symm

private theorem numbered_ofPerm (p : Embedding.Perm (2 * n)) :
    numbered (ofPerm p) = p := by
  apply Embedding.Perm.ext
  intro i
  change numbering n ((numbering n).inv (p.push (numbering n ((numbering n).inv i)))) = _
  rw [Bij.right, Bij.right]

def readRaw (n : Nat) (xs : List Nat) : Option (Raw n) :=
  if h : xs.Perm (List.range (2 * n)) then some (ofPerm (Embedding.Perm.ofTable h))
  else none

theorem readRaw_iff {w : Raw n} : readRaw n xs = some w ↔ xs = table w := by
  unfold readRaw
  split
  next h =>
    have eq : table (ofPerm (Embedding.Perm.ofTable h)) = xs := by
      rw [table, numbered_ofPerm, Embedding.Perm.table_ofTable]
    rw [Option.some.injEq]
    exact ⟨fun he => he ▸ eq.symm, fun he => table_injective (eq.trans he)⟩
  next h =>
    exact iff_of_false (by simp) (fun e => h (e ▸ table_perm w))

/-- A boundary map must also carry mates to mates. -/
def readBoundary (n : Nat) (xs : List Nat) : Option (Boundary n) :=
  (readRaw n xs).bind fun w =>
  if h : ∀ i : Fin n, ∀ b : Bool, w (left (i, b)) = left (w (i, b)) then
    some ⟨w, fun x => h x.1 x.2, fun x => h x.1 x.2⟩
  else none

theorem readBoundary_iff {a : Boundary n} :
    readBoundary n xs = some a ↔ xs = table a.toBij := by
  rw [readBoundary, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨w, hw, h⟩
    split at h
    · cases Option.some.inj h
      exact readRaw_iff.mp hw
    · contradiction
  · intro h
    refine ⟨a.toBij, readRaw_iff.mpr h, ?_⟩
    rw [dite_eq_left (fun i b => a.mapL (i, b))]

/-! ## The fixed representative -/

/-- Within a block the even ports are fixed and the odd ports move back
one pair, wrapping at the first odd port. The offset counts ports. -/
private def block (start k : Nat) : List Nat :=
  List.ofFn fun j : Fin (2 * k) =>
    if j.val % 2 = 0 then start + j.val
    else if j.val = 1 then start + 2 * k - 1 else start + j.val - 2

private def representativeFrom (start : Nat) : List Nat → List Nat
  | [] => []
  | k :: ks => block start k ++ representativeFrom (start + 2 * k) ks

def representative (parts : List Nat) : List Nat := representativeFrom 0 parts

theorem representative_length (parts : List Nat) : (representative parts).length = 2 * parts.sum := by
  suffices ∀ start, (representativeFrom start parts).length = 2 * parts.sum from this 0
  induction parts with
  | nil => simp [representativeFrom]
  | cons k ks ih => simp [representativeFrom, block, ih, Nat.mul_add]

private theorem skip_blocks (pre rest : List Nat) (start i : Nat) :
    (representativeFrom start (pre ++ rest))[2 * pre.sum + i]? =
      (representativeFrom (start + 2 * pre.sum) rest)[i]? := by
  induction pre generalizing start with
  | nil => simp
  | cons k ks ih =>
    rw [List.cons_append, List.sum_cons, representativeFrom, List.getElem?_append_right
      (by simp only [block, List.length_ofFn]; omega)]
    rw [show 2 * (k + ks.sum) + i - (block start k).length = 2 * ks.sum + i by
      simp only [block, List.length_ofFn]; omega, ih]
    rw [show start + 2 * k + 2 * ks.sum = start + 2 * (k + ks.sum) by omega]

/-- At each pair of each component, including the wraparound and double edge. -/
theorem representative_get (pre post : List Nat) {k j : Nat} (hj : j < k) :
    let start := 2 * pre.sum
    let xs := representative (pre ++ k :: post)
    xs[start + 2 * j]? = some (start + 2 * j) ∧
    xs[start + (2 * j + 1)]? =
      some (if j = 0 then start + 2 * k - 1 else start + 2 * j - 1) := by
  dsimp only [representative]
  rw [skip_blocks, skip_blocks, Nat.zero_add, representativeFrom]
  constructor
  · rw [List.getElem?_append_left (by simp only [block, List.length_ofFn]; omega),
      block, List.getElem?_ofFn, dite_eq_left (by omega)]
    simp
  · rw [List.getElem?_append_left (by simp only [block, List.length_ofFn]; omega),
      block, List.getElem?_ofFn, dite_eq_left (by omega)]
    simp only
    simp only [Option.some.injEq]
    rw [ite_eq_right (by omega : (2 * j + 1) % 2 ≠ 0)]
    split <;> split <;> omega

/-! ## The exact set of possible signs -/

def report (parts : List Nat) (bit : Bool) : Sign :=
  if Partitions.survives parts then
    if bit then .negative else .positive
  else .zero

def Reaches (w v : Raw n) (s : Bool) : Prop :=
  ∃ a b : Boundary n, act w a b = v ∧ negative a.toBij = s

private theorem allows_report (parts : List Nat) (bit s : Bool) :
    (report parts bit).allows s = true ↔ s = bit ∨ Partitions.survives parts = false := by
  cases h : Partitions.survives parts <;> cases bit <;> cases s <;> simp [h, report, Sign.allows]

private theorem sign_ext {a b : Sign}
    (h : ∀ s, a.allows s = true ↔ b.allows s = true) : a = b := by
  have pos := h false
  have neg := h true
  cases a <;> cases b <;> simp_all [Sign.allows]

/-- Positions store the pullback. Its sign equals the forward sign, and the
other sign reaches the same image exactly when the source has an odd fixer. -/
theorem reaches_iff (w : Raw n) (p q : Boundary n) (s : Bool) :
    Reaches w (act w p.symm q) s ↔
      (report (signature w) (negative p.toBij)).allows s = true := by
  rw [allows_report]
  by_cases eq : s = negative p.toBij
  · exact iff_of_true ⟨p.symm, q, rfl, (negative_symm p).trans eq.symm⟩ (Or.inl eq)
  have flip {x y : Bool} (ne : x ≠ y) : (x ^^ y) = true ∧ (true ^^ y) = x := by
    cases x <;> cases y <;> simp_all
  rw [or_iff_right eq, ← Bool.not_eq_true, Paired.survives_iff, Classical.not_not]
  constructor
  · rintro ⟨a, b, h, ha⟩
    refine ⟨⟨(a.mul p, b.mul q.symm), ?_⟩, ?_⟩
    · rw [← act_mul, h, act_mul, Auto.symm_mul, Auto.mul_symm, act_one]
    · change negative (a.mul p).toBij = true
      rw [negative_mul, ha]
      exact (flip eq).1
  · rintro ⟨⟨⟨a, b⟩, h⟩, ha⟩
    change act w a b = w at h
    change negative a.toBij = true at ha
    refine ⟨a.mul p.symm, b.mul q, ?_, ?_⟩
    · rw [← act_mul, h]
    · rw [negative_mul, ha, negative_symm]
      exact (flip eq).2

end Canon.PairCheck
