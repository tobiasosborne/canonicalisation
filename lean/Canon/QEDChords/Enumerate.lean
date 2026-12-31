import Canon.QEDChords.Insert

/-!
# Listing all rooted circles

Insertion gives an injection at each step. The independent count of
attached matchings then rules out any missing entries.
-/

namespace Canon.QEDChords

open CycleSymmetry (factorial)
open QEDCounts (photons)
open QuarticCounts (Listed card total_list)
open QEDGraph

variable {α β : Type} {n p : Nat}

/-- Try all positions of the new tip for each smaller decoration. -/
def insertAll (f : Fin n → α → β) (xs : List α) : List β :=
  (List.finRange n).flatMap fun i => xs.map (f i)

theorem length_insertAll (f : Fin n → α → β) (xs : List α) :
    (insertAll f xs).length = n * xs.length := by
  simp only [insertAll, List.length_flatMap, List.length_map, List.map_const',
    List.sum_replicate_nat, List.length_finRange]

theorem nodup_insertAll {f : Fin n → α → β} {xs : List α}
    (inj : ∀ {i j x y}, f i x = f j y → i = j ∧ x = y) (nd : xs.Nodup) :
    (insertAll f xs).Nodup := by
  rw [insertAll, List.Nodup, List.pairwise_flatMap]
  constructor
  · intro i _
    rw [List.pairwise_map]
    exact nd.imp fun ne eq => ne (inj eq).2
  · refine (List.nodup_finRange n).imp fun ne _ hx _ hy eq => ne ?_
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hy
    exact (inj eq).1

def emptyDecoration : Decoration 0 0 :=
  ⟨⟨id, fun _ => rfl, fun x => x.elim (·.elim0) (·.elim0)⟩, fun j => j.elim0⟩

/-- Dimensions omit vertex zero and its photon. No division by reversal. -/
def decorations : (n p : Nat) → List (Decoration n p)
  | 0, 0 => [emptyDecoration]
  | 1, 0 => []
  | n + 2, 0 => insertAll addChord (decorations n 0)
  | 0, _ + 1 => []
  | n + 1, p + 1 => insertAll addLabel (decorations n p)

theorem decorations_nodup (n p : Nat) : (decorations n p).Nodup := by
  match n, p with
  | 0, 0 | 1, 0 | 0, _+1 => simp [decorations]
  | n+2, 0 => rw [decorations]; exact nodup_insertAll addChord_inj (decorations_nodup n 0)
  | n+1, p+1 => rw [decorations]; exact nodup_insertAll addLabel_inj (decorations_nodup n p)

theorem decorations_length (n p : Nat) : ((decorations n p).length : Int) = photons n p := by
  match n, p with
  | 0, 0 | 1, 0 | 0, _+1 => simp [decorations, photons]
  | n+2, 0 => simp [decorations, photons, length_insertAll, decorations_length n 0]
  | n+1, p+1 => simp [decorations, photons, length_insertAll, decorations_length n p]

theorem mem_decorations (d : Decoration n p) : d ∈ decorations n p := by
  obtain ⟨l, nd, mem⟩ := Listed.exists_list (α := Decoration n p)
  have size := QEDCounts.photon_card n p
  change card (Decoration n p) = _ at size
  rw [card, total_list nd mem, List.map_const', List.sum_replicate_int, Int.mul_one,
    ← decorations_length] at size
  apply Classical.byContradiction
  intro absent
  have longer := (List.nodup_cons.mpr ⟨absent, decorations_nodup n p⟩).length_le_of_subset
    (l₂ := l) (fun x _ => mem x)
  rw [List.length_cons] at longer
  omega

theorem decorations_empty {n p : Nat} (bad : ¬ ∃ c, n = 2*c+p) : decorations n p = [] := by
  match n, p with
  | 0, 0 => exact absurd ⟨0, rfl⟩ bad
  | 1, 0 | 0, _+1 => simp [decorations]
  | n+2, 0 =>
    have h : ¬ ∃ c, n = 2*c+0 := fun ⟨c, eq⟩ => bad ⟨c+1, by omega⟩
    simp [decorations, insertAll, decorations_empty h]
  | n+1, p+1 =>
    have h : ¬ ∃ c, n = 2*c+p := fun ⟨c, eq⟩ => bad ⟨c, by omega⟩
    simp [decorations, insertAll, decorations_empty h]

/-- The denominator divides exactly for any number of chords and names. -/
theorem count_mul (c p : Nat) :
    (decorations (2*c+p) p).length * (2^c * factorial c) = factorial (2*c+p) := by
  rw [Nat.add_comm (2*c)]
  apply Int.ofNat_inj.mp
  rw [Int.natCast_mul, decorations_length]
  exact QEDCounts.photons_closed p c

theorem count_closed (c p : Nat) :
    (decorations (2*c+p) p).length = factorial (2*c+p) / (2^c * factorial c) := by
  have pos : 0 < factorial c := by
    induction c with
    | zero => exact Nat.zero_lt_one
    | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih
  rw [← count_mul, Nat.mul_div_cancel _ (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) pos)]

/-- The executable canonical tables. -/
def tables (n p : Nat) : List Graph := (decorations n p).map encode

theorem tables_nodup (n p : Nat) : (tables n p).Nodup := by
  rw [tables, List.Nodup, List.pairwise_map]
  exact (decorations_nodup n p).imp fun ne eq => ne (encode_inj eq)

theorem mem_tables {g : Graph} : g ∈ tables n p ↔ Rooted g n p := by
  rw [tables, List.mem_map]
  exact ⟨fun ⟨d, _, eq⟩ => eq ▸ encode_rooted d,
    fun r => ⟨_, mem_decorations _, encode_decode r⟩⟩

theorem tables_length (n p : Nat) : (tables n p).length = (photons n p).toNat := by
  rw [tables, List.length_map, ← decorations_length, Int.toNat_natCast]

theorem four_photons : (tables 7 3).length = 630 := by rw [tables_length]; decide +kernel
theorem six_photons : (tables 9 5).length = 45360 := by rw [tables_length]; decide +kernel

end Canon.QEDChords
