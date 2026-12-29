import Canon.BlockSummary

/-!
# Equal-width rows and insertion of an exchangeable block

The reference compares all insertion positions of the next *least* block
in the already minimised tail. It never forms their factorial orbit.
-/

namespace Canon.Blocks

variable {xs : Family Word} {ys : Family (List Word)}
  {a : Answer Word} {b : Answer (List Word)} {n k : Nat} {e : Bool}

def Uniform (n : Nat) (xs : Family Word) : Prop := ∀ u ∈ xs, u.1.length = n

def Rectangle (n k : Nat) (ys : Family (List Word)) : Prop :=
  ∀ v ∈ ys, v.1.length = k ∧ ∀ z ∈ v.1, z.length = n

theorem append_exact {zs : Family Word} {c : Answer Word}
    (ha : Exact xs a) (hc : Exact zs c) (size : Uniform n xs) :
    Exact (cross (· ++ ·) false xs zs) (combine (· ++ ·) false a c) := by
  apply combine_exact ha hc
  intro u hu v hv
  obtain ⟨_, mem⟩ := ha.attain
  have eq : a.image.length = u.1.length := (size _ mem).trans (size _ hu).symm
  constructor
  · rw [List.append_le_append_iff_of_length_eq eq]
    exact (List.le_iff_lt_or_eq.mp (ha.least _ hu)).imp_right fun h => ⟨h, hc.least _ hv⟩
  · exact ⟨fun h => List.append_inj h eq.symm, by rintro ⟨h,k⟩; rw [h,k]⟩

private theorem insert_order {x y : Word} {us vs : List Word} {i : Nat}
    (hxy : x ≤ y) (le : us ≤ vs) (len : us.length = vs.length) (ok : i ≤ us.length) :
    us.insertIdx i x ≤ vs.insertIdx i y ∧
      (vs.insertIdx i y = us.insertIdx i x ↔ y = x ∧ vs = us) := by
  induction i generalizing us vs with
  | zero =>
    rw [List.insertIdx_zero, List.insertIdx_zero, List.cons_le_cons_iff, List.cons.injEq]
    exact ⟨(List.le_iff_lt_or_eq.mp hxy).imp_right fun h => ⟨h, le⟩, Iff.rfl⟩
  | succ i ih =>
    cases us with
    | nil => simp at ok
    | cons u us =>
      cases vs with
      | nil => simp at len
      | cons v vs =>
        rw [List.cons_le_cons_iff] at le
        rw [List.insertIdx_succ_cons, List.insertIdx_succ_cons,
          List.cons_le_cons_iff, List.cons.injEq, List.cons.injEq]
        rcases le with lt | ⟨rfl, h⟩
        · exact ⟨.inl lt, by simp [Ne.symm (Std.ne_of_lt lt)]⟩
        · have step := ih h (Nat.succ.inj len) (Nat.le_of_succ_le_succ ok)
          exact ⟨.inr ⟨rfl, step.1⟩, by simp [step.2]⟩

private theorem flatten_order {us vs : List Word} (h : us ≤ vs)
    (len : us.length = vs.length) (hu : ∀ u ∈ us, u.length = n) (hv : ∀ v ∈ vs, v.length = n) :
    us.flatten ≤ vs.flatten ∧ (vs.flatten = us.flatten ↔ vs = us) := by
  induction us generalizing vs with
  | nil => cases vs <;> simp_all
  | cons u us ih =>
    cases vs with
    | nil => simp at len
    | cons v vs =>
      obtain ⟨su, tu⟩ := List.forall_mem_cons.mp hu
      obtain ⟨sv, tv⟩ := List.forall_mem_cons.mp hv
      have eq := su.trans sv.symm
      rw [List.cons_le_cons_iff] at h
      rw [List.flatten_cons,List.flatten_cons,List.append_le_append_iff_of_length_eq eq]
      constructor
      · rcases h with lt | ⟨same, rest⟩
        · exact .inl lt
        · exact .inr ⟨same, (ih rest (Nat.succ.inj len) tu tv).1⟩
      · refine ⟨fun he => ?_, by rintro he; cases he; rfl⟩
        obtain ⟨rfl, same⟩ := List.append_inj he eq.symm
        have rest := (h.resolve_left (List.lt_irrefl _)).2
        rw [(ih rest (Nat.succ.inj len) tu tv).2.mp same]

theorem flatten_exact (hb : Exact ys b) (rect : Rectangle n k ys) :
    Exact (ys.map fun v => (v.1.flatten, v.2)) (project List.flatten b) := by
  apply project_exact hb
  intro v hv
  obtain ⟨_, mem⟩ := hb.attain
  exact flatten_order (hb.least _ hv) ((rect _ mem).1.trans (rect _ hv).1.symm)
    (rect _ mem).2 (rect _ hv).2

def crossing (e : Bool) (i : Nat) : Bool := e && (i % 2 == 1)

def place (i : Nat) (x : Word) (ys : List Word) := ys.insertIdx i x

/-- Distinguish all k+1 possible positions for the first input occurrence.
Crossing i other blocks contributes i exchanges of sign e. -/
def interleave (e : Bool) (xs : Family Word) (ys : Family (List Word)) :
    Nat → Family (List Word)
  | 0 => cross (place 0) (crossing e 0) xs ys
  | i+1 => interleave e xs ys i ++ cross (place (i+1)) (crossing e (i+1)) xs ys

def insert (e : Bool) (a : Answer Word) (b : Answer (List Word)) :
    Nat → Answer (List Word)
  | 0 => combine (place 0) (crossing e 0) a b
  | i+1 => choose (insert e a b i) (combine (place (i+1)) (crossing e (i+1)) a b)

theorem insert_exact (ha : Exact xs a) (hb : Exact ys b)
    (rect : Rectangle n k ys) {i : Nat} (hi : i ≤ k) :
    Exact (interleave e xs ys i) (insert e a b i) := by
  have atSlot (j : Nat) (ok : j ≤ k) : Exact (cross (place j) (crossing e j) xs ys)
      (combine (place j) (crossing e j) a b) := by
    apply combine_exact ha hb
    intro u hu v hv
    obtain ⟨_, mem⟩ := hb.attain
    have size : b.image.length = k := (rect _ mem).1
    exact insert_order (ha.least _ hu) (hb.least _ hv)
      (size.trans (rect _ hv).1.symm) (size.symm ▸ ok)
  induction i with
  | zero => exact atSlot _ hi
  | succ i ih => exact choose_exact (ih (Nat.le_of_succ_le hi)) (atSlot _ hi)

theorem rectangle_insert (size : Uniform n xs) (rect : Rectangle n k ys)
    {i : Nat} (hi : i ≤ k) : Rectangle n (k+1) (interleave e xs ys i) := by
  have atSlot (j : Nat) (ok : j ≤ k) : Rectangle n (k+1)
      (cross (place j) (crossing e j) xs ys) := by
    intro w hw
    obtain ⟨u, hu, mem⟩ := List.mem_flatMap.mp hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp mem
    obtain ⟨len, widths⟩ := rect _ hv
    have fit : j ≤ v.1.length := len.symm ▸ ok
    simp only [place, List.length_insertIdx, len, List.mem_insertIdx fit]
    exact ⟨by simp [ok], fun _ h => h.elim (fun eq => eq.symm ▸ size _ hu) (widths _)⟩
  induction i with
  | zero => exact atSlot _ hi
  | succ i ih => exact List.forall_mem_append.mpr ⟨ih (Nat.le_of_succ_le hi), atSlot _ hi⟩

theorem interleave_length (e : Bool) (xs : Family Word) (ys : Family (List Word)) (k : Nat) :
    (interleave e xs ys k).length = (k+1) * (xs.length * ys.length) := by
  induction k with
  | zero => simp [interleave, length_cross]
  | succ k ih => rw [interleave, List.length_append, ih, length_cross, Nat.succ_mul (k+1)]

end Canon.Blocks
