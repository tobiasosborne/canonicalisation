import Canon.OpenClasses

/-!
# Counting partial typed gluings

The count uses only the type of each left leg and the number of available
right legs of each type. Types on the right are already dualised.
The proof counts labelled matchings, including the choices of equal-type
legs. Combining with orbit sizes eliminates the count premise of gluings_exhaust.
-/

namespace Canon.Open

open Chain Embedding CosetCheck
open Schreier (Generated)

namespace PairCount

variable {X Y : Type}

private theorem union {P Q R : X → Prop} {a b : Nat} (p : HasOrder P a) (q : HasOrder Q b)
    (disjoint : ∀ x, P x → Q x → False) (same : ∀ x, R x ↔ P x ∨ Q x) : HasOrder R (a+b) := by
  obtain ⟨xs, dx, memx, rfl⟩ := p
  obtain ⟨ys, dy, memy, rfl⟩ := q
  refine ⟨xs ++ ys, List.nodup_append.mpr ⟨dx, dy, ?_⟩, ?_, List.length_append⟩
  · rintro x hx _ hy rfl
    exact disjoint x ((memx _).mp hx) ((memy _).mp hy)
  · intro x
    rw [List.mem_append, memx, memy, same]

private theorem branches {p : X → Y → Prop} {xs : List X} {n : Nat}
    (nd : xs.Nodup) (size : ∀ x ∈ xs, HasOrder (p x) n)
    (unique : ∀ x y z, p x z → p y z → x = y) :
    HasOrder (fun z => ∃ x ∈ xs, p x z) (xs.length * n) := by
  induction xs with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    obtain ⟨head, rest⟩ := List.forall_mem_cons.mp size
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    apply union head (ih tail rest)
    · rintro z h ⟨y, hy, q⟩
      exact fresh (unique x y z h q ▸ hy)
    · simp

variable {l r : Nat} {T : Type}

private abbrev Table (l r : Nat) := Fin l → Option (Fin r)

private abbrev tail (f : Table (l+1) r) : Table l r := fun i => f i.succ

private theorem extend_order (v : Option (Fin r)) {P : Table l r → Prop} {Q : Table (l+1) r → Prop}
    {k : Nat} (h : HasOrder P k) (same : ∀ f, f 0 = v → (Q f ↔ P (tail f))) :
    HasOrder (fun f => f 0 = v ∧ Q f) k := by
  let extend (x : Table l r) : Table (l+1) r := Fin.cases v x
  have undo (x : Table l r) : tail (extend x) = x := rfl
  obtain ⟨xs, nd, mem, rfl⟩ := h
  refine ⟨xs.map extend, List.pairwise_map.mpr (nd.imp ?_), ?_, List.length_map _⟩
  · exact fun ne eq => ne (congrArg tail eq)
  · intro f
    rw [List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨rfl, (same _ rfl).mpr (by rw [undo]; exact (mem x).mp hx)⟩
    · rintro ⟨hv, hq⟩
      refine ⟨_, (mem _).mpr ((same _ hv).mp hq), ?_⟩
      funext i
      exact Fin.cases (motive := fun i => extend (tail f) i = f i) hv.symm (fun _ => rfl) i

private structure Valid (a : Fin l → T) (b : Fin r → T) (ys : List (Fin r))
    (k : Nat) (f : Table l r) : Prop where
  allowed : ∀ i j, f i = some j → j ∈ ys ∧ a i = b j
  unique : ∀ i i' j, f i = some j → f i' = some j → i = i'
  pairs : (List.ofFn f).countP Option.isSome = k

variable {a : Fin (l+1) → T} {b : Fin r → T} {ys : List (Fin r)}
  {f : Table (l+1) r} {k : Nat} {j : Fin r}

private theorem empty_row (h : f 0 = none) :
    Valid a b ys k f ↔ Valid (fun i => a i.succ) b ys k (tail f) := by
  constructor
  · intro v
    refine ⟨fun i => v.allowed i.succ, fun i i' j hi hi' =>
      Fin.succ_inj.mp (v.unique _ _ j hi hi'), ?_⟩
    simpa [List.ofFn_succ, h, List.countP_cons, tail] using v.pairs
  · intro v
    constructor
    · intro i
      cases i using Fin.cases with
      | zero => simp [h]
      | succ i => exact v.allowed i
    · intro i i' j hi hi'
      cases i using Fin.cases <;> cases i' using Fin.cases <;> try simp [h] at hi hi'
      exact congrArg Fin.succ (v.unique _ _ _ hi hi')
    · simpa [List.ofFn_succ, h, List.countP_cons, tail] using v.pairs

private theorem paired_row (nd : ys.Nodup) (hj : j ∈ ys) (eq : a 0 = b j)
    (h : f 0 = some j) :
    Valid a b ys (k+1) f ↔ Valid (fun i => a i.succ) b (ys.erase j) k (tail f) := by
  constructor
  · intro v
    refine ⟨?_, fun i i' t hi hi' => Fin.succ_inj.mp (v.unique _ _ t hi hi'), ?_⟩
    · intro i t ht
      obtain ⟨ok, e⟩ := v.allowed i.succ t ht
      refine ⟨nd.mem_erase_iff.mpr ⟨?_, ok⟩, e⟩
      rintro rfl
      exact Fin.succ_ne_zero i (v.unique _ _ t ht h)
    · simpa [List.ofFn_succ, h, List.countP_cons, tail] using v.pairs
  · intro v
    constructor
    · intro i t ht
      cases i using Fin.cases with
      | zero =>
        obtain rfl := Option.some.inj (h.symm.trans ht)
        exact ⟨hj, eq⟩
      | succ i =>
        obtain ⟨ok, e⟩ := v.allowed i t ht
        exact ⟨(nd.mem_erase_iff.mp ok).2, e⟩
    · intro i i' t hi hi'
      cases i using Fin.cases <;> cases i' using Fin.cases
      · rfl
      · exact absurd (Option.some.inj (hi.symm.trans h))
          (nd.mem_erase_iff.mp (v.allowed _ t hi').1).1
      · exact absurd (Option.some.inj (hi'.symm.trans h))
          (nd.mem_erase_iff.mp (v.allowed _ t hi).1).1
      · exact congrArg Fin.succ (v.unique _ _ _ hi hi')
    · simpa [List.ofFn_succ, h, List.countP_cons, tail] using v.pairs

variable [DecidableEq T]

def capacity (b : Fin r → T) (ys : List (Fin r)) (t : T) : Nat :=
  ys.countP fun j => decide (t = b j)

def use (q : T → Nat) (c t : T) : Nat := q t - if t = c then 1 else 0

def count : List T → (T → Nat) → Nat → Nat
  | [], _, k => if k = 0 then 1 else 0
  | _::_, _, 0 => 1
  | c::cs, q, k+1 => count cs q (k+1) + q c * count cs (use q c) k

private theorem capacity_erase (hj : j ∈ ys) (eq : a 0 = b j) :
    capacity b (ys.erase j) = use (capacity b ys) (a 0) := by
  funext t
  unfold use capacity
  rw [eq, (List.perm_cons_erase hj).countP_eq, List.countP_cons]
  simp only [decide_eq_true_eq, Nat.add_sub_cancel]

omit [DecidableEq T] in
private theorem no_pairs (a : Fin l → T) (b : Fin r → T) (ys : List (Fin r)) :
    HasOrder (Valid a b ys 0) 1 := by
  refine ⟨[fun _ => none], by simp, fun f => ?_, rfl⟩
  rw [List.mem_singleton]
  constructor
  · rintro rfl
    exact ⟨by simp, by simp, List.countP_eq_zero.mpr (by simp [List.mem_ofFn])⟩
  · intro v
    funext i
    have := List.countP_eq_zero.mp v.pairs _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    simpa using this

private theorem table_count (a : Fin l → T) (b : Fin r → T) (nd : ys.Nodup) (k : Nat) :
    HasOrder (Valid a b ys k) (count (List.ofFn a) (capacity b ys) k) := by
  induction l generalizing ys k with
  | zero =>
    cases k with
    | zero => exact no_pairs _ _ _
    | succ k =>
      refine ⟨[], by simp, fun f => ?_, rfl⟩
      simp only [List.not_mem_nil, false_iff]
      intro h
      simpa using h.pairs
  | succ l ih =>
    rw [List.ofFn_succ]
    cases k with
    | zero => exact no_pairs _ _ _
    | succ k =>
      let cs := fun i : Fin l => a i.succ
      let targets := ys.filter fun j => decide (a 0 = b j)
      let branch := fun (j : Fin r) (f : Table (l+1) r) =>
        f 0 = some j ∧ Valid a b ys (k+1) f
      have off := extend_order (Q := Valid a b ys (k+1)) none (ih cs nd (k+1))
        (fun _ => empty_row)
      have on : ∀ j ∈ targets, HasOrder (branch j)
          (count (List.ofFn cs) (use (capacity b ys) (a 0)) k) := by
        intro j hj
        obtain ⟨ok, eq⟩ := List.mem_filter.mp hj
        have eq := of_decide_eq_true eq
        have sub := ih cs (nd.erase j) k
        rw [capacity_erase ok eq] at sub
        exact extend_order (Q := Valid a b ys (k+1)) (some j) sub
          (fun _ => paired_row nd ok eq)
      have all := branches (xs := targets) (List.Pairwise.filter _ nd) on
        (fun _ _ _ h h' => Option.some.inj (h.1.symm.trans h'.1))
      rw [count, show capacity b ys (a 0) = targets.length from List.countP_eq_length_filter]
      apply union off all
      · rintro f h ⟨_, _, h'⟩
        cases h.1.symm.trans h'.1
      · intro f
        constructor
        · intro v
          cases h : f 0 with
          | none => exact .inl ⟨rfl, v⟩
          | some j =>
            obtain ⟨ok, eq⟩ := v.allowed 0 j h
            exact .inr ⟨j, List.mem_filter.mpr ⟨ok, decide_eq_true eq⟩, h, v⟩
        · rintro (⟨_, v⟩ | ⟨_, _, _, v⟩) <;> exact v

end PairCount

variable {l r h h' : Nat} {T : Type} {k : Nat}

/-- A matching of exactly k pairs, joining equal colours. Use dual types
for the colours of the right boundary. -/
def Matching.Typed (a : Fin l → T) (b : Fin r → T) (k : Nat) (f : Matching l r) : Prop :=
  (∀ i j, f.right i = some j → a i = b j) ∧ (List.ofFn f.right).countP Option.isSome = k

/-- Count by choices of the partner of the next left leg, grouping
all remaining right legs of the required colour in one branch. -/
def typedCount [DecidableEq T] (a : Fin l → T) (b : Fin r → T) (k : Nat) : Nat :=
  PairCount.count (List.ofFn a) (PairCount.capacity b (List.finRange r)) k

theorem typed_order [DecidableEq T] (a : Fin l → T) (b : Fin r → T) (k : Nat) :
    HasOrder (Matching.Typed a b k) (typedCount a b k) := by
  refine order_of_code (code := Matching.right) (fun _ _ => Matching.ext) ?_
  have eq : (fun t => ∃ f, Matching.Typed a b k f ∧ f.right = t) =
      PairCount.Valid a b (List.finRange r) k := by
    funext t
    apply propext
    constructor
    · rintro ⟨f, ⟨ok, len⟩, rfl⟩
      refine ⟨fun i j h => ⟨List.mem_finRange _, ok i j h⟩, ?_, len⟩
      intro i i' j hi hi'
      exact Option.some.inj (((f.partner i j).mp hi).symm.trans ((f.partner i' j).mp hi'))
    · intro v
      classical
      let left (j : Fin r) : Option (Fin l) :=
        if hit : ∃ i, t i = some j then some hit.choose else none
      have partner (i : Fin l) (j : Fin r) : t i = some j ↔ left j = some i := by
        unfold left
        split
        · rename_i hit
          rw [Option.some.injEq]
          exact ⟨fun e => v.unique _ _ _ hit.choose_spec e, fun e => e ▸ hit.choose_spec⟩
        · rename_i miss
          exact ⟨fun e => absurd ⟨i, e⟩ miss, by simp⟩
      exact ⟨⟨t, left, partner⟩, ⟨fun i j e => (v.allowed i j e).2, v.pairs⟩, rfl⟩
  rw [eq]
  exact PairCount.table_count a b (List.nodup_finRange _) k

private theorem pull_perm (p : Perm l) :
    (List.ofFn p.pull).Perm (List.finRange l) := by
  have nd : (List.ofFn p.pull).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    simp only [List.getElem_ofFn] at eq
    have := congrArg p.push eq
    rw [p.push_pull, p.push_pull] at this
    exact (Nat.ne_of_lt lt) (congrArg Fin.val this)
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange l)).mpr
  intro i
  exact iff_of_true (List.mem_ofFn.mpr ⟨_, p.pull_push i⟩) (List.mem_finRange i)

def Preserves (a : Fin l → T) (g : SignedPerm l h) : Prop :=
  ∀ i, a (g.position.push i) = a i

theorem Matching.Typed.act {a : Fin l → T} {b : Fin r → T} {f : Matching l r}
    (v : f.Typed a b k) (g : SignedPerm l h × SignedPerm r h')
    (left : Preserves a g.1) (right : Preserves b g.2) :
    Matching.Typed a b k ((Matching.action h h').act f g) := by
  constructor
  · intro i j eq
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp eq
    have he := left (g.1.position.pull i)
    rw [g.1.position.push_pull] at he
    exact he.trans ((v.1 _ _ hz).trans (right z).symm)
  · let step := fun i => (f.right i).map g.2.position.push
    have same := ((pull_perm g.1.position).map step).countP_eq Option.isSome
    rw [List.map_ofFn] at same
    have e : (List.finRange l).map step = (List.ofFn f.right).map (Option.map g.2.position.push) := by
      simp only [List.finRange, List.map_ofFn, Function.comp_def, step]
    rw [e, List.countP_map] at same
    simp only [Function.comp_def, Option.isSome_map] at same
    exact same.trans v.2

theorem preserves_generated {a : Fin l → T} {S : List (SignedPerm l h)}
    (ok : ∀ s ∈ S, Preserves a s) {g : SignedPerm l h}
    (mem : Generated (group l h) S g) : Preserves a g := by
  induction mem with
  | one => exact fun _ => rfl
  | gen hm => exact ok _ hm
  | mul _ _ ih ih' => exact fun i => (ih' _).trans (ih i)
  | @inv g _ ih =>
    intro i
    have := ih (g.position.pull i)
    rw [g.position.push_pull] at this
    exact this.symm

/-- No assumption about the number of typed matchings or closure of
the set remains. It suffices to check types on the supplied generators. -/
theorem typed_gluings_exhaust [DecidableEq T] {a : Fin l → T} {b : Fin r → T}
    {ν : Perm (l+r)} {S : List (SignedPerm l h)} {S' : List (SignedPerm r h')}
    (left : ∀ s ∈ S, Preserves a s) (right : ∀ s ∈ S', Preserves b s)
    {reps : List (Entry (Matching l r) (l+r) (l+r+1+h+h'))}
    (inside : ∀ x ∈ reps, x.object.Typed a b k)
    (checked : ∀ x ∈ reps, CosetCheck.Verified (problem (gluing ν h h')
      (pairGenerators (group l h) (group r h') S S')
      (gluingWord ν h h' x.object)) x.claim x.counts)
    (distinct : reps.Pairwise fun x y => x.claim.image ≠ y.claim.image)
    (mass : (reps.map fun x => x.counts.orbit).sum = typedCount a b k)
    {f : Matching l r} (hf : f.Typed a b k) :
    ∃ x ∈ reps, ∃ g, Both (Generated (group l h) S) (Generated (group r h') S') g ∧
      (Matching.action h h').act x.object g = f :=
  gluings_exhaust (typed_order a b k)
    (fun _ g v mem => v.act g (preserves_generated left mem.1) (preserves_generated right mem.2))
    inside checked distinct mass hf

namespace Examples

theorem scalar_count : typedCount (fun _ : Fin 3 => 0) (fun _ : Fin 4 => 0) 2 = 36 := by
  decide +kernel

/-- Either both pairs have the first colour (two choices), or one has
each colour (four choices). -/
theorem two_colours : typedCount (fun i : Fin 3 => decide (i.val < 2))
    (fun i : Fin 3 => decide (i.val < 2)) 2 = 6 := by decide +kernel

theorem incompatible : typedCount (fun _ : Fin 2 => 0) (fun _ : Fin 3 => 1) 1 = 0 := by
  decide +kernel

end Examples
end Canon.Open
