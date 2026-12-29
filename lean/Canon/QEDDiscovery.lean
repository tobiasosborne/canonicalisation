import Canon.CycleSymmetry

/-!
# First contact with a fermion component

A rooted core is presented by a photon mate and an ordered block at
every possible entry. On a line the block starts at the source, on a
circle at the entry itself. The mate of the single pinned photon, when
there is one, may be the vertex itself. The line bit is carried as data.

The first-contact order is computed without searching permutations.
`unique_numbering` proves existence and uniqueness of a renaming into
construction order. This applies to arbitrarily many repeated circles.
-/

namespace Canon.QEDDiscovery

open CycleSymmetry (Bij)

variable {n : Nat}
abbrev Renaming (n : Nat) := Bij (Fin n) (Fin n)

structure Core (n : Nat) where
  root : Fin n
  mate : Fin n → Fin n
  block : Fin n → List (Fin n)
  line : Fin n → Bool

variable (g : Core n)

/-- Closure under a whole strand. Rotated lists need only agree as sets. -/
def Whole (s : List (Fin n)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ g.block x, y ∈ s

/-- Only partition and connectedness assumptions are needed. In particular
the stronger involution law on photon edges need not be assumed here. -/
structure Valid : Prop where
  here : ∀ x, x ∈ g.block x
  distinct : ∀ x, (g.block x).Nodup
  partition : ∀ x, Whole g (g.block x)
  mutual_mem : ∀ a b, a ∈ g.block b → b ∈ g.block a
  connected : ∀ s, g.root ∈ s → Whole g s →
    (∀ x ∈ s, g.mate x ∈ s) → ∀ x, x ∈ s

/-- Scanning the available photon ports, skip chords: both endpoints
are already present, so processing them cannot introduce a new vertex. -/
def contact (s : List (Fin n)) :=
  s.find? fun v => decide (g.mate v ∉ s)

def grow : Nat → List (Fin n) → List (Fin n)
  | 0, s => s
  | k+1, s =>
    match contact g s with
    | none => s
    | some x => grow k (s ++ g.block (g.mate x))

def order := grow g n (g.block g.root)

private theorem full {s : List (Fin n)} (d : s.Nodup) : s.length ≤ n := by
  simpa using d.length_le_of_subset (l₂ := List.finRange n) (fun _ _ => List.mem_finRange _)

private theorem extend (h : Valid g) {s : List (Fin n)} (d : s.Nodup) (w : Whole g s)
    {x : Fin n} (outside : x ∉ s) :
    (s ++ g.block x).Nodup ∧ Whole g (s ++ g.block x) ∧ s.length < (s ++ g.block x).length := by
  refine ⟨List.nodup_append.mpr ⟨d, h.distinct _, ?_⟩, ?_, ?_⟩
  · intro a ha b hb eq
    subst b
    exact outside (w a ha x (h.mutual_mem a x hb))
  · intro a ha b hb
    rcases List.mem_append.mp ha with left | right
    · exact List.mem_append_left _ (w a left b hb)
    · exact List.mem_append_right _ (h.partition x a right b hb)
  · have := List.length_pos_of_mem (h.here x)
    simp only [List.length_append]
    omega

private theorem covers (h : Valid g) {s : List (Fin n)} {k : Nat}
    (d : s.Nodup) (r : g.root ∈ s) (w : Whole g s) (fuel : n < s.length + k) :
    (grow g k s).Nodup ∧ ∀ x, x ∈ grow g k s := by
  induction k generalizing s with
  | zero => have := full d; omega
  | succ k ih =>
    rw [grow]
    split
    · rename_i done
      simp only [contact, List.find?_eq_none, decide_eq_true_eq, Decidable.not_not] at done
      exact ⟨d, h.connected s r w done⟩
    · rename_i x found
      have outside : g.mate x ∉ s := by
        have hit := List.find?_some (show s.find? (fun v => decide (g.mate v ∉ s)) = some x from found)
        exact of_decide_eq_true hit
      obtain ⟨d', w', lt⟩ := extend g h d w outside
      exact ih d' (List.mem_append_left _ r) w' (by omega)

/-- Every vertex is discovered exactly once, with a bound on the fuel. -/
theorem order_exact (h : Valid g) :
    (order g).Nodup ∧ (order g).length = n ∧ ∀ x, x ∈ order g := by
  have pos := List.length_pos_of_mem (h.here g.root)
  obtain ⟨d, all⟩ : (order g).Nodup ∧ ∀ x, x ∈ order g :=
    covers g h (h.distinct _) (h.here _) (h.partition _) (by omega)
  have lower := (List.nodup_finRange n).length_le_of_subset (l₂ := order g) (fun x _ => all x)
  rw [List.length_finRange] at lower
  exact ⟨d, Nat.le_antisymm (full d) lower, all⟩

/-- Push forward all typed incidences, preserving the order within a block. -/
def rename (e : Renaming n) : Core n where
  root := e g.root
  mate v := e (g.mate (e.inv v))
  block v := (g.block (e.inv v)).map e.toFun
  line v := g.line (e.inv v)

private theorem mapped_mem (e : Renaming n) (s : List (Fin n)) (x : Fin n) :
    e x ∈ s.map e.toFun ↔ x ∈ s := by
  constructor
  · intro h
    obtain ⟨a, ha, eq⟩ := List.mem_map.mp h
    exact e.inj eq ▸ ha
  · exact fun h => List.mem_map.mpr ⟨x, h, rfl⟩

theorem contact_rename (e : Renaming n) (s : List (Fin n)) :
    contact (rename g e) (s.map e.toFun) = (contact g s).map e.toFun := by
  have eq : ((fun v => decide ((rename g e).mate v ∉ s.map e.toFun)) ∘ e.toFun) =
      fun x => decide (g.mate x ∉ s) := by
    funext x
    simp [Function.comp, rename, e.left, mapped_mem]
  rw [contact, List.find?_map, eq]
  rfl

theorem grow_rename (e : Renaming n) (s : List (Fin n)) (k : Nat) :
    grow (rename g e) k (s.map e.toFun) = (grow g k s).map e.toFun := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [grow, grow, contact_rename]
    cases contact g s with
    | none => rfl
    | some x =>
      have block : (rename g e).block ((rename g e).mate (e x)) =
          (g.block (g.mate x)).map e.toFun := by simp [rename, e.left]
      simpa only [Option.map_some, block, List.map_append] using
        ih (s ++ g.block (g.mate x))

theorem order_rename (e : Renaming n) : order (rename g e) = (order g).map e.toFun := by
  have first : (rename g e).block (rename g e).root = (g.block g.root).map e.toFun := by
    simp [rename, e.left]
  rw [order, first, grow_rename]
  rfl

/-- The representative condition tested on an already labelled core. -/
def normal : Bool := order g == List.finRange n

/-- The transporter is the inverse of the discovery list. -/
def numbering (h : Valid g) : Renaming n :=
  let b := order_exact g h
  { toFun := fun x => ⟨(order g).idxOf x, Nat.lt_of_lt_of_eq (List.idxOf_lt_length_of_mem (b.2.2 x)) b.2.1⟩
    inv := fun i => (order g)[i.val]'(by rw [b.2.1]; exact i.isLt)
    left := fun _ => List.getElem_idxOf _
    right := fun i => Fin.ext (b.1.idxOf_getElem i.val _) }

theorem numbering_normal (h : Valid g) : normal (rename g (numbering g h)) = true := by
  obtain ⟨d, len, _⟩ := order_exact g h
  rw [normal, beq_iff_eq, order_rename]
  apply List.ext_getElem (by simp [len])
  intro i hi hj
  rw [List.getElem_map, List.getElem_finRange]
  exact Fin.ext (d.idxOf_getElem i _)

/-- Exactly one renaming brings a connected rooted core to first-contact order. -/
theorem unique_numbering (h : Valid g) (e : Renaming n) :
    normal (rename g e) = true ↔ e = numbering g h := by
  constructor
  · intro he
    have hc := numbering_normal g h
    rw [normal, beq_iff_eq, order_rename] at he hc
    exact Bij.ext fun x => List.map_inj_left.mp (he.trans hc.symm) x ((order_exact g h).2.2 x)
  · rintro rfl
    exact numbering_normal g h

end Canon.QEDDiscovery
