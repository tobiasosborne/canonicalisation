import Canon.QuarticCounts.Matchings

/-!
# Fermion lines and flavoured closed loops

A `Flow` joins the outgoing end of every vertex and every source to the
incoming end of a vertex or a sink. Each vertex has a flavour that is constant
along fermion edges. External legs have flavour `0`, so an open line has no
choice and a closed loop has one choice for each flavour.

* `grow` lengthens an edge by one new vertex. `loop` adds a loop of one vertex.
* `total_step` says that these two operations construct every flow once.
* `flow_card` gives the number of flows. It is a product if every loop is
  allowed, and it satisfies a recurrence of two terms if loops must be even.
-/

namespace Canon.QEDCounts

open CycleSymmetry (Bij Size)
open QuarticCounts

variable {A B V V' W I I' O O' : Type} {k : Nat}

/-! ## Bijections -/

/-- A function that is injective and surjective preserves the number of members. -/
theorem card_eq [Listed A] [Listed B] (f : A → B) (inj : ∀ x y, f x = f y → x = y)
    (surj : ∀ y, ∃ x, f x = y) : card A = card B :=
  have spec y := Classical.choose_spec (surj y)
  card_bij ⟨f, fun y => Classical.choose (surj y), fun _ => inj _ _ (spec _), spec⟩

/-- Relabel both parts of a tagged union. -/
def both (f : Bij A B) (g : Bij V W) : Bij (A ⊕ V) (B ⊕ W) where
  toFun := Sum.map f g
  inv := Sum.map f.inv g.inv
  left x := by cases x <;> simp [f.left, g.left]
  right x := by cases x <;> simp [f.right, g.right]

/-- Relabel the listed members of an option. -/
def some' (f : Bij A B) : Bij (Option A) (Option B) where
  toFun := Option.map f
  inv := Option.map f.inv
  left x := by cases x <;> simp [f.left]
  right x := by cases x <;> simp [f.right]

/-- Separate the last member. -/
def last (n : Nat) : Bij (Fin (n + 1)) (Option (Fin n)) where
  toFun i := if h : i.val < n then some ⟨i, h⟩ else none
  inv x := x.elim (Fin.last n) Fin.castSucc
  left i := by
    split
    · rfl
    · exact Fin.ext (by have := i.isLt; simp; omega)
  right x := by cases x <;> simp

open Classical in
/-- Exchange two points. -/
noncomputable def swap (a b : A) : Bij A A where
  toFun x := if x = a then b else if x = b then a else x
  inv x := if x = a then b else if x = b then a else x
  left x := by grind
  right x := by grind

/-- Any point can take the place of the separated member. -/
theorem point (e : Bij A (Option B)) (a : A) : ∃ f : Bij A (Option B), f a = none :=
  ⟨(swap a (e.inv none)).trans e, by simp [Bij.trans, swap, e.right]⟩

/-! ## Flows -/

/-- The flavour of a vertex, or `0` for an external leg. -/
def paint (c : V → Fin (k + 1)) : V ⊕ A → Fin (k + 1) := Sum.elim c fun _ => 0

/-- Fermion edges between labelled vertices, sources `I` and sinks `O`, with
`k + 1` flavours. -/
structure Flow (k : Nat) (V I O : Type) where
  next : Bij (V ⊕ I) (V ⊕ O)
  flavour : V → Fin (k + 1)
  keeps : ∀ x, paint flavour (next x) = paint flavour x

namespace Flow

@[ext] theorem ext {d e : Flow k V I O} (next : ∀ x, d.next x = e.next x)
    (flavour : ∀ v, d.flavour v = e.flavour v) : d = e := by
  cases d
  cases e
  congr
  · exact Bij.ext next
  · exact funext flavour

instance [Listed V] [Listed I] [Listed O] : Listed (Flow k V I O) :=
  .of_injective (fun d => (d.next, d.flavour)) fun h =>
    ext (fun _ => by rw [(Prod.mk.inj h).1]) fun _ => by rw [(Prod.mk.inj h).2]

/-- Rename vertices, sources and sinks. -/
def map (v : Bij V V') (i : Bij I I') (o : Bij O O') (d : Flow k V I O) : Flow k V' I' O' where
  next := ((both v i).symm.trans d.next).trans (both v o)
  flavour x := d.flavour (v.inv x)
  keeps x := by
    have paint_map {L L' : Type} (l : Bij L L') (y : V ⊕ L) :
        paint (fun x => d.flavour (v.inv x)) (both v l y) = paint d.flavour y := by
      cases y <;> simp [paint, both, v.left]
    show paint _ (both v o (d.next ((both v i).inv x))) = _
    rw [paint_map, d.keeps]
    exact (paint_map i _).symm.trans (congrArg _ ((both v i).right x))

theorem map_next (v : Bij V V') (i : Bij I I') (o : Bij O O') (d : Flow k V I O) (x : V ⊕ I) :
    (d.map v i o).next (both v i x) = both v o (d.next x) :=
  congrArg (fun y => both v o (d.next y)) ((both v i).left x)

theorem map_symm (v : Bij V V') (i : Bij I I') (o : Bij O O') (d : Flow k V I O) :
    (d.map v i o).map v.symm i.symm o.symm = d := by
  refine ext (fun x => ?_) fun x => congrArg d.flavour (v.left x)
  show (both v o).inv (both v o (d.next ((both v i).inv (both v i x)))) = _
  rw [(both v o).left, (both v i).left]

/-- Renaming is a bijection of flows. -/
def rename (v : Bij V V') (i : Bij I I') (o : Bij O O') : Bij (Flow k V I O) (Flow k V' I' O') :=
  ⟨map v i o, map v.symm i.symm o.symm, map_symm v i o, map_symm v.symm i.symm o.symm⟩

/-! ### Even loops -/

/-- The vertices have two colours that alternate along fermion edges. An open
line always has such a colouring, a closed loop has one if its length is even. -/
def Alternates (d : Flow k V I O) : Prop :=
  ∃ s : V → Bool, ∀ v w, d.next (.inl v) = .inl w → s w = !s v

theorem Alternates.map {d : Flow k V I O} (h : d.Alternates) (v : Bij V V') (i : Bij I I')
    (o : Bij O O') : (d.map v i o).Alternates := by
  obtain ⟨s, alt⟩ := h
  refine ⟨fun x => s (v.inv x), fun x y e => alt _ _ ?_⟩
  have := d.map_next v i o (.inl (v.inv x))
  rw [show both v i (.inl (v.inv x)) = .inl x from congrArg Sum.inl (v.right x), e] at this
  rw [← (both v o).left (d.next (.inl (v.inv x))), ← this]
  rfl

theorem alternates_map {d : Flow k V I O} (v : Bij V V') (i : Bij I I') (o : Bij O O') :
    (d.map v i o).Alternates ↔ d.Alternates :=
  ⟨fun h => d.map_symm v i o ▸ h.map v.symm i.symm o.symm, fun h => h.map v i o⟩

/-! ### Adding one vertex -/

open Classical in
/-- Put a new vertex on the edge that leaves `a`. -/
noncomputable def grow (a : V ⊕ I) (d : Flow k V I O) : Flow k (Option V) I O where
  next :=
    { toFun := fun
        | .inl none => (d.next a).map some id
        | .inl (some v) => if .inl v = a then .inl none else (d.next (.inl v)).map some id
        | .inr i => if .inr i = a then .inl none else (d.next (.inr i)).map some id
      inv := fun
        | .inl none => a.map some id
        | .inl (some w) =>
          if d.next.inv (.inl w) = a then .inl none else (d.next.inv (.inl w)).map some id
        | .inr o =>
          if d.next.inv (.inr o) = a then .inl none else (d.next.inv (.inr o)).map some id
      left := fun x => by
        have back (z : V ⊕ I) : (match (d.next z).map some id with
            | .inl none => a.map some id
            | .inl (some w) =>
              if d.next.inv (.inl w) = a then .inl none else (d.next.inv (.inl w)).map some id
            | .inr o =>
              if d.next.inv (.inr o) = a then .inl none else (d.next.inv (.inr o)).map some id) =
            if z = a then (.inl none : Option V ⊕ I) else z.map some id := by
          have h := d.next.left z
          cases e : d.next z <;> rw [e] at h <;> simp [h]
        match x with
        | .inl none => exact (back a).trans (ite_eq_left rfl)
        | .inl (some v) =>
          by_cases e : .inl v = a
          · simp [← e]
          · simpa [e] using back (.inl v)
        | .inr i =>
          by_cases e : .inr i = a
          · simp [← e]
          · simpa [e] using back (.inr i)
      right := fun y => by
        have back (z : V ⊕ I) (ne : z ≠ a) : (match z.map some id with
            | .inl none => (d.next a).map some id
            | .inl (some v) => if .inl v = a then .inl none else (d.next (.inl v)).map some id
            | .inr i => if .inr i = a then .inl none else (d.next (.inr i)).map some id) =
            ((d.next z).map some id : Option V ⊕ O) := by
          cases z <;> simp [ne]
        match y with
        | .inl none => cases a <;> simp
        | .inl (some w) =>
          by_cases e : d.next.inv (.inl w) = a
          · simp [← e, d.next.right]
          · simpa [e, d.next.right] using back _ e
        | .inr o =>
          by_cases e : d.next.inv (.inr o) = a
          · simp [← e, d.next.right]
          · simpa [e, d.next.right] using back _ e }
  flavour x := x.elim (paint d.flavour a) d.flavour
  keeps x := by
    have paint_some {L : Type} (z : V ⊕ L) :
        paint (fun x : Option V => x.elim (paint d.flavour a) d.flavour) (z.map some id) =
          paint d.flavour z := by cases z <;> rfl
    match x with
    | .inl none => exact (paint_some _).trans (d.keeps a)
    | .inl (some v) =>
      show paint _ (if _ then _ else _) = _
      split
      · next e => rw [← e]; rfl
      · exact (paint_some _).trans (d.keeps _)
    | .inr i =>
      show paint _ (if _ then _ else _) = _
      split
      · next e => rw [← e]; rfl
      · exact (paint_some _).trans (d.keeps _)

/-- Add a closed loop of one vertex. -/
def loop (c : Fin (k + 1)) (d : Flow k V I O) : Flow k (Option V) I O where
  next :=
    { toFun := fun
        | .inl none => .inl none
        | .inl (some v) => (d.next (.inl v)).map some id
        | .inr i => (d.next (.inr i)).map some id
      inv := fun
        | .inl none => .inl none
        | .inl (some w) => (d.next.inv (.inl w)).map some id
        | .inr o => (d.next.inv (.inr o)).map some id
      left := fun x => by
        match x with
        | .inl none => rfl
        | .inl (some v) =>
          have h := d.next.left (.inl v)
          cases e : d.next (.inl v) <;> rw [e] at h <;> simp [e, h]
        | .inr i =>
          have h := d.next.left (.inr i)
          cases e : d.next (.inr i) <;> rw [e] at h <;> simp [e, h]
      right := fun y => by
        match y with
        | .inl none => rfl
        | .inl (some v) =>
          have h := d.next.right (.inl v)
          cases e : d.next.inv (.inl v) <;> rw [e] at h <;> simp [e, h]
        | .inr i =>
          have h := d.next.right (.inr i)
          cases e : d.next.inv (.inr i) <;> rw [e] at h <;> simp [e, h] }
  flavour x := x.elim c d.flavour
  keeps x := by
    have paint_some {L : Type} (z : V ⊕ L) :
        paint (fun x : Option V => x.elim c d.flavour) (z.map some id) =
          paint d.flavour z := by cases z <;> rfl
    match x with
    | .inl none => rfl
    | .inl (some v) => exact (paint_some _).trans (d.keeps _)
    | .inr i => exact (paint_some _).trans (d.keeps _)

/-- A member of the old types among the new ones. -/
abbrev old {L : Type} (z : V ⊕ L) : Option V ⊕ L := z.map some id

theorem old_inj {L : Type} {y z : V ⊕ L} (h : old y = old z) : y = z := by
  cases y <;> cases z <;> simp_all

theorem old_ne {L : Type} (z : V ⊕ L) : old z ≠ .inl none := by cases z <;> simp

theorem exists_old {L : Type} {y : Option V ⊕ L} (h : y ≠ .inl none) : ∃ z, old z = y := by
  match y with
  | .inl none => exact absurd rfl h
  | .inl (some v) => exact ⟨.inl v, rfl⟩
  | .inr l => exact ⟨.inr l, rfl⟩

open Classical in
theorem grow_old (a : V ⊕ I) (d : Flow k V I O) (z : V ⊕ I) :
    (d.grow a).next (old z) = if z = a then .inl none else old (d.next z) := by
  cases z <;> rfl

theorem grow_new (a : V ⊕ I) (d : Flow k V I O) :
    (d.grow a).next (.inl none) = old (d.next a) := rfl

theorem loop_old (c : Fin (k + 1)) (d : Flow k V I O) (z : V ⊕ I) :
    (d.loop c).next (old z) = old (d.next z) := by cases z <;> rfl

open Classical in
/-- The vertex after `z` when the new vertex is skipped. -/
private theorem skip (e : Bij (Option V ⊕ I) (Option V ⊕ O)) (z : V ⊕ I) :
    ∃ w : V ⊕ O, old w = if e (old z) = .inl none then e (.inl none) else e (old z) := by
  apply exists_old
  split
  · next h => exact fun h' => old_ne z (e.inj (h.trans h'.symm))
  · assumption

open Classical in
private theorem skip_skip (e : Bij (Option V ⊕ I) (Option V ⊕ O)) (z : V ⊕ I) :
    Classical.choose (skip e.symm (Classical.choose (skip e z))) = z := by
  apply old_inj
  rw [Classical.choose_spec (skip e.symm _), Classical.choose_spec (skip e z)]
  show (if e.inv (ite _ _ _) = _ then e.inv _ else e.inv (ite _ _ _)) = _
  by_cases h : e (old z) = .inl none
  · simp only [h, ite_true, e.left]
    rw [← h, e.left]
  · simp only [h, ite_false, e.left, ite_eq_right (old_ne z)]

/-- Take the new vertex out of its edge or loop. -/
noncomputable def shrink (d : Flow k (Option V) I O) : Flow k V I O where
  next := ⟨fun z => Classical.choose (skip d.next z),
    fun w => Classical.choose (skip d.next.symm w), skip_skip d.next, skip_skip d.next.symm⟩
  flavour v := d.flavour (some v)
  keeps z := by
    have paint_old {L : Type} (w : V ⊕ L) :
        paint (fun v => d.flavour (some v)) w = paint d.flavour (old w) := by cases w <;> rfl
    rw [paint_old, paint_old]
    show paint d.flavour (old (Classical.choose (skip d.next z))) = _
    rw [Classical.choose_spec (skip d.next z)]
    split
    · next h =>
      have := d.keeps (old z)
      rw [h] at this
      exact (d.keeps _).trans this
    · exact d.keeps _

open Classical in
private theorem shrink_next (d : Flow k (Option V) I O) (z : V ⊕ I) :
    old (d.shrink.next z) =
      if d.next (old z) = .inl none then d.next (.inl none) else d.next (old z) :=
  Classical.choose_spec (skip d.next z)

theorem shrink_grow (a : V ⊕ I) (d : Flow k V I O) : (d.grow a).shrink = d :=
  ext (fun z => old_inj (by
    rw [shrink_next, grow_old, grow_new]
    by_cases h : z = a
    · simp [h]
    · rw [ite_eq_right h, ite_eq_right (old_ne _)])) fun _ => rfl

theorem shrink_loop (c : Fin (k + 1)) (d : Flow k V I O) : (d.loop c).shrink = d :=
  ext (fun z => old_inj (by rw [shrink_next, loop_old, ite_eq_right (old_ne _)])) fun _ => rfl

theorem grow_shrink (d : Flow k (Option V) I O) (a : V ⊕ I) (h : d.next (old a) = .inl none) :
    d.shrink.grow a = d := by
  have new : (d.shrink.grow a).next (.inl none) = d.next (.inl none) := by
    rw [grow_new, shrink_next, ite_eq_left h]
  refine ext (fun x => ?_) fun x => ?_
  · by_cases e : x = .inl none
    · rw [e, new]
    · obtain ⟨z, rfl⟩ := exists_old e
      rw [grow_old]
      by_cases e : z = a
      · rw [ite_eq_left e, e, h]
      · rw [ite_eq_right e, shrink_next, ite_eq_right fun h' => e (old_inj (d.next.inj (h'.trans h.symm)))]
  · cases x with
    | some v => rfl
    | none =>
      have : paint d.flavour (Sum.inl none : Option V ⊕ O) = paint d.flavour (old a) := by
        rw [← h, d.keeps]
      refine Eq.trans ?_ this.symm
      cases a <;> rfl

theorem loop_shrink (d : Flow k (Option V) I O) (h : d.next (.inl none) = .inl none) :
    d.shrink.loop (d.flavour none) = d := by
  refine ext (fun x => ?_) fun x => ?_
  · by_cases e : x = .inl none
    · rw [e, h]; rfl
    · obtain ⟨z, rfl⟩ := exists_old e
      rw [loop_old, shrink_next, ite_eq_right fun h' => old_ne z (d.next.inj (h'.trans h.symm))]
  · cases x <;> rfl

/-- The old edges and the flavours of a new loop. -/
abbrev Place (k : Nat) (V I : Type) := (V ⊕ I) ⊕ Fin (k + 1)

/-- Add a new vertex in the given place. -/
noncomputable def add (d : Flow k V I O) : Place k V I → Flow k (Option V) I O
  | .inl a => d.grow a
  | .inr c => d.loop c

/-- Every flow on one more vertex arises once. -/
theorem total_step [Listed V] [Listed I] [Listed O] (f : Flow k (Option V) I O → Int) :
    total f = total fun p : Place k V I => total fun d => f (add d p) := by
  let key : Bij (Place k V I × Flow k V I O) (Flow k (Option V) I O) := by
    refine ⟨fun p => add p.2 p.1, fun d => (match d.next.inv (.inl none) with
      | .inl none => .inr (d.flavour none)
      | .inl (some v) => .inl (.inl v)
      | .inr i => .inl (.inr i), d.shrink), ?_, ?_⟩
    · intro ⟨p, d⟩
      match p with
      | .inr c => exact Prod.ext rfl (d.shrink_loop c)
      | .inl a =>
        refine Prod.ext ?_ (d.shrink_grow a)
        have : (d.grow a).next.inv (.inl none) = old a := rfl
        simp only [add, this]
        cases a <;> rfl
    · intro d
      have h := d.next.right (.inl none)
      match e : d.next.inv (.inl none) with
      | .inl none => rw [e] at h; exact d.loop_shrink h
      | .inl (some v) => rw [e] at h; exact d.grow_shrink (.inl v) h
      | .inr i => rw [e] at h; exact d.grow_shrink (.inr i) h
  exact (total_bij key f).symm.trans (total_prod _)

/-! ### Counting -/

theorem alternates_loop (c : Fin (k + 1)) (d : Flow k V I O) : ¬(d.loop c).Alternates :=
  fun ⟨s, alt⟩ => by
    have := alt none none rfl
    cases h : s none <;> simp [h] at this

/-- The first vertex of an open line does not affect the closed loops. -/
theorem alternates_first (i : I) (d : Flow k V I O) : (d.grow (.inr i)).Alternates ↔ d.Alternates := by
  constructor
  · intro ⟨s, alt⟩
    refine ⟨fun v => s (some v), fun v w e => alt _ _ ?_⟩
    have := d.grow_old (.inr i) (.inl v)
    rwa [ite_eq_right (by simp), e] at this
  · intro ⟨s, alt⟩
    refine ⟨fun
      | none => (d.next (.inr i)).elim (fun w => !s w) fun _ => true
      | some v => s v, fun v w e => ?_⟩
    match v with
    | none =>
      rw [grow_new] at e
      cases h : d.next (.inr i) with
      | inr o => simp [h] at e
      | inl w' =>
        have : some w' = w := by simpa [h] using e
        subst this
        simp
    | some v =>
      have := d.grow_old (.inr i) (.inl v)
      rw [ite_eq_right (by simp), show old (.inl v) = .inl (some v) from rfl, e] at this
      cases h : d.next (.inl v) with
      | inr o => simp [h] at this
      | inl w' =>
        have : w = some w' := by simpa [h] using this
        subst this
        exact alt _ _ h

/-- Two consecutive new vertices do not affect the other loops. -/
theorem alternates_pair (p : Place k V I) (d : Flow k V I O) :
    ((d.add p).grow (.inl none)).Alternates ↔ d.Alternates := by
  have after : ((d.add p).grow (.inl none)).next (.inl none) = old ((d.add p).next (.inl none)) :=
    rfl
  have within : ((d.add p).grow (.inl none)).next (.inl (some none)) = .inl none := by
    have := (d.add p).grow_old (.inl none) (.inl none)
    rwa [ite_eq_left rfl] at this
  have other (v : V) : ((d.add p).grow (.inl none)).next (.inl (some (some v))) =
      old ((d.add p).next (.inl (some v))) := by
    have := (d.add p).grow_old (.inl none) (.inl (some v))
    rwa [ite_eq_right (by simp)] at this
  -- The old edge that leaves `v`, with or without the new vertices on it.
  have edge (v : V) : (p = .inl (.inl v) ∧ (d.add p).next (.inl (some v)) = .inl none) ∨
      (p ≠ .inl (.inl v) ∧ (d.add p).next (.inl (some v)) = old (d.next (.inl v))) := by
    match p with
    | .inr c => exact .inr ⟨by simp, d.loop_old c (.inl v)⟩
    | .inl a =>
      have := d.grow_old a (.inl v)
      by_cases h : .inl v = a
      · exact .inl ⟨by rw [h], by rwa [ite_eq_left h] at this⟩
      · exact .inr ⟨fun e => h (Sum.inl.inj e).symm, by rwa [ite_eq_right h] at this⟩
  constructor
  · intro ⟨s, alt⟩
    refine ⟨fun v => s (some (some v)), fun v w e => ?_⟩
    rcases edge v with ⟨rfl, h⟩ | ⟨_, h⟩
    · have one := alt (some (some v)) (some none) (by rw [other, h]; rfl)
      have two := alt _ _ within
      have three := alt none (some (some w)) (by
        rw [after, show (d.add (.inl (.inl v))).next (.inl none) = old (d.next (.inl v)) from rfl, e]
        rfl)
      simp only [one, two, three, Bool.not_not]
    · exact alt _ _ (by rw [other, h, e]; rfl)
  · intro ⟨s, alt⟩
    have : ∃ b : Bool, (∀ v, p = .inl (.inl v) → b = !s v) ∧
        ∀ a w, p = .inl a → d.next a = .inl w → b = s w := by
      match p with
      | .inr c => exact ⟨true, by simp, by simp⟩
      | .inl (.inl v) =>
        refine ⟨!s v, fun u e => by cases e; rfl, fun a w e h => ?_⟩
        cases e
        exact (alt v w h).symm
      | .inl (.inr i) =>
        cases h : d.next (.inr i) with
        | inl w => exact ⟨s w, by simp, fun a u e h' => by cases e; simp_all⟩
        | inr o => exact ⟨true, by simp, fun a u e h' => by cases e; simp_all⟩
    obtain ⟨b, before, behind⟩ := this
    refine ⟨fun | none => !b | some none => b | some (some v) => s v, fun x y e => ?_⟩
    match x with
    | some none =>
      rw [within] at e
      cases e
      rfl
    | some (some v) =>
      rw [other] at e
      rcases edge v with ⟨h, h'⟩ | ⟨_, h'⟩
      · rw [h'] at e
        cases e
        exact before v h
      · rw [h'] at e
        cases h : d.next (.inl v) with
        | inr o => simp [h] at e
        | inl w =>
          rw [h] at e
          cases e
          exact alt v w h
    | none =>
      rw [after] at e
      match p, behind with
      | .inr c, _ =>
        cases e
        simp
      | .inl a, behind =>
        rw [show (d.add (.inl a)).next (.inl none) = old (d.next a) from rfl] at e
        cases h : d.next a with
        | inr o => simp [h] at e
        | inl w =>
          rw [h] at e
          cases e
          simpa using (behind a w rfl h).symm

theorem grow_map (v : Bij V V') (i : Bij I I') (o : Bij O O') (a : V ⊕ I) (d : Flow k V I O) :
    (d.grow a).map (some' v) i o = (d.map v i o).grow (both v i a) := by
  have old_both {L L' : Type} (l : Bij L L') (z : V ⊕ L) :
      both (some' v) l (old z) = old (both v l z) := by cases z <;> rfl
  refine ext (fun x => ?_) fun x => ?_
  · by_cases h : x = .inl none
    · subst h
      exact ((d.grow a).map_next (some' v) i o (.inl none)).trans (by
        rw [grow_new, grow_new, map_next, old_both])
    · obtain ⟨z, rfl⟩ := exists_old h
      have e := (both v i).right z
      rw [← e, ← old_both i, map_next, grow_old, old_both, grow_old, map_next]
      by_cases h : (both v i).inv z = a
      · rw [ite_eq_left h, ite_eq_left (congrArg _ h)]
        rfl
      · rw [ite_eq_right h, ite_eq_right fun h' => h ((both v i).inj h'), old_both]
  · cases x with
    | some x => rfl
    | none =>
      show paint d.flavour a = paint _ (both v i a)
      cases a <;> simp [paint, both, map, v.left]

end Flow

/-! ## The number of flows -/

/-- Which closed loops may occur. -/
inductive Rule where
  | all
  | furry

/-- A closed loop needs an even number of vertices under the second rule. -/
def Flow.Allowed : Rule → Flow k V I O → Prop
  | .all, _ => True
  | .furry, d => d.Alternates

theorem Flow.allowed_map {rule : Rule} {d : Flow k V I O} (v : Bij V V') (i : Bij I I')
    (o : Bij O O') : (d.map v i o).Allowed rule ↔ d.Allowed rule := by
  cases rule
  · exact Iff.rfl
  · exact d.alternates_map v i o

variable [Listed V] [Listed V'] [Listed I] [Listed I'] [Listed O] [Listed O'] {rule : Rule}

/-- The number of allowed flows. -/
noncomputable def flows (rule : Rule) (k : Nat) (V I O : Type) [Listed V] [Listed I] [Listed O] :
    Int := card { d : Flow k V I O // d.Allowed rule }

theorem flows_rename (v : Bij V V') (i : Bij I I') (o : Bij O O') :
    flows rule k V I O = flows rule k V' I' O' :=
  card_bij
    { toFun := fun d => ⟨d.val.map v i o, (Flow.allowed_map v i o).mpr d.property⟩
      inv := fun d => ⟨d.val.map v.symm i.symm o.symm, (Flow.allowed_map _ _ _).mpr d.property⟩
      left := fun d => Subtype.ext ((Flow.rename v i o).left d.val)
      right := fun d => Subtype.ext ((Flow.rename v i o).right d.val) }

open Classical in
/-- The number of members with a property as a sum of zeros and ones. -/
theorem card_where [Listed A] (P : A → Prop) : card { x // P x } = total fun x => if P x then 1 else 0 :=
  (total_if P fun _ => 1).symm

theorem indicator_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : Int) else 0) = if Q then 1 else 0 := by
  by_cases p : P
  · rw [ite_eq_left p, ite_eq_left (h.mp p)]
  · rw [ite_eq_right p, ite_eq_right fun q => p (h.mpr q)]

theorem card_sum [Listed A] [Listed B] : card (A ⊕ B) = card A + card B := total_sum _

theorem card_option [Listed A] : card (Option A) = card A + 1 :=
  (total_option _).trans (Int.add_comm ..)

theorem card_place : card (Flow.Place k V I) = card V + card I + (k + 1) := by
  rw [card_sum, card_sum, card_fin]
  rfl

/-- Without a condition the new vertex has a free choice of place. -/
theorem flows_all : flows .all k (Option V) I O = (card V + card I + (k + 1)) * flows .all k V I O := by
  classical
  have ones (W : Type) [Listed W] : flows .all k W I O = card (Flow k W I O) :=
    card_bij ⟨Subtype.val, fun d => ⟨d, trivial⟩, fun _ => rfl, fun _ => rfl⟩
  rw [ones, ones, ← card_place, card, Flow.total_step]
  exact (total_const _).trans (Int.mul_comm ..)

open Classical in
private theorem second (v : V) (e : Bij V (Option W)) [Listed W] (h : e v = none) :
    (total fun d : Flow k V I O => if (d.grow (.inl v)).Alternates then (1 : Int) else 0) =
      (card W + card I + (k + 1)) * flows .furry k W I O := by
  have same (d : Flow k V I O) : (d.grow (.inl v)).Alternates ↔
      ((d.map e (Bij.refl _) (Bij.refl _)).grow (.inl none)).Alternates := by
    rw [← Flow.alternates_map (some' e) (Bij.refl _) (Bij.refl _), Flow.grow_map,
      show both e (Bij.refl I) (.inl v) = .inl none from congrArg Sum.inl h]
  calc _ = total fun d : Flow k V I O => if ((Flow.rename e (Bij.refl I) (Bij.refl O) d).grow
        (.inl none)).Alternates then (1 : Int) else 0 := total_congr fun d => by simp only [same]; rfl
    _ = _ := total_bij (Flow.rename e (Bij.refl I) (Bij.refl O)) fun d =>
        if (d.grow (.inl none)).Alternates then (1 : Int) else 0
    _ = total fun _ : Flow.Place k W I => flows .furry k W I O := by
        rw [Flow.total_step]
        refine total_congr fun p => ?_
        rw [flows, card_where]
        exact total_congr fun d => by simp only [Flow.alternates_pair]; rfl
    _ = _ := by rw [total_const, card_place, Int.mul_comm]

open Classical in
private theorem furry_split : flows .furry k (Option V) I O = card I * flows .furry k V I O +
    total fun v : V => total fun d : Flow k V I O =>
      if (d.grow (.inl v)).Alternates then (1 : Int) else 0 := by
  rw [flows, card_where, Flow.total_step, total_sum, total_sum]
  have loops : (total fun c : Fin (k + 1) => total fun d : Flow k V I O =>
      if (d.add (.inr c)).Allowed .furry then (1 : Int) else 0) = 0 :=
    (total_congr fun c => (total_congr fun d => ite_eq_right (d.alternates_loop c)).trans total_zero).trans
      total_zero
  have first : (total fun i : I => total fun d : Flow k V I O =>
      if (d.add (.inl (.inr i))).Allowed .furry then (1 : Int) else 0) =
        card I * flows .furry k V I O := by
    rw [Int.mul_comm, ← total_const]
    refine total_congr fun i => ?_
    rw [flows, card_where]
    exact total_congr fun d => indicator_congr (d.alternates_first i)
  rw [loops, first, Int.add_zero, Int.add_comm]
  rfl

/-- With even loops the new vertex is the first on an open line, or it comes
with the vertex before it. -/
theorem flows_furry (n : Nat) (e : Bij V (Option (Fin n))) :
    flows .furry k (Option V) I O =
      card I * flows .furry k V I O + (n + 1) * ((n + card I + (k + 1)) * flows .furry k (Fin n) I O) := by
  rw [furry_split]
  congr 1
  have : card V = n + 1 := by rw [card_bij e, card_option, card_fin]
  rw [← this, Int.mul_comm, ← total_const]
  refine total_congr fun v => ?_
  obtain ⟨e', h⟩ := point e v
  rw [← card_fin n]
  exact second v e' h

theorem flows_furry_one : flows .furry k (Option (Fin 0)) I O = card I * flows .furry k (Fin 0) I O := by
  classical
  rw [furry_split]
  have : (total fun v : Fin 0 => total fun d : Flow k (Fin 0) I O =>
      if (d.grow (.inl v)).Alternates then (1 : Int) else 0) = 0 :=
    (total_congr fun v => v.elim0).trans total_zero
  rw [this, Int.add_zero]

/-- The same recurrences as in the Rust function `fermion_contractions`. -/
def fermions (rule : Rule) (flavours lines : Nat) : Nat → Int
  | 0 => CycleSymmetry.factorial lines
  | 1 => match rule with
    | .all => (lines + flavours) * CycleSymmetry.factorial lines
    | .furry => lines * CycleSymmetry.factorial lines
  | n + 2 => match rule with
    | .all => (n + 1 + lines + flavours) * fermions rule flavours lines (n + 1)
    | .furry => lines * fermions rule flavours lines (n + 1) +
        (n + 1) * ((n + lines + flavours) * fermions rule flavours lines n)

/-- Remove an empty part. -/
def noLeft : Bij (Fin 0 ⊕ A) A :=
  ⟨Sum.elim (fun i => i.elim0) id, .inr, fun x => by
    cases x with
    | inl i => exact i.elim0
    | inr a => rfl, fun _ => rfl⟩

theorem flows_zero (f : Nat) : flows rule k (Fin 0) (Fin f) (Fin f) = CycleSymmetry.factorial f := by
  rw [← card_size.mpr (CycleSymmetry.permutation_order f), flows]
  refine card_eq (fun d => (noLeft.symm.trans d.val.next).trans noLeft) (fun c d h => ?_) fun e => ?_
  · refine Subtype.ext (Flow.ext (fun x => noLeft.inj ?_) fun i => i.elim0)
    have := congrArg (fun e : Bij (Fin f) (Fin f) => e (noLeft x)) h
    simpa [Bij.trans, Bij.symm, noLeft.left x] using this
  · refine ⟨⟨⟨(noLeft.trans e).trans noLeft.symm, fun i => i.elim0, ?_⟩, ?_⟩, ?_⟩
    · intro x
      have zero {L : Type} (y : Fin 0 ⊕ L) : paint (fun i => i.elim0 : Fin 0 → Fin (k + 1)) y = 0 := by
        cases y with
        | inl i => exact i.elim0
        | inr _ => rfl
      rw [zero, zero]
    · cases rule
      · trivial
      · exact ⟨fun _ => true, fun i => i.elim0⟩
    · refine Bij.ext fun x => ?_
      show noLeft (noLeft.inv (e (noLeft (noLeft.inv x)))) = e x
      rw [noLeft.right, noLeft.right]

/-- **Fermion contractions.** The number of allowed flows on `n` labelled
vertices with `f` sources and sinks, where every closed loop has one of
`k + 1` flavours. -/
theorem flow_card (f n : Nat) :
    flows rule k (Fin n) (Fin f) (Fin f) = fermions rule (k + 1) f n := by
  have next (n : Nat) : flows rule k (Fin (n + 1)) (Fin f) (Fin f) =
      flows rule k (Option (Fin n)) (Fin f) (Fin f) := flows_rename (last n) (Bij.refl _) (Bij.refl _)
  match n with
  | 0 => exact flows_zero f
  | 1 =>
    rw [next]
    cases rule
    · rw [flows_all, flows_zero, card_fin, card_fin, fermions]
      simp
    · rw [flows_furry_one, flows_zero, card_fin, fermions]
  | n + 2 =>
    have one := flow_card f (n + 1)
    have two := flow_card f n
    rw [next]
    cases rule
    · rw [flows_all, one, card_fin, card_fin, fermions]
      simp
    · rw [flows_furry n (last n), one, two, card_fin, fermions]
      simp

end Canon.QEDCounts
