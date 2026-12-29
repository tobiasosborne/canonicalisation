import Canon.QEDCountsPhoton

/-!
# Contractions and their connected components

A `Contraction` of labelled vertices consists of fermion edges and photon
edges with fixed external legs. A `Cut` assigns one of two sides to every
vertex and leg. It is `Closed` if no edge crosses it, and a contraction is
connected if every closed cut is constant.

* `contraction_card` multiplies the numbers of fermion and photon parts.
* `split` identifies the contractions closed under a cut with independent
  contractions of its two sides.
* `component_iff` recognises the component of an external leg.
* `component_sum` sums over the possible components of that leg.
-/

namespace Canon.QEDCounts

open CycleSymmetry (Bij)
open QuarticCounts

variable {A B V V' I I' O O' P P' : Type} {k : Nat} {rule : Rule}

/-- Fermion and photon edges between labelled vertices and external legs. -/
structure Contraction (k : Nat) (V I O P : Type) where
  flow : Flow k V I O
  mate : Matching (V ⊕ P)
  attached : Attached mate

theorem Contraction.ext {d e : Contraction k V I O P} (next : ∀ x, d.flow.next x = e.flow.next x)
    (flavour : ∀ v, d.flow.flavour v = e.flow.flavour v) (mate : ∀ y, d.mate.mate y = e.mate.mate y) :
    d = e := by
  cases d
  cases e
  congr
  · exact Flow.ext next flavour
  · exact Matching.ext mate

instance [Listed V] [Listed I] [Listed O] [Listed P] : Listed (Contraction k V I O P) :=
  .of_injective (fun d => (d.flow, d.mate)) fun h => Contraction.ext (fun _ => by rw [(Prod.mk.inj h).1])
    (fun _ => by rw [(Prod.mk.inj h).1]) fun _ => by rw [(Prod.mk.inj h).2]

/-- The closed fermion loops obey the rule. -/
def Contraction.Allowed (rule : Rule) (d : Contraction k V I O P) : Prop := d.flow.Allowed rule

/-! ## Cuts -/

/-- Vertices, sources, sinks and external photons. -/
abbrev Node (V I O P : Type) := (V ⊕ I) ⊕ (O ⊕ P)

/-- A side for every vertex, source, sink and external photon. -/
@[ext] structure Cut (V I O P : Type) where
  vertex : V → Bool
  source : I → Bool
  sink : O → Bool
  photon : P → Bool

namespace Cut

/-- The side of a vertex or leg. -/
def side (S : Cut V I O P) : Node V I O P → Bool :=
  Sum.elim (Sum.elim S.vertex S.source) (Sum.elim S.sink S.photon)

theorem side_ext {S T : Cut V I O P} (h : ∀ n, S.side n = T.side n) : S = T :=
  Cut.ext (funext fun v => h (.inl (.inl v))) (funext fun i => h (.inl (.inr i)))
    (funext fun o => h (.inr (.inl o))) (funext fun p => h (.inr (.inr p)))

/-- The contractions of one side. -/
abbrev Piece (S : Cut V I O P) (k : Nat) (b : Bool) : Type :=
  Contraction k { v // S.vertex v = b } { i // S.source i = b } { o // S.sink o = b }
    { p // S.photon p = b }

instance [Listed V] [Listed I] [Listed O] [Listed P] : Listed (Cut V I O P) :=
  .of_injective (fun S => (S.vertex, S.source, S.sink, S.photon)) fun h => by
    simp only [Prod.mk.injEq] at h
    exact Cut.ext h.1 h.2.1 h.2.2.1 h.2.2.2

end Cut

/-- No edge joins the two sides. -/
structure Contraction.Closed (d : Contraction k V I O P) (S : Cut V I O P) : Prop where
  next : ∀ x, Sum.elim S.vertex S.sink (d.flow.next x) = Sum.elim S.vertex S.source x
  mate : ∀ y, Sum.elim S.vertex S.photon (d.mate.mate y) = Sum.elim S.vertex S.photon y

/-- Every closed cut leaves one side empty. -/
def Contraction.Connected (d : Contraction k V I O P) : Prop :=
  ∀ S, d.Closed S → ∃ b, ∀ n, S.side n = b

/-! ## Gluing the sides -/

section Side

variable {s : A → Bool} {t : B → Bool} {b : Bool}

/-- A member of one side. -/
abbrev incl (x : { a // s a = b } ⊕ { y // t y = b }) : A ⊕ B := x.map Subtype.val Subtype.val

theorem incl_inj {x y : { a // s a = b } ⊕ { y // t y = b }} (h : incl x = incl y) : x = y := by
  cases x <;> cases y <;> simp at h
  · exact congrArg Sum.inl (Subtype.ext h)
  · exact congrArg Sum.inr (Subtype.ext h)

theorem incl_side (x : { a // s a = b } ⊕ { y // t y = b }) : Sum.elim s t (incl x) = b := by
  cases x with
  | inl x => exact x.property
  | inr x => exact x.property

theorem exists_incl {y : A ⊕ B} (h : Sum.elim s t y = b) :
    ∃ x : { a // s a = b } ⊕ { y // t y = b }, incl x = y := by
  cases y with
  | inl a => exact ⟨.inl ⟨a, h⟩, rfl⟩
  | inr y => exact ⟨.inr ⟨y, h⟩, rfl⟩

variable (s t) in
theorem exists_side (y : A ⊕ B) :
    ∃ (b : Bool) (x : { a // s a = b } ⊕ { y // t y = b }), incl x = y :=
  ⟨_, exists_incl rfl⟩

variable (s t) in
/-- The two sides together contain every member once. -/
def sides : Bij (Σ b, { a // s a = b } ⊕ { y // t y = b }) (A ⊕ B) where
  toFun x := incl x.2
  inv
    | .inl a => ⟨s a, .inl ⟨a, rfl⟩⟩
    | .inr y => ⟨t y, .inr ⟨y, rfl⟩⟩
  left := fun ⟨_, x⟩ => by
    rcases x with ⟨a, rfl⟩ | ⟨y, rfl⟩ <;> rfl
  right x := by cases x <;> rfl

theorem sides_inv (x : { a // s a = b } ⊕ { y // t y = b }) : (sides s t).inv (incl x) = ⟨b, x⟩ :=
  (sides s t).left ⟨b, x⟩

end Side

/-- Independent bijections of the members of a family. -/
def fibres {ι : Type} {A B : ι → Type} (e : ∀ i, Bij (A i) (B i)) : Bij (Σ i, A i) (Σ i, B i) where
  toFun x := ⟨x.1, e x.1 x.2⟩
  inv x := ⟨x.1, (e x.1).inv x.2⟩
  left x := by rw [(e x.1).left]
  right x := by rw [(e x.1).right]

/-- A bijection induces one between parts that correspond to each other. -/
noncomputable def subBij {X X' Y Y' : Type} (e : Bij X Y) (f : X' → X) (g : Y' → Y)
    (fi : ∀ {x y}, f x = f y → x = y) (gi : ∀ {x y}, g x = g y → x = y)
    (there : ∀ x, ∃ y, g y = e (f x)) (back : ∀ y, ∃ x, f x = e.inv (g y)) : Bij X' Y' where
  toFun x := Classical.choose (there x)
  inv y := Classical.choose (back y)
  left x := fi (by rw [Classical.choose_spec (back _), Classical.choose_spec (there x), e.left])
  right y := gi (by rw [Classical.choose_spec (there _), Classical.choose_spec (back y), e.right])

namespace Cut

variable (S : Cut V I O P)

/-- The mate on the same side. -/
def mates (d : ∀ b, S.Piece k b) (y : Σ b, { v // S.vertex v = b } ⊕ { p // S.photon p = b }) :
    Σ b, { v // S.vertex v = b } ⊕ { p // S.photon p = b } := ⟨y.1, (d y.1).mate.mate y.2⟩

/-- Place contractions of the two sides next to each other. -/
def glue (d : ∀ b, S.Piece k b) : Contraction k V I O P where
  flow :=
    { next := ((sides S.vertex S.source).symm.trans (fibres fun b => (d b).flow.next)).trans
        (sides S.vertex S.sink)
      flavour := fun v => (d (S.vertex v)).flow.flavour ⟨v, rfl⟩
      keeps := fun x => by
        have here {C : Type} {t : C → Bool} {b : Bool}
            (x : { v // S.vertex v = b } ⊕ { y // t y = b }) :
            paint (fun v => (d (S.vertex v)).flow.flavour ⟨v, rfl⟩) (incl x) =
              paint (d b).flow.flavour x := by
          rcases x with ⟨v, rfl⟩ | y <;> rfl
        obtain ⟨_, x, rfl⟩ := exists_side S.vertex S.source x
        show paint _ ((sides S.vertex S.sink)
          (fibres (fun b => (d b).flow.next) ((sides S.vertex S.source).inv (incl x)))) = _
        rw [sides_inv, here]
        exact (here _).trans ((d _).flow.keeps x) }
  mate :=
    { mate := fun y => sides S.vertex S.photon (mates S d ((sides S.vertex S.photon).inv y))
      invol := fun y => by
        obtain ⟨_, y, rfl⟩ := exists_side S.vertex S.photon y
        rw [(sides S.vertex S.photon).left, sides_inv, mates, mates, (d _).mate.invol]
        rfl
      free := fun y e => by
        obtain ⟨_, y, rfl⟩ := exists_side S.vertex S.photon y
        rw [sides_inv] at e
        exact (d _).mate.free y (incl_inj e) }
  attached p q e := by
    obtain ⟨x, h⟩ : ∃ x, x = (d (S.photon p)).mate.mate (.inr ⟨p, rfl⟩) := ⟨_, rfl⟩
    have e : incl x = .inr q := by rw [h]; exact e
    cases x with
    | inl v => cases e
    | inr q' => exact (d _).attached _ _ h.symm

variable {S}

theorem glue_next (d : ∀ b, S.Piece k b) {b : Bool}
    (x : { v // S.vertex v = b } ⊕ { i // S.source i = b }) :
    (S.glue d).flow.next (incl x) = incl ((d b).flow.next x) := by
  show (sides S.vertex S.sink)
    (fibres (fun b => (d b).flow.next) ((sides S.vertex S.source).inv (incl x))) = _
  rw [sides_inv]
  rfl

theorem glue_mate (d : ∀ b, S.Piece k b) {b : Bool}
    (y : { v // S.vertex v = b } ⊕ { p // S.photon p = b }) :
    (S.glue d).mate.mate (incl y) = incl ((d b).mate.mate y) := by
  show sides S.vertex S.photon (mates S d ((sides S.vertex S.photon).inv (incl y))) = _
  rw [sides_inv]
  rfl

theorem glue_flavour (d : ∀ b, S.Piece k b) {b : Bool} (v : { v // S.vertex v = b }) :
    (S.glue d).flow.flavour v.val = (d b).flow.flavour v := by
  obtain ⟨v, rfl⟩ := v
  rfl

theorem glue_closed (d : ∀ b, S.Piece k b) : (S.glue d).Closed S where
  next x := by
    obtain ⟨_, x, rfl⟩ := exists_side S.vertex S.source x
    rw [glue_next, incl_side, incl_side]
  mate y := by
    obtain ⟨_, y, rfl⟩ := exists_side S.vertex S.photon y
    rw [glue_mate, incl_side, incl_side]

/-- One side of a contraction that is closed under the cut. -/
noncomputable def piece {d : Contraction k V I O P} (h : d.Closed S) (b : Bool) : S.Piece k b where
  flow :=
    { next := subBij d.flow.next incl incl incl_inj incl_inj
        (fun x => exists_incl ((h.next _).trans (incl_side x)))
        (fun y => exists_incl (by rw [← h.next, d.flow.next.right, incl_side]))
      flavour := fun v => d.flow.flavour v.val
      keeps := fun x => by
        have here {C : Type} {t : C → Bool} (x : { v // S.vertex v = b } ⊕ { y // t y = b }) :
            paint (fun v : { v // S.vertex v = b } => d.flow.flavour v.val) x =
              paint d.flow.flavour (incl x) := by cases x <;> rfl
        rw [here, here]
        exact (congrArg _ (Classical.choose_spec
          (exists_incl ((h.next (incl x)).trans (incl_side x))))).trans (d.flow.keeps _) }
  mate := restrict incl incl_inj d.mate fun y => exists_incl ((h.mate _).trans (incl_side y))
  attached p q e := by
    refine d.attached p.val q.val ?_
    have := restrict_mate incl incl_inj d.mate
      (fun y => exists_incl ((h.mate _).trans (incl_side y))) (.inr p)
    rw [e] at this
    exact this.symm

theorem glue_piece {d : Contraction k V I O P} (h : d.Closed S) : S.glue (piece h) = d := by
  refine Contraction.ext (fun x => ?_) (fun _ => rfl) fun y => ?_
  · obtain ⟨_, x, rfl⟩ := exists_side S.vertex S.source x
    rw [glue_next]
    exact Classical.choose_spec (exists_incl ((h.next (incl x)).trans (incl_side x)))
  · obtain ⟨_, y, rfl⟩ := exists_side S.vertex S.photon y
    rw [glue_mate]
    exact restrict_mate incl incl_inj d.mate _ y

theorem glue_inj {c d : ∀ b, S.Piece k b} (h : S.glue c = S.glue d) : c = d := by
  refine funext fun b => Contraction.ext (fun x => incl_inj ?_) (fun v => ?_) fun y => incl_inj ?_
  · rw [← glue_next, h, glue_next]
  · rw [← glue_flavour, h, glue_flavour]
  · rw [← glue_mate, h, glue_mate]

variable (S) in
/-- Contractions that respect a cut are pairs of independent contractions. -/
noncomputable def split : Bij { d : Contraction k V I O P // d.Closed S } (∀ b, S.Piece k b) where
  toFun d := piece d.property
  inv d := ⟨S.glue d, glue_closed d⟩
  left d := Subtype.ext (glue_piece d.property)
  right d := glue_inj (glue_piece (glue_closed d))

theorem glue_allowed (d : ∀ b, S.Piece k b) :
    (S.glue d).Allowed rule ↔ ∀ b, (d b).Allowed rule := by
  cases rule with
  | all => exact ⟨fun _ _ => trivial, fun _ => trivial⟩
  | furry =>
    constructor
    · intro ⟨s, alt⟩ b
      refine ⟨fun v => s v.val, fun v w e => alt _ _ ?_⟩
      have := glue_next d (.inl v)
      rw [e] at this
      exact this
    · intro h
      let s v := Classical.choose (h (S.vertex v)) ⟨v, rfl⟩
      have at_s {b : Bool} (v : { v // S.vertex v = b }) :
          s v.val = Classical.choose (h b) v := by
        obtain ⟨v, rfl⟩ := v
        rfl
      refine ⟨s, fun v w e => ?_⟩
      have := glue_next d (.inl ⟨v, rfl⟩)
      cases e' : (d (S.vertex v)).flow.next (.inl ⟨v, rfl⟩) with
      | inr o => rw [e'] at this; cases this.symm.trans e
      | inl w' =>
        rw [e'] at this
        cases this.symm.trans e
        rw [at_s w']
        exact Classical.choose_spec (h (S.vertex v)) _ _ e'

/-! ## Components -/

/-- A vertex or leg of one side in the whole diagram. -/
def inside {b : Bool} : Node { v // S.vertex v = b } { i // S.source i = b } { o // S.sink o = b }
    { p // S.photon p = b } → Node V I O P := Sum.map incl incl

theorem exists_inside {n : Node V I O P} {b : Bool} (h : S.side n = b) :
    ∃ m, inside (S := S) (b := b) m = n := by
  match n with
  | .inl x =>
    obtain ⟨m, rfl⟩ := exists_incl (s := S.vertex) (t := S.source) h
    exact ⟨.inl m, rfl⟩
  | .inr x =>
    obtain ⟨m, rfl⟩ := exists_incl (s := S.sink) (t := S.photon) h
    exact ⟨.inr m, rfl⟩

theorem inside_side {b : Bool} (m) : S.side (inside (S := S) (b := b) m) = b := by
  cases m with
  | inl x => exact incl_side x
  | inr x => exact incl_side x

/-- The cut that another cut induces on one side. -/
def induced (b : Bool) (T : Cut V I O P) : Cut { v // S.vertex v = b } { i // S.source i = b }
    { o // S.sink o = b } { p // S.photon p = b } :=
  ⟨fun v => T.vertex v.val, fun i => T.source i.val, fun o => T.sink o.val, fun p => T.photon p.val⟩

theorem induced_side {b : Bool} (T : Cut V I O P) (m) :
    (induced (S := S) b T).side m = T.side (inside m) := by
  rcases m with (_ | _) | (_ | _) <;> rfl

theorem induced_closed (d : ∀ b, S.Piece k b) {T : Cut V I O P} (h : (S.glue d).Closed T) (b : Bool) :
    (d b).Closed (induced b T) where
  next x := by
    have := h.next (incl x)
    rw [glue_next] at this
    have elim {A : Type} {t : A → Bool} (u : A → Bool)
        (x : { v // S.vertex v = b } ⊕ { y // t y = b }) :
        Sum.elim (induced (S := S) b T).vertex (fun y => u y.val) x =
          Sum.elim T.vertex u (incl x) := by cases x <;> rfl
    exact (elim T.sink _).trans (this.trans (elim T.source x).symm)
  mate y := by
    have := h.mate (incl y)
    rw [glue_mate] at this
    have elim (x : { v // S.vertex v = b } ⊕ { y // S.photon y = b }) :
        Sum.elim (induced (S := S) b T).vertex (induced (S := S) b T).photon x =
          Sum.elim T.vertex T.photon (incl x) := by cases x <;> rfl
    exact (elim _).trans (this.trans (elim y).symm)

/-- Exchange the sides of a cut. -/
def flip (T : Cut V I O P) : Cut V I O P :=
  ⟨fun v => !T.vertex v, fun i => !T.source i, fun o => !T.sink o, fun p => !T.photon p⟩

theorem flip_side (T : Cut V I O P) (n) : T.flip.side n = !T.side n := by
  rcases n with (_ | _) | (_ | _) <;> rfl

theorem flip_closed {d : Contraction k V I O P} {T : Cut V I O P} (h : d.Closed T) :
    d.Closed T.flip := by
  have elim {A : Type} (s : V → Bool) (t : A → Bool) (x : V ⊕ A) :
      Sum.elim (fun v => !s v) (fun a => !t a) x = !Sum.elim s t x := by cases x <;> rfl
  exact ⟨fun x => (elim ..).trans ((congrArg _ (h.next x)).trans (elim ..).symm),
    fun y => (elim ..).trans ((congrArg _ (h.mate y)).trans (elim ..).symm)⟩

variable (S) in
/-- Extend a cut of the first side. The second side joins the part marked `false`. -/
def extend (T : Cut { v // S.vertex v = true } { i // S.source i = true } { o // S.sink o = true }
    { p // S.photon p = true }) : Cut V I O P where
  vertex v := if h : S.vertex v = true then T.vertex ⟨v, h⟩ else false
  source i := if h : S.source i = true then T.source ⟨i, h⟩ else false
  sink o := if h : S.sink o = true then T.sink ⟨o, h⟩ else false
  photon p := if h : S.photon p = true then T.photon ⟨p, h⟩ else false

section Extend

variable (T : Cut { v // S.vertex v = true } { i // S.source i = true } { o // S.sink o = true }
    { p // S.photon p = true })

theorem extend_inside (m) : (S.extend T).side (inside m) = T.side m := by
  rcases m with (⟨_, h⟩ | ⟨_, h⟩) | (⟨_, h⟩ | ⟨_, h⟩) <;> exact dite_eq_left h

theorem extend_closed (d : ∀ b, S.Piece k b) (h : (d true).Closed T) :
    (S.glue d).Closed (S.extend T) := by
  have on {A : Type} {t : A → Bool} (u : { a // t a = true } → Bool)
      (x : { v // S.vertex v = true } ⊕ { y // t y = true }) :
      Sum.elim (S.extend T).vertex (fun a => if h : t a = true then u ⟨a, h⟩ else false) (incl x) =
        Sum.elim T.vertex u x := by
    rcases x with ⟨_, h⟩ | ⟨_, h⟩ <;> exact dite_eq_left h
  have off {A : Type} {t : A → Bool} (u : { a // t a = true } → Bool)
      (x : { v // S.vertex v = false } ⊕ { y // t y = false }) :
      Sum.elim (S.extend T).vertex (fun a => if h : t a = true then u ⟨a, h⟩ else false) (incl x) =
        false := by
    rcases x with ⟨_, h⟩ | ⟨_, h⟩ <;> exact dite_eq_right (by simp [h])
  constructor
  · intro x
    obtain ⟨b, x, rfl⟩ := exists_side S.vertex S.source x
    rw [glue_next]
    cases b with
    | true => exact (on T.sink _).trans ((h.next x).trans (on T.source x).symm)
    | false => exact (off T.sink _).trans (off T.source x).symm
  · intro y
    obtain ⟨b, y, rfl⟩ := exists_side S.vertex S.photon y
    rw [glue_mate]
    cases b with
    | true => exact (on T.photon _).trans ((h.mate y).trans (on T.photon y).symm)
    | false => exact (off T.photon _).trans (off T.photon y).symm

end Extend

end Cut

open Classical in
/-- The vertices and legs that no closed cut separates from `r`. -/
noncomputable def Contraction.component (d : Contraction k V I O P) (r : Node V I O P) :
    Cut V I O P :=
  let meets (n : Node V I O P) : Bool :=
    decide (∀ S, d.Closed S → S.side r = true → S.side n = true)
  ⟨fun v => meets (.inl (.inl v)), fun i => meets (.inl (.inr i)), fun o => meets (.inr (.inl o)),
    fun p => meets (.inr (.inr p))⟩

open Classical in
theorem component_side (d : Contraction k V I O P) (r n : Node V I O P) :
    (d.component r).side n = true ↔ ∀ S, d.Closed S → S.side r = true → S.side n = true := by
  rcases n with (_ | _) | (_ | _) <;> exact decide_eq_true_iff

theorem component_root (d : Contraction k V I O P) (r : Node V I O P) :
    (d.component r).side r = true := (component_side d r r).mpr fun _ _ h => h

theorem component_closed (d : Contraction k V I O P) (r : Node V I O P) :
    d.Closed (d.component r) := by
  have same {m n : Node V I O P} (h : ∀ S, d.Closed S → S.side m = S.side n) :
      (d.component r).side m = (d.component r).side n := by
    rw [Bool.eq_iff_iff, component_side, component_side]
    exact forall_congr' fun S => forall_congr' fun c => by rw [h S c]
  constructor
  · intro x
    have := same (m := match d.flow.next x with
      | .inl v => .inl (.inl v)
      | .inr o => .inr (.inl o)) (n := .inl x) fun S c => by
        have := c.next x
        cases e : d.flow.next x <;> rw [e] at this <;> cases x <;> exact this
    cases e : d.flow.next x <;> rw [e] at this <;> cases x <;> exact this
  · intro y
    have := same (m := match d.mate.mate y with
      | .inl v => .inl (.inl v)
      | .inr p => .inr (.inr p)) (n := match y with
      | .inl v => .inl (.inl v)
      | .inr p => .inr (.inr p)) fun S c => by
        have := c.mate y
        cases e : d.mate.mate y <;> rw [e] at this <;> cases y <;> exact this
    cases e : d.mate.mate y <;> rw [e] at this <;> cases y <;> exact this

/-- One side is the component of `r` exactly if it is connected. -/
theorem component_iff {S : Cut V I O P} {r : Node V I O P} (h : S.side r = true)
    (d : ∀ b, S.Piece k b) : (S.glue d).component r = S ↔ (d true).Connected := by
  obtain ⟨r, rfl⟩ := Cut.exists_inside h
  constructor
  · intro e
    have full (T) (c : (d true).Closed T) (hr : T.side r = true) (m) : T.side m = true := by
      have := (component_side (S.glue d) (Cut.inside r) (Cut.inside m)).mp
        (by rw [e, Cut.inside_side]) _ (Cut.extend_closed T d c) (by rw [Cut.extend_inside, hr])
      rwa [Cut.extend_inside] at this
    intro T c
    cases hr : T.side r with
    | true => exact ⟨true, full T c hr⟩
    | false =>
      refine ⟨false, fun m => ?_⟩
      have := full T.flip (Cut.flip_closed c) (by rw [Cut.flip_side, hr]; rfl) m
      rw [Cut.flip_side] at this
      simpa using this
  · intro c
    refine Cut.side_ext fun n => ?_
    rw [Bool.eq_iff_iff, component_side]
    constructor
    · intro all
      exact all S (Cut.glue_closed d) h
    · intro hn T closed hr
      obtain ⟨n, rfl⟩ := Cut.exists_inside hn
      obtain ⟨b, const⟩ := c _ (Cut.induced_closed d closed true)
      rw [← Cut.induced_side] at hr ⊢
      rw [const, ← const r, hr]

/-! ## Counting -/

variable [Listed V] [Listed I] [Listed O] [Listed P]

/-- The number of allowed contractions. -/
noncomputable def contractions (rule : Rule) (k : Nat) (V I O P : Type) [Listed V] [Listed I]
    [Listed O] [Listed P] : Int := card { d : Contraction k V I O P // d.Allowed rule }

/-- The number of allowed connected contractions. -/
noncomputable def connections (rule : Rule) (k : Nat) (V I O P : Type) [Listed V] [Listed I]
    [Listed O] [Listed P] : Int :=
  card { d : Contraction k V I O P // d.Allowed rule ∧ d.Connected }

theorem card_prod [Listed A] [Listed B] : card (A × B) = card A * card B := by
  rw [card, total_prod]
  exact (total_const _).trans (Int.mul_comm ..)

/-- Fermion and photon edges are independent. -/
theorem contraction_card : contractions rule k V I O P = flows rule k V I O * pairings V P := by
  rw [flows, pairings, ← card_prod]
  exact card_bij
    { toFun := fun d => (⟨d.val.flow, d.property⟩, ⟨d.val.mate, d.val.attached⟩)
      inv := fun d => ⟨⟨d.1.val, d.2.val, d.2.property⟩, d.1.property⟩
      left := fun _ => rfl
      right := fun _ => rfl }

/-- **Decomposition at a leg.** A contraction consists of the connected
contraction that contains `r` and an arbitrary contraction of the rest. -/
theorem component_sum (r : Node V I O P) :
    contractions rule k V I O P = total fun S : Cut V I O P => if S.side r = true then
      connections rule k { v // S.vertex v = true } { i // S.source i = true }
        { o // S.sink o = true } { p // S.photon p = true } *
      contractions rule k { v // S.vertex v = false } { i // S.source i = false }
        { o // S.sink o = false } { p // S.photon p = false } else 0 := by
  rw [contractions, card, total_fibres fun d : { d : Contraction k V I O P // d.Allowed rule } =>
    d.val.component r]
  refine total_congr fun S => ?_
  split
  · next h =>
    rw [connections, contractions, ← card_prod]
    symm
    let pick (c : S.Piece k true) (d : S.Piece k false) : ∀ b, S.Piece k b
      | true => c
      | false => d
    refine card_eq (fun x => ⟨⟨S.glue (pick x.1.val x.2.val), Cut.glue_allowed _ |>.mpr fun
      | true => x.1.property.1
      | false => x.2.property⟩, (component_iff h _).mpr x.1.property.2⟩) (fun x y e => ?_) fun d => ?_
    · have := Cut.glue_inj (congrArg (fun d => d.val.val) e)
      exact Prod.ext (Subtype.ext (congrFun this true)) (Subtype.ext (congrFun this false))
    · obtain ⟨⟨d, allowed⟩, comp⟩ := d
      have comp : d.component r = S := comp
      have closed : d.Closed S := by rw [← comp]; exact component_closed d r
      have whole : S.glue (pick (Cut.piece closed true) (Cut.piece closed false)) = d := by
        rw [show pick (Cut.piece closed true) (Cut.piece closed false) = Cut.piece closed from
          funext fun b => by cases b <;> rfl]
        exact Cut.glue_piece closed
      have parts := (Cut.glue_allowed _).mp (whole.symm ▸ allowed)
      have conn := (component_iff h _).mp (whole.symm ▸ comp)
      exact ⟨(⟨_, parts true, conn⟩, ⟨_, parts false⟩), Subtype.ext (Subtype.ext whole)⟩
  · next h =>
    refine card_empty fun d => h ?_
    rw [← d.property]
    exact component_root d.val.val r

end Canon.QEDCounts
