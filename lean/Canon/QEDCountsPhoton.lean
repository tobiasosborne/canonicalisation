import Canon.QEDCountsFlow

/-!
# Photon edges

An `Attached` matching joins the photon ends of the vertices and the external
photons in pairs, without an edge between two external photons.

* `restrict` and `removePair` take parts out of a matching.
* `photon_card` counts attached matchings by removing one edge at a time.
* `photons_closed` is the formula `(p + 2 * j)! / (2 ^ j * j!)` for `p` external
  photons and `p + 2 * j` vertices.
-/

namespace Canon.QEDCounts

open CycleSymmetry (Bij factorial)
open QuarticCounts

variable {X Y V V' W P P' : Type}

/-- A matching induces one on a part that it preserves. -/
noncomputable def restrict (f : Y → X) (inj : ∀ {x y}, f x = f y → x = y) (m : Matching X)
    (closed : ∀ y, ∃ z, f z = m.mate (f y)) : Matching Y where
  mate y := Classical.choose (closed y)
  invol y := inj (by
    rw [Classical.choose_spec (closed _), Classical.choose_spec (closed y), m.invol])
  free y e := m.free (f y) (by rw [← Classical.choose_spec (closed y), e])

theorem restrict_mate (f : Y → X) (inj : ∀ {x y}, f x = f y → x = y) (m : Matching X)
    (closed : ∀ y, ∃ z, f z = m.mate (f y)) (y : Y) :
    f ((restrict f inj m closed).mate y) = m.mate (f y) := Classical.choose_spec (closed y)

theorem mate_back {m : Matching X} {a b : X} (h : m.mate a = b) : m.mate b = a :=
  h ▸ m.invol a

open Classical in
/-- Removing a known edge leaves an arbitrary matching of the other points. -/
theorem removePair (f : Y → X) (inj : ∀ {x y}, f x = f y → x = y) {a b : X} (ne : a ≠ b)
    (fa : ∀ y, f y ≠ a) (fb : ∀ y, f y ≠ b) (all : ∀ x, x = a ∨ x = b ∨ ∃ y, f y = x) :
    ∃ e : Bij { m : Matching X // m.mate a = b } (Matching Y),
      ∀ m y, f ((e m).mate y) = m.val.mate (f y) := by
  have closed (m : { m : Matching X // m.mate a = b }) (y : Y) : ∃ z, f z = m.val.mate (f y) := by
    rcases all (m.val.mate (f y)) with h | h | h
    · exact absurd ((mate_back h).symm.trans m.property) (fb y)
    · exact absurd (m.val.mate_inj (h.trans m.property.symm)) (fa y)
    · exact h
  let extend (m : Matching Y) (x : X) : X :=
    if x = a then b else if x = b then a else
      if h : ∃ y, f y = x then f (m.mate (Classical.choose h)) else x
  have at_a (m : Matching Y) : extend m a = b := ite_eq_left rfl
  have at_b (m : Matching Y) : extend m b = a := by simp [extend, ne.symm]
  have at_f (m : Matching Y) (y : Y) : extend m (f y) = f (m.mate y) := by
    have h : ∃ z, f z = f y := ⟨y, rfl⟩
    simp only [extend, fa y, fb y, h, ite_false, dite_true, inj (Classical.choose_spec h)]
  let back (m : Matching Y) : { m : Matching X // m.mate a = b } :=
    ⟨{ mate := extend m
       invol := fun x => by
         rcases all x with rfl | rfl | ⟨y, rfl⟩
         · rw [at_a, at_b]
         · rw [at_b, at_a]
         · rw [at_f, at_f, m.invol]
       free := fun x => by
         rcases all x with rfl | rfl | ⟨y, rfl⟩
         · rw [at_a]; exact ne.symm
         · rw [at_b]; exact ne
         · rw [at_f]; exact fun e => m.free y (inj e) }, at_a m⟩
  refine ⟨⟨fun m => restrict f inj m.val (closed m), back, fun m => ?_, fun m => ?_⟩, fun m y =>
    restrict_mate f inj m.val (closed m) y⟩
  · refine Subtype.ext (Matching.ext fun x => ?_)
    show extend _ x = _
    rcases all x with rfl | rfl | ⟨y, rfl⟩
    · rw [at_a, m.property]
    · rw [at_b, mate_back m.property]
    · exact (at_f _ y).trans (restrict_mate f inj m.val (closed m) y)
  · exact Matching.ext fun y => inj ((restrict_mate f inj _ _ y).trans (at_f m y))

/-! ## External photons -/

/-- No edge joins two external photons. -/
def Attached (m : Matching (V ⊕ P)) : Prop := ∀ p q, m.mate (.inr p) ≠ .inr q

theorem attached_map (v : Bij V V') (p : Bij P P') (m : Matching (V ⊕ P)) :
    Attached (m.map (both v p)) ↔ Attached m := by
  constructor
  · intro h a b e
    refine h (p a) (p b) ?_
    show both v p (m.mate ((both v p).inv (both v p (.inr a)))) = _
    rw [(both v p).left, e]
    rfl
  · intro h a b e
    refine h (p.inv a) (p.inv b) ?_
    have : m.mate (.inr (p.inv a)) = (both v p).inv (.inr b) := by
      rw [← e]
      exact ((both v p).left _).symm
    exact this

variable [Listed V] [Listed V'] [Listed W] [Listed P] [Listed P']

/-- The number of attached matchings. -/
noncomputable def pairings (V P : Type) [Listed V] [Listed P] : Int :=
  card { m : Matching (V ⊕ P) // Attached m }

theorem pairings_rename (v : Bij V V') (p : Bij P P') : pairings V P = pairings V' P' := by
  have back {A B : Type} (e : Bij A B) (m : Matching A) : (m.map e).map e.symm = m :=
    Matching.ext fun x => by
      show e.inv (e (m.mate (e.inv (e x)))) = _
      rw [e.left, e.left]
  exact card_bij
    { toFun := fun m => ⟨m.val.map (both v p), (attached_map v p _).mpr m.property⟩
      inv := fun m => ⟨m.val.map (both v p).symm, (attached_map v.symm p.symm _).mpr m.property⟩
      left := fun m => Subtype.ext (back _ _)
      right := fun m => Subtype.ext (back (both v p).symm _) }

/-- Sum over the mate of one point. -/
theorem card_mate [Listed X] (Q : Matching X → Prop) (a : X) :
    card { m // Q m } = total fun b => card { m : { m : Matching X // m.mate a = b } // Q m.val } := by
  rw [card, total_fibres fun m : { m // Q m } => m.val.mate a]
  exact total_congr fun b => card_bij ⟨fun m => ⟨⟨m.val.val, m.property⟩, m.val.property⟩,
    fun m => ⟨⟨m.val.val, m.property⟩, m.val.property⟩, fun _ => rfl, fun _ => rfl⟩

/-- The first external photon ends on any vertex. -/
theorem pairings_external (n : Nat) (e : Bij V (Option (Fin n))) :
    pairings V (Option P) = (n + 1) * pairings (Fin n) P := by
  rw [pairings, card_mate _ (.inr none), total_sum]
  have none' : (total fun q : Option P => card { m : { m : Matching (V ⊕ Option P) //
      m.mate (.inr none) = .inr q } // Attached m.val }) = 0 :=
    (total_congr fun q => card_empty fun m => m.property none q m.val.property).trans total_zero
  rw [none', Int.add_zero, show (n + 1 : Int) = card V by rw [card_bij e, card_option, card_fin],
    Int.mul_comm, ← total_const]
  refine total_congr fun v => ?_
  obtain ⟨e', h⟩ := point e v
  have other (u : Fin n) : e'.inv (some u) ≠ v := fun h' => by
    rw [← h', e'.right] at h
    cases h
  obtain ⟨r, spec⟩ := removePair (a := .inr none) (b := .inl v)
    (Sum.map (fun u => e'.inv (some u)) some : Fin n ⊕ P → V ⊕ Option P)
    (fun {x y} h => by
      cases x <;> cases y <;> simp at h
      · exact congrArg Sum.inl (Option.some.inj (e'.symm.inj h))
      · exact congrArg Sum.inr h)
    (by simp) (fun y => by cases y <;> simp) (fun y => by cases y <;> simp [other]) (fun x => by
      match x with
      | .inr none => exact .inl rfl
      | .inr (some p) => exact .inr (.inr ⟨.inr p, rfl⟩)
      | .inl w =>
        by_cases hw : w = v
        · exact .inr (.inl (by rw [hw]))
        · refine .inr (.inr ?_)
          cases hu : e' w with
          | none => exact absurd (e'.inj (hu.trans h.symm)) hw
          | some u => exact ⟨.inl u, by simp [← hu, e'.left]⟩)
  have iff (m : { m : Matching (V ⊕ Option P) // m.mate (.inr none) = .inl v }) :
      Attached (r m) ↔ Attached m.val := by
    constructor
    · intro h p q e
      match p, q with
      | none, q => rw [m.property] at e; cases e
      | some p, none =>
        have := (mate_back e).symm.trans m.property
        cases this
      | some p, some q =>
        have := spec m (.inr p)
        rw [show Sum.map _ some (.inr p : Fin n ⊕ P) = .inr (some p) from rfl, e] at this
        cases h' : (r m).mate (.inr p) with
        | inl u => rw [h'] at this; cases this
        | inr q' => exact h p q' h'
    · intro h p q e
      have := spec m (.inr p)
      rw [e] at this
      exact h (some p) (some q) this.symm
  exact card_bij
    { toFun := fun m => ⟨r m.val, (iff _).mpr m.property⟩
      inv := fun m => ⟨r.inv m.val, (iff _).mp (by rw [r.right]; exact m.property)⟩
      left := fun m => Subtype.ext (r.left _)
      right := fun m => Subtype.ext (r.right _) }

/-- Without external photons the last vertex is joined to any other vertex. -/
theorem pairings_internal (n : Nat) (e : Bij V (Option (Fin n))) :
    pairings (Option V) (Fin 0) = (n + 1) * pairings (Fin n) (Fin 0) := by
  have free (W : Type) [Listed W] : pairings W (Fin 0) = card (Matching (W ⊕ Fin 0)) :=
    card_bij ⟨Subtype.val, fun m => ⟨m, fun p => p.elim0⟩, fun _ => rfl, fun _ => rfl⟩
  rw [free, free, card, total_fibres fun m : Matching (Option V ⊕ Fin 0) => m.mate (.inl none),
    total_sum, total_option]
  have self : (total fun m : { m : Matching (Option V ⊕ Fin 0) // m.mate (.inl none) = .inl none } =>
      (1 : Int)) = 0 := card_empty fun m => m.val.free _ m.property
  have empty : (total fun q : Fin 0 => total fun m : { m : Matching (Option V ⊕ Fin 0) //
      m.mate (.inl none) = .inr q } => (1 : Int)) = 0 :=
    (total_congr fun q => q.elim0).trans total_zero
  rw [self, empty, Int.zero_add, Int.add_zero,
    show (n + 1 : Int) = card V by rw [card_bij e, card_option, card_fin], Int.mul_comm,
    ← total_const]
  refine total_congr fun v => ?_
  obtain ⟨e', h⟩ := point e v
  have other (u : Fin n) : e'.inv (some u) ≠ v := fun h' => by
    rw [← h', e'.right] at h
    cases h
  obtain ⟨r, _⟩ := removePair (a := .inl none) (b := .inl (some v))
    (Sum.map (fun u => some (e'.inv (some u))) id : Fin n ⊕ Fin 0 → Option V ⊕ Fin 0)
    (fun {x y} h => by
      cases x <;> cases y <;> simp at h
      · exact congrArg Sum.inl (Option.some.inj (e'.symm.inj h))
      · exact congrArg Sum.inr h)
    (by simp) (fun y => by cases y <;> simp) (fun y => by cases y <;> simp [other]) (fun x => by
      match x with
      | .inr q => exact q.elim0
      | .inl none => exact .inl rfl
      | .inl (some w) =>
        by_cases hw : w = v
        · exact .inr (.inl (by rw [hw]))
        · refine .inr (.inr ?_)
          cases hu : e' w with
          | none => exact absurd (e'.inj (hu.trans h.symm)) hw
          | some u => exact ⟨.inl u, by simp [← hu, e'.left]⟩)
  exact card_bij r

/-! ## The number of attached matchings -/

/-- Attached matchings of `n` vertices and the given number of external photons. -/
def photons : Nat → Nat → Int
  | 0, 0 => 1
  | 1, 0 => 0
  | n + 2, 0 => (n + 1) * photons n 0
  | 0, _ + 1 => 0
  | n + 1, p + 1 => (n + 1) * photons n p

theorem photon_card (n p : Nat) : pairings (Fin n) (Fin p) = photons n p := by
  have next (n p : Nat) : pairings (Fin (n + 1)) (Fin p) = pairings (Option (Fin n)) (Fin p) :=
    pairings_rename (last n) (Bij.refl _)
  have external (n p : Nat) : pairings (Fin n) (Fin (p + 1)) = pairings (Fin n) (Option (Fin p)) :=
    pairings_rename (Bij.refl _) (last p)
  match n, p with
  | 0, 0 =>
    have e : Bij { m : Matching (Fin 0 ⊕ Fin 0) // Attached m } Unit :=
      { toFun := fun _ => ()
        inv := fun _ => ⟨⟨id, fun _ => rfl, fun x => x.elim (·.elim0) (·.elim0)⟩, fun p => p.elim0⟩
        left := fun _ => Subtype.ext (Matching.ext fun x => x.elim (·.elim0) (·.elim0))
        right := fun _ => rfl }
    rw [pairings, card_bij e, card, total_unit, photons]
  | 1, 0 =>
    refine card_empty fun m => ?_
    have h := m.val.free (.inl 0)
    cases e : m.val.mate (.inl 0) with
    | inl v => exact h (by rw [e]; exact congrArg Sum.inl (Subsingleton.elim _ _))
    | inr q => exact q.elim0
  | n + 2, 0 => rw [next, pairings_internal n (last n), photon_card n 0, photons]
  | 0, p + 1 =>
    refine card_empty fun m => ?_
    cases e : m.val.mate (.inr 0) with
    | inl v => exact v.elim0
    | inr q => exact m.property _ _ e
  | n + 1, p + 1 => rw [external, pairings_external n (last n), photon_card n p, photons]

theorem photons_closed (p j : Nat) :
    photons (p + 2 * j) p * (2 ^ j * factorial j : Nat) = factorial (p + 2 * j) := by
  induction p with
  | zero =>
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Nat.zero_add] at ih ⊢
      rw [show 2 * (j + 1) = 2 * j + 2 by omega, photons, factorial, factorial, factorial, Nat.pow_succ]
      simp only [Int.natCast_mul, Int.natCast_add, Int.cast_ofNat_Int] at ih ⊢
      rw [← ih]
      grind
  | succ p ih =>
    rw [show p + 1 + 2 * j = p + 2 * j + 1 by omega, photons, factorial]
    simp only [Int.natCast_mul, Int.natCast_add, Int.cast_ofNat_Int] at ih ⊢
    rw [← ih]
    grind

end Canon.QEDCounts
