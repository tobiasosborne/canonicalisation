import Canon.QEDCountsDiagram
import Canon.QuarticCounts.Orbits

/-!
# Connected contractions and unlabelled diagrams

* `total_subsets` groups a sum over subsets by their size, and
  `subsets_choose` rewrites it with binomial coefficients.
* `source_recurrence` and `photon_recurrence` determine the numbers of connected
  contractions from those of all contractions.
* `rigid` says that a connected diagram with an external leg has no symmetry
  apart from the identity. `unlabelled` divides by the names of the vertices.
-/

namespace Canon.QEDCounts

open CycleSymmetry (Bij Size factorial)
open QuarticCounts

variable {A B V V' I I' O O' P P' : Type} {k : Nat} {rule : Rule}

/-! ## Names of vertices and legs -/

namespace Contraction

/-- Rename vertices and legs. -/
def map (v : Bij V V') (i : Bij I I') (o : Bij O O') (p : Bij P P') (d : Contraction k V I O P) :
    Contraction k V' I' O' P' where
  flow := d.flow.map v i o
  mate := d.mate.map (both v p)
  attached := (attached_map v p _).mpr d.attached

theorem map_mate (v : Bij V V') (i : Bij I I') (o : Bij O O') (p : Bij P P')
    (d : Contraction k V I O P) (y : V ⊕ P) :
    (d.map v i o p).mate.mate (both v p y) = both v p (d.mate.mate y) :=
  congrArg (fun y => both v p (d.mate.mate y)) ((both v p).left y)

theorem map_symm (v : Bij V V') (i : Bij I I') (o : Bij O O') (p : Bij P P')
    (d : Contraction k V I O P) : (d.map v i o p).map v.symm i.symm o.symm p.symm = d := by
  have flow := d.flow.map_symm v i o
  refine Contraction.ext (fun x => ?_) (fun x => ?_) fun y => ?_
  · exact congrArg (fun f : Flow k V I O => f.next x) flow
  · exact congrArg (fun f : Flow k V I O => f.flavour x) flow
  · show (both v p).inv (both v p (d.mate.mate ((both v p).inv (both v p y)))) = _
    rw [(both v p).left, (both v p).left]

theorem closed_map {v : Bij V V'} {i : Bij I I'} {o : Bij O O'} {p : Bij P P'}
    {d : Contraction k V I O P} {S : Cut V' I' O' P'} (h : (d.map v i o p).Closed S) :
    d.Closed ⟨fun x => S.vertex (v x), fun x => S.source (i x), fun x => S.sink (o x),
      fun x => S.photon (p x)⟩ := by
  have elim {A A' : Type} (e : Bij A A') (s : V' → Bool) (t : A' → Bool) (x : V ⊕ A) :
      Sum.elim (fun x => s (v x)) (fun x => t (e x)) x = Sum.elim s t (both v e x) := by
    cases x <;> rfl
  constructor
  · intro x
    have := h.next (both v i x)
    rw [show (d.map v i o p).flow.next (both v i x) = both v o (d.flow.next x) from
      d.flow.map_next v i o x] at this
    exact (elim o ..).trans (this.trans (elim i ..).symm)
  · intro y
    have := h.mate (both v p y)
    rw [map_mate] at this
    exact (elim p ..).trans (this.trans (elim p ..).symm)

theorem Connected.map {d : Contraction k V I O P} (h : d.Connected) (v : Bij V V') (i : Bij I I')
    (o : Bij O O') (p : Bij P P') : (d.map v i o p).Connected := by
  intro S closed
  obtain ⟨b, const⟩ := h _ (closed_map closed)
  refine ⟨b, fun n => ?_⟩
  match n with
  | .inl (.inl x) => rw [← v.right x]; exact const (.inl (.inl (v.inv x)))
  | .inl (.inr x) => rw [← i.right x]; exact const (.inl (.inr (i.inv x)))
  | .inr (.inl x) => rw [← o.right x]; exact const (.inr (.inl (o.inv x)))
  | .inr (.inr x) => rw [← p.right x]; exact const (.inr (.inr (p.inv x)))

end Contraction

section Rename

variable [Listed V] [Listed V'] [Listed I] [Listed I'] [Listed O] [Listed O'] [Listed P] [Listed P']

theorem contractions_rename (v : Bij V V') (i : Bij I I') (o : Bij O O') (p : Bij P P') :
    contractions rule k V I O P = contractions rule k V' I' O' P' := by
  rw [contraction_card, contraction_card, flows_rename v i o, pairings_rename v p]

theorem connections_rename (v : Bij V V') (i : Bij I I') (o : Bij O O') (p : Bij P P') :
    connections rule k V I O P = connections rule k V' I' O' P' :=
  card_bij
    { toFun := fun d => ⟨d.val.map v i o p, (Flow.allowed_map v i o).mpr d.property.1,
        d.property.2.map v i o p⟩
      inv := fun d => ⟨d.val.map v.symm i.symm o.symm p.symm,
        (Flow.allowed_map _ _ _).mpr d.property.1, d.property.2.map _ _ _ _⟩
      left := fun d => Subtype.ext (d.val.map_symm v i o p)
      right := fun d => Subtype.ext (d.val.map_symm v.symm i.symm o.symm p.symm) }

end Rename

/-- All allowed contractions of `n` vertices with numbered legs. -/
noncomputable def allCount (rule : Rule) (k n i o p : Nat) : Int :=
  contractions rule k (Fin n) (Fin i) (Fin o) (Fin p)

/-- The connected ones among them. -/
noncomputable def connectedCount (rule : Rule) (k n i o p : Nat) : Int :=
  connections rule k (Fin n) (Fin i) (Fin o) (Fin p)

/-- The numbers of incoming and outgoing electrons are equal. -/
theorem neutral {n i o : Nat} (d : Flow k (Fin n) (Fin i) (Fin o)) : i = o := by
  have := card_bij d.next
  rw [card_sum, card_sum, card_fin, card_fin, card_fin] at this
  omega

theorem allCount_eq (n f p : Nat) :
    allCount rule k n f f p = fermions rule (k + 1) f n * photons n p := by
  rw [allCount, contraction_card, flow_card, photon_card]

theorem allCount_ne {i o : Nat} (h : i ≠ o) (n p : Nat) : allCount rule k n i o p = 0 :=
  card_empty fun d => h (neutral d.val.flow)

theorem connectedCount_ne {i o : Nat} (h : i ≠ o) (n p : Nat) : connectedCount rule k n i o p = 0 :=
  card_empty fun d => h (neutral d.val.flow)

/-! ## Sums over subsets -/

/-- Sum over the ways to divide `n` named points into two parts of sizes `a` and `b`. -/
def subsets : Nat → (Nat → Nat → Int) → Int
  | 0, f => f 0 0
  | n + 1, f => subsets n (fun a b => f (a + 1) b) + subsets n fun a b => f a (b + 1)

/-- Choose the value at the separated member. -/
def cons (c : Bool) (s : A → Bool) : Option A → Bool := fun x => x.elim c s

theorem size_cons {s : A → Bool} {b : Bool} {n : Nat} (c : Bool) (h : Size { x // s x = b } n) :
    Size { x // cons c s x = b } (if c = b then n + 1 else n) := by
  obtain ⟨e⟩ := h
  split
  · next hc =>
    have e' : Bij { x // cons c s x = b } (Option { x // s x = b }) :=
      { toFun := fun
          | ⟨none, _⟩ => none
          | ⟨some x, h⟩ => some ⟨x, h⟩
        inv := fun
          | none => ⟨none, hc⟩
          | some x => ⟨some x.val, x.property⟩
        left := fun ⟨x, _⟩ => by cases x <;> rfl
        right := fun x => by cases x <;> rfl }
    exact ⟨(e'.trans (some' e)).trans (last n).symm⟩
  · next hc =>
    have e' : Bij { x // cons c s x = b } { x // s x = b } :=
      { toFun := fun
          | ⟨none, h⟩ => absurd h hc
          | ⟨some x, h⟩ => ⟨x, h⟩
        inv := fun x => ⟨some x.val, x.property⟩
        left := fun ⟨x, h⟩ => by
          cases x with
          | none => exact absurd h hc
          | some x => rfl
        right := fun _ => rfl }
    exact ⟨e'.trans e⟩

private def consBij (A : Type) : Bij (Bool × (A → Bool)) (Option A → Bool) where
  toFun x := cons x.1 x.2
  inv s := (s none, fun a => s (some a))
  left _ := rfl
  right s := funext fun x => by cases x <;> rfl

theorem total_cons [Listed A] (F : (Option A → Bool) → Int) :
    total F = (total fun s => F (cons true s)) + total fun s => F (cons false s) := by
  rw [← total_bij (consBij A), total_prod, total_list (l := [true, false]) (by simp) (by simp)]
  simp [consBij]

theorem total_subsets (n : Nat) : ∀ {A : Type} [Listed A], Size A n →
    ∀ (F : (A → Bool) → Int) (f : Nat → Nat → Int),
      (∀ s a b, Size { x // s x = true } a → Size { x // s x = false } b → F s = f a b) →
        total F = subsets n f := by
  induction n with
  | zero =>
    intro A _ ⟨e⟩ F f h
    have none' (x : A) : False := (e x).elim0
    have empty (s : A → Bool) (b : Bool) : Size { x // s x = b } 0 :=
      ⟨⟨fun x => (none' x.val).elim, fun i => i.elim0, fun x => (none' x.val).elim, fun i => i.elim0⟩⟩
    rw [total_single (fun x => (none' x).elim) F fun s ne =>
      absurd (funext fun x => (none' x).elim) ne]
    exact h _ 0 0 (empty _ _) (empty _ _)
  | succ n ih =>
    intro A _ ⟨e⟩ F f h
    let g := e.trans (last n)
    let along : Bij (Option (Fin n) → Bool) (A → Bool) :=
      { toFun := fun s x => s (g x)
        inv := fun s x => s (g.inv x)
        left := fun s => funext fun x => congrArg s (g.right x)
        right := fun s => funext fun x => congrArg s (g.left x) }
    have size (s : Option (Fin n) → Bool) (b : Bool) (a : Nat) (h : Size { x // s x = b } a) :
        Size { x // along s x = b } a := by
      obtain ⟨e'⟩ := h
      exact ⟨Bij.trans
        { toFun := fun x => ⟨g x.val, x.property⟩
          inv := fun x => ⟨g.inv x.val, (congrArg s (g.right x.val)).trans x.property⟩
          left := fun x => Subtype.ext (g.left x.val)
          right := fun x => Subtype.ext (g.right x.val) } e'⟩
    rw [← total_bij along, total_cons, subsets]
    congr 1
    · exact ih ⟨Bij.refl _⟩ _ _ fun s a b ha hb =>
        h _ _ _ (size _ _ _ (size_cons true ha)) (size _ _ _ (size_cons true hb))
    · exact ih ⟨Bij.refl _⟩ _ _ fun s a b ha hb =>
        h _ _ _ (size _ _ _ (size_cons false ha)) (size _ _ _ (size_cons false hb))

/-- Every part of a finite type has a size. -/
theorem exists_size (A : Type) [Listed A] : ∃ n, Size A n := by
  obtain ⟨l, nodup, mem⟩ := ‹Listed A›
  exact ⟨l.length, card_size.mp (by
    rw [card, total_list nodup mem]
    clear mem nodup
    induction l with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; omega)⟩

/-! ## The recurrences -/

private def cutBij : Bij ((V → Bool) × (I → Bool) × (O → Bool) × (P → Bool)) (Cut V I O P) where
  toFun s := ⟨s.1, s.2.1, s.2.2.1, s.2.2.2⟩
  inv S := (S.vertex, S.source, S.sink, S.photon)
  left _ := rfl
  right _ := rfl

private theorem total_cut [Listed V] [Listed I] [Listed O] [Listed P] (F : Cut V I O P → Int) :
    total F = total fun v => total fun i => total fun o => total fun p => F ⟨v, i, o, p⟩ := by
  rw [← total_bij cutBij, total_prod]
  refine total_congr fun v => ?_
  rw [total_prod]
  refine total_congr fun i => ?_
  rw [total_prod]
  rfl

private theorem sized [Listed V] [Listed I] [Listed O] [Listed P] {n i o p : Nat} (hv : Size V n)
    (hi : Size I i) (ho : Size O o) (hp : Size P p) :
    connections rule k V I O P = connectedCount rule k n i o p ∧
      contractions rule k V I O P = allCount rule k n i o p := by
  obtain ⟨v⟩ := hv
  obtain ⟨i⟩ := hi
  obtain ⟨o⟩ := ho
  obtain ⟨p⟩ := hp
  exact ⟨connections_rename v i o p, contractions_rename v i o p⟩

/-- Split off the component of an incoming electron. It has `a` vertices,
`c + 1` incoming and `e` outgoing electrons and `g` photons. -/
theorem source_recurrence (n i o p : Nat) :
    allCount rule k n (i + 1) o p =
      subsets n fun a b => subsets i fun c d => subsets o fun e f => subsets p fun g h =>
        connectedCount rule k a (c + 1) e g * allCount rule k b d f h := by
  rw [allCount, contractions_rename (Bij.refl _) (last i) (Bij.refl _) (Bij.refl _),
    component_sum (.inl (.inr none)), total_cut]
  refine total_subsets n ⟨Bij.refl _⟩ _ _ fun v a b va vb => ?_
  rw [total_cons]
  have other : (total fun s : Fin i → Bool => total fun o : Fin o → Bool => total fun p : Fin p → Bool =>
      if (⟨v, cons false s, o, p⟩ : Cut _ _ _ _).side (.inl (.inr none)) = true then
        connections rule k { x // v x = true } { x // cons false s x = true } { x // o x = true }
          { x // p x = true } *
        contractions rule k { x // v x = false } { x // cons false s x = false } { x // o x = false }
          { x // p x = false } else 0) = 0 :=
    (total_congr fun _ => (total_congr fun _ => (total_congr fun _ => ite_eq_right (by
      simp [Cut.side, cons])).trans total_zero).trans total_zero).trans total_zero
  refine (congrArg _ other).trans ((Int.add_zero _).trans ?_)
  refine total_subsets i ⟨Bij.refl _⟩ _ _ fun s c d sc sd => ?_
  refine total_subsets o ⟨Bij.refl _⟩ _ _ fun t e f te tf => ?_
  refine total_subsets p ⟨Bij.refl _⟩ _ _ fun u g h ug uh => ?_
  rw [ite_eq_left (by rfl)]
  exact congr (congrArg _ (sized va (size_cons true sc) te ug).1)
    (sized vb (size_cons true sd) tf uh).2

/-- Split off the component of an external photon. -/
theorem photon_recurrence (n i o p : Nat) :
    allCount rule k n i o (p + 1) =
      subsets n fun a b => subsets i fun c d => subsets o fun e f => subsets p fun g h =>
        connectedCount rule k a c e (g + 1) * allCount rule k b d f h := by
  rw [allCount, contractions_rename (Bij.refl _) (Bij.refl _) (Bij.refl _) (last p),
    component_sum (.inr (.inr none)), total_cut]
  refine total_subsets n ⟨Bij.refl _⟩ _ _ fun v a b va vb => ?_
  refine total_subsets i ⟨Bij.refl _⟩ _ _ fun s c d sc sd => ?_
  refine total_subsets o ⟨Bij.refl _⟩ _ _ fun t e f te tf => ?_
  rw [total_cons]
  have other : (total fun u : Fin p → Bool =>
      if (⟨v, s, t, cons false u⟩ : Cut _ _ _ _).side (.inr (.inr none)) = true then
        connections rule k { x // v x = true } { x // s x = true } { x // t x = true }
          { x // cons false u x = true } *
        contractions rule k { x // v x = false } { x // s x = false } { x // t x = false }
          { x // cons false u x = false } else 0) = 0 :=
    (total_congr fun _ => ite_eq_right (by simp [Cut.side, cons])).trans total_zero
  refine (congrArg _ other).trans ((Int.add_zero _).trans ?_)
  refine total_subsets p ⟨Bij.refl _⟩ _ _ fun u g h ug uh => ?_
  rw [ite_eq_left (by rfl)]
  exact congr (congrArg _ (sized va sc te (size_cons true ug)).1)
    (sized vb sd tf (size_cons true uh)).2

/-! ## Binomial coefficients -/

/-- The number of subsets of size `a` of a set with `n` members. -/
def binomial : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, a + 1 => binomial n a + binomial n (a + 1)

theorem binomial_zero {n a : Nat} (h : n < a) : binomial n a = 0 := by
  induction n generalizing a with
  | zero => cases a with
    | zero => omega
    | succ a => rfl
  | succ n ih => cases a with
    | zero => omega
    | succ a => rw [binomial, ih (by omega), ih (by omega)]

/-- The sum over the sizes of the first part. -/
def sizes (n : Nat) (f : Nat → Nat → Int) : Int :=
  ((List.range (n + 1)).map fun a => binomial n a * f a (n - a)).sum

private theorem sum_range_succ (f : Nat → Int) (n : Nat) :
    ((List.range (n + 1)).map f).sum = f 0 + ((List.range n).map fun a => f (a + 1)).sum := by
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  rfl

private theorem sum_range_last (f : Nat → Int) (n : Nat) :
    ((List.range (n + 1)).map f).sum = ((List.range n).map f).sum + f n := by
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

private theorem sum_add (f g : Nat → Int) (l : List Nat) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem subsets_choose (n : Nat) (f : Nat → Nat → Int) : subsets n f = sizes n f := by
  induction n generalizing f with
  | zero => simp [subsets, sizes, binomial]
  | succ n ih =>
    rw [subsets, ih, ih, sizes, sizes, sizes, sum_range_succ (n := n + 1)]
    have split : ((List.range (n + 1)).map fun a =>
        (binomial (n + 1) (a + 1) : Int) * f (a + 1) (n + 1 - (a + 1))).sum =
        ((List.range (n + 1)).map fun a => (binomial n a : Int) * f (a + 1) (n - a)).sum +
          ((List.range (n + 1)).map fun a => (binomial n (a + 1) : Int) * f (a + 1) (n - a)).sum := by
      rw [← sum_add]
      congr 1
      refine List.map_congr_left fun a _ => ?_
      rw [binomial, Int.natCast_add, Int.add_mul, show n + 1 - (a + 1) = n - a by omega]
    have shift : ((List.range (n + 1)).map fun a => (binomial n a : Int) * f a (n - a + 1)).sum =
        f 0 (n + 1) +
          ((List.range (n + 1)).map fun a => (binomial n (a + 1) : Int) * f (a + 1) (n - a)).sum := by
      rw [sum_range_succ, sum_range_last (n := n), binomial_zero (Nat.lt_succ_self n)]
      simp only [Int.natCast_zero, Int.zero_mul, Int.add_zero]
      congr 1
      · cases n <;> simp [binomial]
      · congr 1
        refine List.map_congr_left fun a h => ?_
        rw [show n - (a + 1) + 1 = n - a by have := List.mem_range.mp h; omega]
    rw [split, shift]
    simp only [binomial, Int.natCast_one, Int.one_mul, Nat.sub_zero]
    omega

/-! ## Symmetries -/

section Symmetry

variable {d : Contraction k V I O P}

/-- **Rigidity.** Renaming the vertices of a connected diagram with a leg changes
the diagram, unless no vertex moves. -/
theorem rigid (conn : d.Connected) (leg : I ⊕ O ⊕ P) (g : Bij V V)
    (fixed : d.map g (Bij.refl I) (Bij.refl O) (Bij.refl P) = d) : g = Bij.refl V := by
  classical
  have next (x : V ⊕ I) : d.flow.next (both g (Bij.refl I) x) = both g (Bij.refl O) (d.flow.next x) := by
    have := d.flow.map_next g (Bij.refl I) (Bij.refl O) x
    rwa [show d.flow.map g (Bij.refl I) (Bij.refl O) = d.flow from congrArg Contraction.flow fixed]
      at this
  have mate (y : V ⊕ P) : d.mate.mate (both g (Bij.refl P) y) = both g (Bij.refl P) (d.mate.mate y) := by
    have := d.map_mate g (Bij.refl I) (Bij.refl O) (Bij.refl P) y
    rwa [fixed] at this
  -- The fixed vertices and all legs form one side of a closed cut.
  let S : Cut V I O P := ⟨fun v => decide (g v = v), fun _ => true, fun _ => true, fun _ => true⟩
  have side {A : Type} (x : V ⊕ A) : Sum.elim S.vertex (fun _ => true) x = true ↔
      both g (Bij.refl A) x = x := by
    cases x with
    | inl v => exact decide_eq_true_iff.trans ⟨congrArg _, Sum.inl.inj⟩
    | inr a => exact iff_of_true rfl rfl
  have closed : d.Closed S := by
    constructor
    · intro x
      exact Bool.eq_iff_iff.mpr ((side _).trans (Iff.trans
        ⟨fun h => d.flow.next.inj ((next x).trans h), fun h => (next x).symm.trans (congrArg _ h)⟩
        (side x).symm))
    · intro y
      exact Bool.eq_iff_iff.mpr ((side _).trans (Iff.trans
        ⟨fun h => d.mate.mate_inj ((mate y).trans h), fun h => (mate y).symm.trans (congrArg _ h)⟩
        (side y).symm))
  obtain ⟨b, const⟩ := conn S closed
  have : b = true := by
    match leg with
    | .inl i => exact (const (.inl (.inr i))).symm
    | .inr (.inl o) => exact (const (.inr (.inl o))).symm
    | .inr (.inr p) => exact (const (.inr (.inr p))).symm
  subst this
  exact Bij.ext fun v => of_decide_eq_true (const (.inl (.inl v)))

theorem both_refl (x : A ⊕ B) : both (Bij.refl A) (Bij.refl B) x = x := by cases x <;> rfl

theorem both_trans (g h : Bij A A) (x : A ⊕ B) : both (g.trans h) (Bij.refl B) x =
    both h (Bij.refl B) (both g (Bij.refl B) x) := by cases x <;> rfl

variable (V I O P k rule) in
/-- The renamings of the vertices act on the connected contractions. -/
def relabel : Action (Bij V V) { d : Contraction k V I O P // d.Allowed rule ∧ d.Connected } where
  one := Bij.refl V
  mul g h := h.trans g
  inv := Bij.symm
  mul_assoc _ _ _ := rfl
  mul_one _ := rfl
  mul_inv g := Bij.ext g.right
  inv_mul g := Bij.ext g.left
  act g d := ⟨d.val.map g (Bij.refl I) (Bij.refl O) (Bij.refl P),
    (Flow.allowed_map _ _ _).mpr d.property.1, d.property.2.map _ _ _ _⟩
  act_one _ := Subtype.ext (Contraction.ext
    (fun x => (both_refl _).trans (congrArg _ (both_refl (B := I) x))) (fun _ => rfl)
    fun y => (both_refl _).trans (congrArg _ (both_refl (B := P) y)))
  act_mul g h d := Subtype.ext (Contraction.ext
    (fun x => (both_trans h g _).trans
      (congrArg (fun x => both g _ (both h _ (d.val.flow.next x))) (both_trans g.symm h.symm x)))
    (fun _ => rfl)
    fun y => (both_trans h g _).trans
      (congrArg (fun y => both g _ (both h _ (d.val.mate.mate y))) (both_trans g.symm h.symm y)))

/-- Connected diagrams up to the names of their vertices. -/
abbrev Diagram (rule : Rule) (k n i o p : Nat) : Type :=
  Quotient (relabel (Fin n) (Fin i) (Fin o) (Fin p) k rule).orbits

/-- **Labelled and unlabelled diagrams.** Every connected diagram with an external
leg arises from exactly `n!` contractions of `n` named vertices. -/
theorem unlabelled (n i o p : Nat) (leg : 0 < i + o + p) :
    connectedCount rule k n i o p = factorial n * card (Diagram rule k n i o p) := by
  have burnside := (relabel (Fin n) (Fin i) (Fin o) (Fin p) k rule).burnside
  rw [card_size.mpr (CycleSymmetry.permutation_order n)] at burnside
  rw [← burnside]
  have leg : Fin i ⊕ Fin o ⊕ Fin p :=
    if hi : 0 < i then .inl ⟨0, hi⟩ else if ho : 0 < o then .inr (.inl ⟨0, ho⟩)
      else .inr (.inr ⟨0, by omega⟩)
  rw [total_single (Bij.refl _) _ fun g ne => card_empty fun d =>
    ne (rigid d.val.property.2 leg g (congrArg Subtype.val d.property))]
  exact card_bij ⟨fun d => ⟨d, (relabel ..).act_one d⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩

end Symmetry

end Canon.QEDCounts
