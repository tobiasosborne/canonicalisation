import Canon.QuarticCounts.Matchings

/-!
# Summing over vertex and slot permutations

A vertex has four slots. An element of `Wreath V` permutes the vertices and
the slots inside each vertex. Merge a chosen vertex into its image, letting
the image remember a longer path. This changes neither the cycles of slots
nor the trace on a tensor power, and gives the recurrence `step`.
-/

namespace Canon.QuarticCounts

open CycleSymmetry (Bij)

/-! ## Conjugate maps -/

/-- A bijection that carries one self-map to another. -/
structure Conjugacy {X Y : Type} (g : X → X) (h : Y → Y) where
  bij : Bij X Y
  eq : ∀ x, bij (g x) = h (bij x)

namespace Conjugacy

variable {X Y Z A B : Type} {g : X → X} {h : Y → Y} {k : Z → Z} {a : A → A} {b : B → B}

def refl (g : X → X) : Conjugacy g g := ⟨Bij.refl X, fun _ => rfl⟩

def symm (e : Conjugacy g h) : Conjugacy h g :=
  ⟨e.bij.symm, fun y => e.bij.inj (by
    show e.bij (e.bij.inv (h y)) = e.bij (g (e.bij.inv y))
    rw [e.bij.right, e.eq, e.bij.right])⟩

def trans (e : Conjugacy g h) (f : Conjugacy h k) : Conjugacy g k :=
  ⟨e.bij.trans f.bij, fun x => by
    show f.bij (e.bij (g x)) = k (f.bij (e.bij x))
    rw [e.eq, f.eq]⟩

def sum (e : Conjugacy g h) (f : Conjugacy a b) : Conjugacy (Sum.map g a) (Sum.map h b) where
  bij := ⟨Sum.map e.bij f.bij, Sum.map e.bij.inv f.bij.inv,
    fun x => by cases x <;> simp [e.bij.left, f.bij.left],
    fun x => by cases x <;> simp [e.bij.right, f.bij.right]⟩
  eq x := by cases x <;> simp [e.eq, f.eq]

def assoc (g : X → X) (h : Y → Y) (k : Z → Z) :
    Conjugacy (Sum.map (Sum.map g h) k) (Sum.map g (Sum.map h k)) where
  bij := ⟨Sum.elim (Sum.map id Sum.inl) fun z => .inr (.inr z),
    Sum.elim (fun x => .inl (.inl x)) (Sum.map Sum.inr id),
    fun x => by rcases x with (_ | _) | _ <;> rfl, fun x => by rcases x with _ | _ | _ <;> rfl⟩
  eq x := by rcases x with (_ | _) | _ <;> rfl

def comm (g : X → X) (h : Y → Y) : Conjugacy (Sum.map g h) (Sum.map h g) where
  bij := ⟨Sum.swap, Sum.swap, fun x => by simp, fun x => by simp⟩
  eq x := by cases x <;> rfl

theorem card_fixed [Listed X] [Listed Y] (e : Conjugacy g h) : card (Fixed g) = card (Fixed h) :=
  card_bij (Fixed.map e.bij e.eq)

end Conjugacy

/-- Concatenating lists of lengths forms the disjoint union of their cycles. -/
def Points.append : ∀ c d : List Nat, Conjugacy (rot (c ++ d)) (Sum.map (rot c) (rot d))
  | [], d =>
    { bij := ⟨Sum.inr, Sum.elim nofun id, fun _ => rfl, fun x => by
        cases x with
        | inl x => exact nomatch x
        | inr => rfl⟩
      eq := fun _ => rfl }
  | a :: c, d =>
    ((Conjugacy.refl (turn (a := a) 1)).sum (Points.append c d)).trans
      (Conjugacy.assoc (turn 1) (rot c) (rot d)).symm

/-! ## Symmetries of the slots -/

/-- Permutations of the four slots of a vertex. -/
abbrev Slots := Bij (Fin 4) (Fin 4)

/-- Permutations of the vertices together with one slot permutation each. -/
abbrev Wreath (V : Type) := Bij V V × (V → Slots)

/-- A matrix representation of the slot permutations over the integers.
Permutations act in the order written in `Bij.trans`, first `p` and then `q`. -/
structure Representation (D : Type) [Listed D] where
  entry : Slots → D → D → Int
  one : ∀ i, entry (Bij.refl _) i i = 1
  off : ∀ i j, i ≠ j → entry (Bij.refl _) i j = 0
  mul : ∀ p q i k, entry (p.trans q) i k = total fun j => entry q i j * entry p j k

variable {D : Type} [Listed D]

/-- The trace of a slot permutation. -/
noncomputable def Representation.character (R : Representation D) (p : Slots) : Int :=
  total fun i => R.entry p i i

/-- The trace on the tensor power with one factor for each vertex. The factor
at `v` goes to the factor at `g.1 v` by the matrix of `g.2 v`. -/
noncomputable def Representation.trace (R : Representation D) {V : Type} [Listed V]
    (g : Wreath V) : Int :=
  total fun w : V → D => product fun v => R.entry (g.2 v) (w (g.1 v)) (w v)

/-! ## Vertices with paths -/

/-- Slots of vertices `v` that each stand for a path of `l v + 1` vertices. -/
structure Layers {V : Type} (l : V → Nat) where
  vertex : V
  depth : Nat
  bound : depth ≤ l vertex
  slot : Fin 4

variable {V : Type}

theorem Layers.ext {l : V → Nat} {x y : Layers l} (hv : x.vertex = y.vertex)
    (hd : x.depth = y.depth) (hs : x.slot = y.slot) : x = y := by
  cases x
  cases y
  cases hv
  cases hd
  cases hs
  rfl

instance [Listed V] (l : V → Nat) : Listed (Layers l) :=
  .of_injective (β := (Σ v, Fin (l v + 1)) × Fin 4)
    (fun x => (⟨x.vertex, x.depth, Nat.lt_succ_of_le x.bound⟩, x.slot)) fun {x y} h => by
      cases x
      cases y
      obtain ⟨h, rfl⟩ := Prod.mk.inj h
      obtain ⟨rfl, h⟩ := Sigma.mk.inj h
      obtain rfl := Fin.mk.inj (eq_of_heq h)
      rfl

/-- Advance along the path. At its end apply the group element. -/
def advance (l : V → Nat) (g : Wreath V) (x : Layers l) : Layers l :=
  if h : x.depth < l x.vertex then ⟨x.vertex, x.depth + 1, h, x.slot⟩
  else ⟨g.1 x.vertex, 0, Nat.zero_le _, g.2 x.vertex x.slot⟩

/-- The weighted number of matchings fixed by group elements, with paths of
the given lengths and extra cycles `c`. -/
noncomputable def weighted (R : Representation D) [Listed V] (l : V → Nat)
    (c : List Nat) : Int :=
  total fun g : Wreath V => R.trace g * card (Fixed (Sum.map (advance l g) (rot c)))

/-! ## Relabelling vertices -/

section Relabel

variable {W : Type}

private def conjugate (e : Bij V W) : Bij (Wreath V) (Wreath W) where
  toFun g := (e.symm.trans (g.1.trans e), fun w => g.2 (e.inv w))
  inv g := (e.trans (g.1.trans e.symm), fun v => g.2 (e v))
  left g := Prod.ext (Bij.ext fun v => by
      show e.inv (e (g.1 (e.inv (e v)))) = _
      rw [e.left, e.left]) (funext fun v => congrArg g.2 (e.left v))
  right g := Prod.ext (Bij.ext fun v => by
      show e (e.inv (g.1 (e (e.inv v)))) = _
      rw [e.right, e.right]) (funext fun v => congrArg g.2 (e.right v))

private def relabelLabels (e : Bij V W) (D : Type) : Bij (W → D) (V → D) :=
  ⟨fun w v => w (e v), fun w v => w (e.inv v), fun w => funext fun v => congrArg w (e.right v),
    fun w => funext fun v => congrArg w (e.left v)⟩

private theorem trace_conjugate [Listed V] [Listed W] (R : Representation D) (e : Bij V W)
    (g : Wreath V) : R.trace (conjugate e g) = R.trace g := by
  rw [Representation.trace, Representation.trace, ← total_bij (relabelLabels e D)]
  refine total_congr fun w => ?_
  rw [← product_bij e]
  refine product_congr fun v => ?_
  show R.entry (g.2 (e.inv (e v))) (w (e (g.1 (e.inv (e v))))) (w (e v)) = _
  rw [e.left]
  rfl

private def moveLayers (e : Bij V W) (l : W → Nat) (g : Wreath V) :
    Conjugacy (advance (fun v => l (e v)) g) (advance l (conjugate e g)) where
  bij :=
    { toFun := fun x => ⟨e x.vertex, x.depth, x.bound, x.slot⟩
      inv := fun x => ⟨e.inv x.vertex, x.depth, by rw [e.right]; exact x.bound, x.slot⟩
      left := fun x => Layers.ext (e.left _) rfl rfl
      right := fun x => Layers.ext (e.right _) rfl rfl }
  eq x := by
    by_cases h : x.depth < l (e x.vertex)
    · simp [advance, h]
    · simp [advance, h, conjugate, Bij.trans, Bij.symm, e.left]

theorem weighted_relabel [Listed V] [Listed W] (R : Representation D) (e : Bij V W) (l : W → Nat)
    (c : List Nat) : weighted R (fun v => l (e v)) c = weighted R l c := by
  rw [weighted, weighted, ← total_bij (conjugate e)]
  refine total_congr fun g => ?_
  rw [trace_conjugate, ((moveLayers e l g).sum (.refl (rot c))).card_fixed]

end Relabel

/-- Points on a closed path of `k + 1` copies of a type. -/
abbrev Loop (k : Nat) (X : Type) := { i : Nat // i ≤ k } × X

/-- Advance around the closed path, applying a map once per circuit. -/
def around {X : Type} (k : Nat) (g : X → X) (x : Loop k X) : Loop k X :=
  if h : x.1.val < k then (⟨x.1.val + 1, h⟩, x.2) else (⟨0, Nat.zero_le _⟩, g x.2)

instance (k : Nat) : Listed { i : Nat // i ≤ k } :=
  .of_injective (β := Fin (k + 1)) (fun i => ⟨i.val, Nat.lt_succ_of_le i.property⟩)
    fun h => Subtype.ext (Fin.mk.inj h)

/-! ## Removing one vertex -/

section Remove

open Classical in
/-- Insert a vertex into a permutation just before the image `t`, or as a
fixed point. -/
private noncomputable def insertVertex (t : Option V) (p : Bij V V) :
    Bij (Option V) (Option V) :=
  match t with
  | none => ⟨Option.map p, Option.map p.inv, fun x => by cases x <;> simp [p.left],
      fun x => by cases x <;> simp [p.right]⟩
  | some b =>
    { toFun := fun
        | none => some b
        | some v => if p v = b then none else some (p v)
      inv := fun
        | none => some (p.inv b)
        | some w => if w = b then none else some (p.inv w)
      left := fun x => by
        cases x with
        | none => simp
        | some v =>
          by_cases h : p v = b
          · subst h
            simp [p.left]
          · simp [h, p.left]
      right := fun x => by
        cases x with
        | none => simp [p.right]
        | some w =>
          by_cases h : w = b
          · simp [h]
          · simp [h, p.right] }

/-- Bypass the extra vertex. -/
private def bypass (q : Bij (Option V) (Option V)) (v : V) : V :=
  match q (some v) with
  | some w => w
  | none => (q none).getD v

private theorem bypass_symm (q : Bij (Option V) (Option V)) (v : V) :
    bypass q.symm (bypass q v) = v := by
  have back : q.symm (q (some v)) = some v := q.left _
  cases h : q (some v) with
  | some w =>
    rw [h] at back
    simp only [bypass, h, back]
  | none =>
    rw [h] at back
    cases k : q none with
    | none => cases q.inj (h.trans k.symm)
    | some b =>
      have back' : q.symm (some b) = none := by rw [← k]; exact q.left _
      simp only [bypass, h, k, Option.getD_some, back', back]

private theorem insert_some (b v : V) (p : Bij V V) [Decidable (p v = b)] :
    insertVertex (some b) p (some v) = if p v = b then none else some (p v) := by
  simp only [insertVertex]
  congr

open Classical in
private noncomputable def vertexBij (V : Type) :
    Bij (Option V × Bij V V) (Bij (Option V) (Option V)) where
  toFun x := insertVertex x.1 x.2
  inv q := (q none, ⟨bypass q, bypass q.symm, bypass_symm q, bypass_symm q.symm⟩)
  left := fun ⟨t, p⟩ => by
    refine Prod.ext ?_ (Bij.ext fun v => ?_)
    · cases t <;> rfl
    · show bypass (insertVertex t p) v = p v
      cases t with
      | none => rfl
      | some b =>
        by_cases h : p v = b
        · simp [bypass, h, insertVertex]
        · simp [bypass, insert_some, h]
  right q := Bij.ext fun x => by
    show insertVertex (q none) _ x = q x
    cases k : q none with
    | none =>
      cases x with
      | none => exact k.symm
      | some v =>
        show some (bypass q v) = q (some v)
        cases h : q (some v) with
        | none => cases q.inj (h.trans k.symm)
        | some w => simp [bypass, h]
    | some b =>
      cases x with
      | none => exact k.symm
      | some v =>
        rw [insert_some]
        show (if bypass q v = b then none else some (bypass q v)) = _
        cases h : q (some v) with
        | none => simp [bypass, h, k]
        | some w =>
          have : w ≠ b := fun e => by cases q.inj (h.trans ((congrArg some e).trans k.symm))
          simp [bypass, h, this]

open Classical in
/-- Slot permutations before and after a merge. The vertex that preceded the
extra one absorbs its permutation `r`. -/
private noncomputable def insertSlots (t : Option V) (r : Slots) (g : Wreath V) :
    Option V → Slots
  | none => r
  | some v => if t = some (g.1 v) then (g.2 v).trans r.symm else g.2 v

/-- Add a vertex with a given image and slot permutation. -/
private noncomputable def insert (t : Option V) (r : Slots) (g : Wreath V) : Wreath (Option V) :=
  (insertVertex t g.1, insertSlots t r g)

private theorem cancel (p r : Slots) : (p.trans r.symm).trans r = p := Bij.ext fun _ => r.right _
private theorem cancel' (p r : Slots) : (p.trans r).trans r.symm = p := Bij.ext fun _ => r.left _

open Classical in
private noncomputable def insertBij (V : Type) :
    Bij (Option V × Slots × Wreath V) (Wreath (Option V)) where
  toFun x := insert x.1 x.2.1 x.2.2
  inv q :=
    let p := (vertexBij V).inv q.1
    (p.1, q.2 none, p.2, fun v => if p.1 = some (p.2 v) then (q.2 (some v)).trans (q.2 none)
      else q.2 (some v))
  left := fun ⟨t, r, p, l⟩ => by
    have h := (vertexBij V).left (t, p)
    have h1 : ((vertexBij V).inv (insertVertex t p)).1 = t := congrArg Prod.fst h
    have h2 : ((vertexBij V).inv (insertVertex t p)).2 = p := congrArg Prod.snd h
    refine Prod.ext h1 (Prod.ext rfl (Prod.ext h2 (funext fun v => ?_)))
    show (if ((vertexBij V).inv (insertVertex t p)).1 =
      some (((vertexBij V).inv (insertVertex t p)).2 v) then _ else _) = l v
    rw [h1, h2]
    by_cases e : t = some (p v)
    · simp only [insert, insertSlots, e, ite_true]
      exact cancel _ _
    · simp only [insert, insertSlots, e, ite_false]
  right := fun ⟨q, l⟩ => by
    refine Prod.ext ((vertexBij V).right q) (funext fun v => ?_)
    cases v with
    | none => rfl
    | some v =>
      simp only [insert, insertSlots]
      split
      · exact cancel' _ _
      · rfl

/-! ### The extra vertex fixed -/

variable [Listed V] (R : Representation D)

private def optionLabels (V D : Type) : Bij (Option V → D) (D × (V → D)) :=
  ⟨fun w => (w none, fun v => w (some v)), fun w x => x.elim w.1 w.2,
    fun w => funext fun x => by cases x <;> rfl, fun _ => rfl⟩

private theorem trace_fixed (r : Slots) (g : Wreath V) :
    R.trace (insert none r g) = R.character r * R.trace g := by
  rw [Representation.trace, ← total_bij (optionLabels V D).symm, total_prod,
    Representation.character, ← total_mul_right]
  refine total_congr fun d => ?_
  rw [Representation.trace, ← total_mul]
  refine total_congr fun w => ?_
  rw [product_option]
  simp [insert, insertVertex, insertSlots, optionLabels, Bij.symm]

private noncomputable def splitFixed (l : Option V → Nat) (r : Slots) (g : Wreath V) :
    Conjugacy (advance l (insert none r g))
      (Sum.map (around (l none) r) (advance (fun v => l (some v)) g)) where
  bij :=
    { toFun := fun
        | ⟨none, i, h, s⟩ => .inl (⟨i, h⟩, s)
        | ⟨some v, i, h, s⟩ => .inr ⟨v, i, h, s⟩
      inv := fun
        | .inl (⟨i, h⟩, s) => ⟨none, i, h, s⟩
        | .inr ⟨v, i, h, s⟩ => ⟨some v, i, h, s⟩
      left := fun ⟨v, _, _, _⟩ => by cases v <;> rfl
      right := fun x => by cases x <;> rfl }
  eq := fun ⟨v, i, _, s⟩ => by
    cases v with
    | none => by_cases h : i < l none <;> simp [advance, around, h, insert, insertVertex, insertSlots]
    | some v =>
      by_cases h : i < l (some v) <;> simp [advance, h, insert, insertVertex, insertSlots]

/-! ### The extra vertex merged with its image -/

open Classical in
/-- The image `b` extends its path by the path of the extra vertex. -/
noncomputable def mergedPath (l : Option V → Nat) (b v : V) : Nat :=
  if v = b then l (some b) + l none + 1 else l (some v)

private theorem trace_merged (b : V) (r : Slots) (g : Wreath V) :
    R.trace (insert (some b) r g) = R.trace g := by
  classical
  rw [Representation.trace, ← total_bij (optionLabels V D).symm, total_prod, total_comm,
    Representation.trace]
  refine total_congr fun w => ?_
  let a := g.1.inv b
  have ha : g.1 a = b := g.1.right b
  rw [← total_product a (fun d => R.entry r (w b) d)
    (fun d v => R.entry (insertSlots (some b) r g (some v))
      ((insertVertex (some b) g.1 (some v)).elim d w) (w v))]
  · refine total_congr fun d => ?_
    rw [product_option]
    rfl
  · intro d v ne
    have : g.1 v ≠ b := fun e => ne (g.1.inj (e.trans ha.symm))
    simp [insertSlots, insert_some, this, Ne.symm this]
  · simp only [insertSlots, insert_some, ha, ite_true, Option.elim_none]
    rw [← R.mul, cancel]

private noncomputable def splitMerged (l : Option V → Nat) (b : V) (r : Slots) (g : Wreath V) :
    Conjugacy (advance l (insert (some b) r g)) (advance (mergedPath l b) g) := by
  classical
  refine ⟨⟨fun
    | ⟨none, i, h, s⟩ => ⟨b, i, by
        change i ≤ l none at h
        simp only [mergedPath, ite_true]; omega, r s⟩
    | ⟨some v, i, h, s⟩ => ⟨v, if v = b then i + l none + 1 else i, by
        change i ≤ l (some v) at h
        by_cases e : v = b
        · subst e
          simp only [mergedPath, ite_true]; omega
        · simpa only [mergedPath, e, ite_false] using h, s⟩,
    fun ⟨v, i, h, s⟩ =>
      if e : v = b then
        if k : i ≤ l none then ⟨none, i, k, r.inv s⟩
        else ⟨some v, i - (l none + 1), by
          subst e
          simp only [mergedPath, ite_true] at h
          omega, s⟩
      else ⟨some v, i, by simpa only [mergedPath, e, ite_false] using h, s⟩, ?_, ?_⟩, ?_⟩
  · rintro ⟨v, i, h, s⟩
    cases v with
    | none =>
      change i ≤ l none at h
      simp [h, r.left]
    | some v =>
      by_cases e : v = b
      · simp only [e, ite_true, dite_true]
        rw [dite_eq_right (by omega)]
        exact Layers.ext rfl (by show i + l none + 1 - (l none + 1) = i; omega) rfl
      · simp [e]
  · rintro ⟨v, i, h, s⟩
    by_cases e : v = b
    · subst e
      by_cases k : i ≤ l none
      · simp [k, r.right]
      · simp only [dite_true, k, dite_false]
        exact Layers.ext rfl (by simp only [ite_true]; omega) rfl
    · simp [e]
  · rintro ⟨v, i, h, s⟩
    cases v with
    | none =>
      change i ≤ l none at h
      have below : i < mergedPath l b b := by simp only [mergedPath, ite_true]; omega
      by_cases k : i < l none
      · simp [advance, k, below]
      · obtain rfl : i = l none := by omega
        simp [advance, below, insert, insertVertex, insertSlots]
    | some v =>
      change i ≤ l (some v) at h
      by_cases k : i < l (some v)
      · by_cases e : v = b
        · subst e
          have : i + l none + 1 < mergedPath l v v := by simp only [mergedPath, ite_true]; omega
          simp only [advance, k, dite_true, ite_true, this]
          exact Layers.ext rfl (by show i + 1 + l none + 1 = i + l none + 1 + 1; omega) rfl
        · have : i < mergedPath l b v := by simpa only [mergedPath, e, ite_false] using k
          simp [advance, k, e, this]
      · have last : ¬ (if v = b then i + l none + 1 else i) < mergedPath l b v := by
          by_cases e : v = b
          · subst e
            simp only [mergedPath, ite_true]; omega
          · simpa only [mergedPath, e, ite_false] using k
        by_cases e : g.1 v = b
        · simp [advance, k, last, insert, insert_some, insertSlots, e, r.right, Bij.trans, Bij.symm]
        · simp [advance, k, last, insert, insert_some, insertSlots, e, Ne.symm e]

/-! ### The recurrence -/

/-- Every slot permutation acts on the paths of one vertex with cycles that
are its own cycles stretched by the number of vertices on the path. -/
def Cycles (t : Slots → List Nat) : Prop :=
  ∀ (r : Slots) (k : Nat), Nonempty (Conjugacy (around k r) (rot ((t r).map ((k + 1) * ·))))

theorem weighted_option {t : Slots → List Nat} (ht : Cycles t) (l : Option V → Nat) (c : List Nat) :
    weighted R l c =
      (total fun r : Slots => R.character r *
        weighted R (fun v => l (some v)) ((t r).map ((l none + 1) * ·) ++ c)) +
      card Slots * total fun b : V => weighted R (mergedPath l b) c := by
  rw [weighted, ← total_bij (insertBij V), total_prod, total_option]
  congr 1
  · rw [total_prod]
    refine total_congr fun r => ?_
    rw [weighted, ← total_mul]
    refine total_congr fun g => ?_
    show R.trace (insert none r g) * card (Fixed (Sum.map (advance l (insert none r g)) _)) = _
    obtain ⟨e⟩ := ht r (l none)
    rw [trace_fixed, Int.mul_assoc]
    congr 2
    exact (((splitFixed l r g).sum (.refl _)).trans
      (((Conjugacy.comm _ _).sum (.refl _)).trans ((Conjugacy.assoc _ _ _).trans
        ((Conjugacy.refl _).sum ((e.sum (.refl _)).trans (Points.append _ c).symm))))).card_fixed
  · rw [← total_mul]
    refine total_congr fun b => ?_
    rw [total_prod, card, ← total_mul_right]
    refine total_congr fun r => ?_
    rw [Int.one_mul]
    refine total_congr fun g => ?_
    show R.trace (insert (some b) r g) * card (Fixed (Sum.map (advance l (insert (some b) r g)) _)) = _
    rw [trace_merged]
    congr 1
    exact ((splitMerged l b r g).sum (.refl _)).card_fixed

end Remove

end Canon.QuarticCounts
