import Canon.OpenBoundary

/-!
# Gluing two open objects along a marked cut

The two sides are distinguished. Their symmetry groups act on the set of
gluings through the two boundaries. A symmetry of a gluing is a pair of
symmetries that agree along the cut. It is a symmetry of the glued network
that preserves both sides. The glued network can have further symmetries.
-/

namespace Canon.Open

open Composition Chain
open Schreier (Generated Closure)

universe u v w z

variable {G G' : Type u} {B B' : Type v} {F : Type w}
  {K : Group G} {K' : Group G'} {L : Group B} {L' : Group B'}
  {H : G → Prop} {H' : G' → Prop}

/-! ## Pairs of symmetries -/

def pair (K : Group G) (K' : Group G') : Group (G × G') where
  one := (K.one, K'.one)
  mul a b := (K.mul a.1 b.1, K'.mul a.2 b.2)
  inv a := (K.inv a.1, K'.inv a.2)
  mul_assoc _ _ _ := Prod.ext (K.mul_assoc _ _ _) (K'.mul_assoc _ _ _)
  one_mul _ := Prod.ext (K.one_mul _) (K'.one_mul _)
  mul_one _ := Prod.ext (K.mul_one _) (K'.mul_one _)
  inv_mul _ := Prod.ext (K.inv_mul _) (K'.inv_mul _)
  mul_inv _ := Prod.ext (K.mul_inv _) (K'.mul_inv _)

def Both (H : G → Prop) (H' : G' → Prop) (a : G × G') : Prop := H a.1 ∧ H' a.2

theorem both_subgroup (S : IsSubgroup K H) (S' : IsSubgroup K' H') :
    IsSubgroup (pair K K') (Both H H') :=
  ⟨⟨S.one, S'.one⟩, fun a b => ⟨S.mul a.1 b.1, S'.mul a.2 b.2⟩,
    fun a => ⟨S.inv a.1, S'.inv a.2⟩⟩

def Hom.both (ρ : Hom K L) (ρ' : Hom K' L') : Hom (pair K K') (pair L L') where
  map a := (ρ.map a.1, ρ'.map a.2)
  map_mul _ _ := Prod.ext (ρ.map_mul _ _) (ρ'.map_mul _ _)

def Hom.inl (K : Group G) (K' : Group G') : Hom K (pair K K') :=
  ⟨(·, K'.one), fun _ _ => Prod.ext rfl (K'.one_mul _).symm⟩

def Hom.inr (K : Group G) (K' : Group G') : Hom K' (pair K K') :=
  ⟨(K.one, ·), fun _ _ => Prod.ext (K.one_mul _).symm rfl⟩

/-- Generators of a product, with the identity in the other factor. -/
def pairGenerators (K : Group G) (K' : Group G') (S : List G) (S' : List G') :
    List (G × G') :=
  S.map (Hom.inl K K').map ++ S'.map (Hom.inr K K').map

theorem pair_generated (S : List G) (S' : List G') :
    Generated (pair K K') (pairGenerators K K' S S') =
      Both (Generated K S) (Generated K' S') := by
  funext a
  apply propext
  constructor
  · apply Coset.generated_le (both_subgroup (Coset.generated_subgroup K S)
      (Coset.generated_subgroup K' S'))
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hd
      exact ⟨.gen hg, .one⟩
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hd
      exact ⟨.one, .gen hg⟩
  · rintro ⟨h, h'⟩
    have left := ((Hom.inl K K').generated_map h).lift (K := pair K K')
      (Q := (· ∈ pairGenerators K K' S S')) fun _ hm => .gen (List.mem_append_left _ hm)
    have right := ((Hom.inr K K').generated_map h').lift (K := pair K K')
      (Q := (· ∈ pairGenerators K K' S S')) fun _ hm => .gen (List.mem_append_right _ hm)
    have eq : (pair K K').mul ((Hom.inl K K').map a.1) ((Hom.inr K K').map a.2) = a :=
      Prod.ext (K.mul_one _) (K'.one_mul _)
    exact eq ▸ Closure.mul left right

theorem both_order {m n : Nat} (h : HasOrder H m) (h' : HasOrder H' n) :
    HasOrder (Both H H') (m * n) := by
  obtain ⟨xs, dx, mx, rfl⟩ := h
  obtain ⟨ys, dy, my, rfl⟩ := h'
  refine ⟨xs.flatMap fun x => ys.map (x, ·), ?_, ?_, ?_⟩
  · unfold List.Nodup
    rw [List.pairwise_flatMap]
    refine ⟨fun x _ => ?_, ?_⟩
    · exact List.pairwise_map.mpr (dy.imp fun ne eq => ne (congrArg Prod.snd eq))
    · refine dx.imp fun ne a ha b hb eq => ?_
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
      exact ne (congrArg Prod.fst eq)
  · rintro ⟨a, b⟩
    simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq, Both, ← mx, ← my]
    constructor
    · rintro ⟨x, hx, y, hy, rfl, rfl⟩
      exact ⟨hx, hy⟩
    · rintro ⟨hx, hy⟩
      exact ⟨a, hx, b, hy, rfl, rfl⟩
  · simp only [List.length_flatMap, List.length_map, List.map_const', List.sum_replicate_nat]

/-! ## The symmetries of a marked gluing -/

/-- Act through a homomorphism. -/
def pull (φ : Hom K L) (A : RightAction L F) : RightAction K F where
  act f g := A.act f (φ.map g)
  act_one f := by rw [φ.map_one, A.act_one]
  act_mul f g h := by rw [A.act_mul, φ.map_mul]

variable (ρ : Hom K L) (ρ' : Hom K' L') (A : RightAction (pair L L') F)

/-- Pairs of symmetries that preserve the gluing `f`. -/
def Marked (H : G → Prop) (H' : G' → Prop) (f : F) : G × G' → Prop :=
  stabiliser (pull (ρ.both ρ') A) (Both H H') f

variable {ρ ρ' A} {f : F}

theorem marked_subgroup (S : IsSubgroup K H) (S' : IsSubgroup K' H') :
    IsSubgroup (pair K K') (Marked ρ ρ' A H H' f) :=
  (both_subgroup S S').stabiliser _ _

/-- Symmetries of either side that fix its boundary need no partner. -/
theorem marked_kernel : (ρ.both ρ').Kernel (Marked ρ ρ' A H H' f) =
    Both (ρ.Kernel H) (ρ'.Kernel H') := by
  funext a
  apply propext
  constructor
  · rintro ⟨⟨⟨h, h'⟩, _⟩, eq⟩
    exact ⟨⟨h, congrArg Prod.fst eq⟩, ⟨h', congrArg Prod.snd eq⟩⟩
  · rintro ⟨⟨h, e⟩, ⟨h', e'⟩⟩
    have eq : (ρ.both ρ').map a = (pair L L').one := Prod.ext e e'
    exact ⟨⟨⟨h, h'⟩, (congrArg (A.act f) eq).trans (A.act_one f)⟩, eq⟩

/-- Every pair of boundary effects that preserves the gluing lifts. -/
theorem marked_image : (ρ.both ρ').Image (Marked ρ ρ' A H H' f) =
    stabiliser A (Both (ρ.Image H) (ρ'.Image H')) f := by
  funext b
  apply propext
  constructor
  · rintro ⟨a, ⟨⟨h, h'⟩, fix⟩, rfl⟩
    exact ⟨⟨⟨_, h, rfl⟩, ⟨_, h', rfl⟩⟩, fix⟩
  · rintro ⟨⟨⟨a, h, e⟩, ⟨a', h', e'⟩⟩, fix⟩
    have eq : (ρ.both ρ').map (a, a') = b := Prod.ext e e'
    exact ⟨(a, a'), ⟨⟨h, h'⟩, (congrArg (A.act f) eq).trans fix⟩, eq⟩

/-- The order of a marked symmetry group. Search only the boundary groups and
multiply by the two kernels. -/
theorem marked_order (S : IsSubgroup K H) (S' : IsSubgroup K' H') {m k k' : Nat}
    (cut : HasOrder (stabiliser A (Both (ρ.Image H) (ρ'.Image H')) f) m)
    (left : HasOrder (ρ.Kernel H) k) (right : HasOrder (ρ'.Kernel H') k') :
    HasOrder (Marked ρ ρ' A H H' f) (m * (k * k')) :=
  (ρ.both ρ').extension_order (marked_subgroup S S') (marked_image ▸ cut)
    (marked_kernel ▸ both_order left right)

/-- Lifts of the boundary stabiliser together with both kernels generate all
marked symmetries. The lifts can be chosen arbitrarily. -/
theorem marked_generates (S : IsSubgroup K H) (S' : IsSubgroup K' H')
    {N : List G} {N' : List G'} {W : List (G × G')}
    (left : Generated K N = ρ.Kernel H) (right : Generated K' N' = ρ'.Kernel H')
    (inside : ∀ a ∈ W, Both H H' a)
    (cut : Generated (pair L L') (W.map (ρ.both ρ').map) =
      stabiliser A (Both (ρ.Image H) (ρ'.Image H')) f) :
    Generated (pair K K') (pairGenerators K K' N N' ++ W) = Marked ρ ρ' A H H' f := by
  apply (ρ.both ρ').extension_generates (marked_subgroup S S')
  · rw [pair_generated, left, right, marked_kernel]
  · intro a ha
    have fix : stabiliser A (Both (ρ.Image H) (ρ'.Image H')) f ((ρ.both ρ').map a) :=
      cut ▸ Closure.gen (List.mem_map_of_mem ha)
    exact ⟨inside a ha, fix.2⟩
  · rw [cut, marked_image]

/-! ## Complete gluings and double cosets -/

/-- Undo a left symmetry, glue, then apply a right symmetry. -/
def biaction (L : Group B) : RightAction (pair L L) B where
  act f a := L.mul (L.mul (L.inv a.1) f) a.2
  act_one f := by
    have e : L.inv L.one = L.one := (inv_unique (L.one_mul _)).symm
    show L.mul (L.mul (L.inv L.one) f) L.one = f
    rw [e, L.one_mul, L.mul_one]
  act_mul f a b := by
    have e : L.inv (L.mul a.1 b.1) = L.mul (L.inv b.1) (L.inv a.1) := by
      refine (inv_unique ?_).symm
      rw [L.mul_assoc, ← L.mul_assoc b.1, L.mul_inv, L.one_mul, L.mul_inv]
    show L.mul (L.mul (L.inv b.1) (L.mul (L.mul (L.inv a.1) f) a.2)) b.2 =
      L.mul (L.mul (L.inv (L.mul a.1 b.1)) f) (L.mul a.2 b.2)
    simp only [e, L.mul_assoc]

theorem biaction_iff {f f' a b : B} :
    (biaction L).act f (a, b) = f' ↔ L.mul f b = L.mul a f' := by
  constructor
  · rintro rfl
    show L.mul f b = L.mul a (L.mul (L.mul (L.inv a) f) b)
    rw [← L.mul_assoc, ← L.mul_assoc, L.mul_inv, L.one_mul]
  · intro eq
    show L.mul (L.mul (L.inv a) f) b = f'
    rw [L.mul_assoc, eq, ← L.mul_assoc, L.inv_mul, L.one_mul]

/-- The classes of complete gluings are double cosets of the images. -/
theorem double_coset_iff {P Q : B → Prop} (S : IsSubgroup L P) (f f' : B) :
    (∃ a, Both P Q a ∧ (biaction L).act f a = f') ↔
      ∃ a b, P a ∧ Q b ∧ f' = L.mul (L.mul a f) b := by
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact ⟨L.inv a, b, S.inv ha, hb, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨(L.inv a, b), ⟨S.inv ha, hb⟩, ?_⟩
    show L.mul (L.mul (L.inv (L.inv a)) f) b = _
    rw [← inv_unique (L.inv_mul a)]


/-- For complete gluings the boundary factor is the intersection of the right
image with a conjugate of the left image. -/
theorem double_coset_stabiliser {P Q : B → Prop} (f : B) {m : Nat}
    (h : HasOrder (fun b => Q b ∧ P (L.mul (L.mul f b) (L.inv f))) m) :
    HasOrder (stabiliser (biaction L) (Both P Q) f) m := by
  obtain ⟨xs, distinct, mem, rfl⟩ := h
  refine ⟨xs.map fun b => (L.mul (L.mul f b) (L.inv f), b), ?_, ?_, List.length_map _⟩
  · exact List.pairwise_map.mpr (distinct.imp fun ne eq => ne (congrArg Prod.snd eq))
  · rintro ⟨a, b⟩
    have fix : (biaction L).Fixes f (a, b) ↔ L.mul (L.mul f b) (L.inv f) = a := by
      refine biaction_iff.trans ⟨fun eq => ?_, fun eq => ?_⟩
      · rw [eq, L.mul_assoc, L.mul_inv, L.mul_one]
      · rw [← eq, L.mul_assoc, L.inv_mul, L.mul_one]
    simp only [List.mem_map, mem, Prod.mk.injEq, stabiliser, Both, fix]
    constructor
    · rintro ⟨_, ⟨hb, ha⟩, rfl, rfl⟩
      exact ⟨⟨ha, hb⟩, rfl⟩
    · rintro ⟨⟨ha, hb⟩, rfl⟩
      exact ⟨b, ⟨hb, ha⟩, rfl, rfl⟩

/-- The order formula `|K_L| |K_R| |B ∩ f⁻¹ A f|` for a complete gluing. -/
theorem complete_order {ρ : Hom K L} {ρ' : Hom K' L} (S : IsSubgroup K H)
    (S' : IsSubgroup K' H') (f : B) {m k k' : Nat}
    (cut : HasOrder
      (fun b => ρ'.Image H' b ∧ ρ.Image H (L.mul (L.mul f b) (L.inv f))) m)
    (left : HasOrder (ρ.Kernel H) k) (right : HasOrder (ρ'.Kernel H') k') :
    HasOrder (Marked ρ ρ' (biaction L) H H' f) (m * (k * k')) :=
  marked_order S S' (double_coset_stabiliser f cut) left right

/-! ## Coverage by counting and cancellation in labelled sums -/

section Finite

variable {X : Type w} {P : X → Prop} {R : X → X → Prop}

/-- Inequivalent classes inside a finite set exhaust it once their sizes add
up to its size. No enumeration of the set is required at run time. -/
theorem mass_covers {reps : List (X × Nat)} {total : Nat} (whole : HasOrder P total)
    (sizes : ∀ r ∈ reps, HasOrder (R r.1) r.2)
    (inside : ∀ r ∈ reps, ∀ y, R r.1 y → P y)
    (apart : reps.Pairwise fun r s => ∀ y, R r.1 y → ¬ R s.1 y)
    (mass : (reps.map Prod.snd).sum = total) : ∀ y, P y → ∃ r ∈ reps, R r.1 y := by
  have joined : ∃ ys : List X, ys.Nodup ∧ ys.length = (reps.map Prod.snd).sum ∧
      ∀ y, y ∈ ys ↔ ∃ r ∈ reps, R r.1 y := by
    clear whole mass inside
    induction reps with
    | nil => exact ⟨[], .nil, rfl, by simp⟩
    | cons r reps ih =>
      obtain ⟨apartHead, apartTail⟩ := List.pairwise_cons.mp apart
      obtain ⟨ys, dy, ly, my⟩ := ih (fun s hs => sizes s (.tail _ hs)) apartTail
      obtain ⟨xs, dx, mx, lx⟩ := sizes r (.head _)
      refine ⟨xs ++ ys, List.nodup_append.mpr ⟨dx, dy, ?_⟩, ?_, ?_⟩
      · rintro a ha _ hb rfl
        obtain ⟨s, hs, rel⟩ := (my a).mp hb
        exact apartHead s hs a ((mx a).mp ha) rel
      · simp [lx, ly]
      · intro y
        simp [mx, my]
  obtain ⟨ys, dy, ly, my⟩ := joined
  obtain ⟨xs, dx, mx, lx⟩ := whole
  intro y hy
  apply (my y).mp
  apply Classical.byContradiction
  intro absent
  have sub : y :: ys ⊆ xs := by
    refine List.cons_subset.mpr ⟨(mx y).mpr hy, fun z hz => ?_⟩
    obtain ⟨r, hr, rel⟩ := (my z).mp hz
    exact (mx z).mpr (inside r hr z rel)
  have bound := (List.nodup_cons.mpr ⟨absent, dy⟩).length_le_of_subset sub
  simp only [List.length_cons] at bound
  omega

/-- A sign-reversing injection pairs the positive terms with the negative ones.
Apply it to an odd symmetry of one piece acting on all labelled gluings. The
symmetry need not fix any single gluing. -/
theorem odd_symmetry_balances {fs : List X} (distinct : fs.Nodup) (move : X → X)
    (into : ∀ f ∈ fs, move f ∈ fs) (inj : Function.Injective move) (sign : X → Bool)
    (flip : ∀ f ∈ fs, sign (move f) = !sign f) :
    (fs.filter fun f => sign f).length = (fs.filter fun f => !sign f).length := by
  have half (b : Bool) :
      (fs.filter fun f => sign f == b).length ≤ (fs.filter fun f => sign f == !b).length := by
    have nd : ((fs.filter fun f => sign f == b).map move).Nodup :=
      List.pairwise_map.mpr ((distinct.sublist List.filter_sublist).imp fun ne eq => ne (inj eq))
    have sub : (fs.filter fun f => sign f == b).map move ⊆ fs.filter fun f => sign f == !b := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      obtain ⟨hx, eq⟩ := List.mem_filter.mp hx
      refine List.mem_filter.mpr ⟨into x hx, ?_⟩
      rw [flip x hx, beq_iff_eq.mp eq, beq_self_eq_true]
    simpa using nd.length_le_of_subset sub
  have h := Nat.le_antisymm (half true) (half false)
  simpa using h

end Finite

end Canon.Open
