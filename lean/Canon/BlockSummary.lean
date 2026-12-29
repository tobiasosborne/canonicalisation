import Canon.Answer

/-!
# Signed minima with exact fibre multiplicities

A family has one entry per move, including repetitions of the same signed
image. Summaries compose by a disjoint choice or an independent product.
-/

namespace Canon.Blocks

abbrev Family (X : Type) := List (X × Bool)

structure Answer (X : Type) where
  image : X
  sign : Sign
  total : Nat
  mass : Nat
  deriving Repr, DecidableEq

def unionSign (u v : Sign) : Sign := if u = v then u else .zero

def productSign (e : Bool) (u v : Sign) : Sign :=
  if u = .zero ∨ v = .zero then .zero
  else if (decide (u = .negative) ^^ decide (v = .negative) ^^ e) then .negative
  else .positive

theorem union_sign (u v : Sign) (b : Bool) :
    (unionSign u v).allows b = true ↔ u.allows b = true ∨ v.allows b = true := by
  cases u <;> cases v <;> cases b <;> decide

theorem product_sign (e : Bool) (u v : Sign) (b : Bool) :
    (productSign e u v).allows b = true ↔
      ∃ i j, u.allows i = true ∧ v.allows j = true ∧ (i ^^ j ^^ e) = b := by
  cases e <;> cases u <;> cases v <;> cases b <;> decide

variable {X Y Z : Type}

def single (x : X) : Answer X := ⟨x, .positive, 1, 1⟩

def choose [LT X] [DecidableLT X] (a b : Answer X) : Answer X :=
  if a.image < b.image then {a with total := a.total + b.total}
  else if b.image < a.image then {b with total := a.total + b.total}
  else ⟨a.image, unionSign a.sign b.sign, a.total + b.total, a.mass + b.mass⟩

def combine (f : X → Y → Z) (e : Bool) (a : Answer X) (b : Answer Y) : Answer Z :=
  ⟨f a.image b.image, productSign e a.sign b.sign, a.total*b.total, a.mass*b.mass⟩

def cross (f : X → Y → Z) (e : Bool) (xs : Family X) (ys : Family Y) : Family Z :=
  xs.flatMap fun x => ys.map fun y => (f x.1 y.1, x.2 ^^ y.2 ^^ e)

def atImage [DecidableEq X] (x : X) (xs : Family X) : Family X :=
  xs.filter fun u => decide (u.1 = x)

structure Exact [LE X] [DecidableEq X] (xs : Family X) (a : Answer X) : Prop where
  least : ∀ u ∈ xs, a.image ≤ u.1
  signs : ∀ b, (a.image,b) ∈ xs ↔ a.sign.allows b = true
  total : xs.length = a.total
  mass : (atImage a.image xs).length = a.mass

variable {xs : Family X} {ys : Family Y} {a : Answer X} {b : Answer Y}

section Basic
variable [LE X] [DecidableEq X]

theorem Exact.attain (h : Exact xs a) : ∃ bit, (a.image,bit) ∈ xs :=
  ⟨decide (a.sign = .negative), (h.signs _).mpr (by cases a.sign <;> rfl)⟩

theorem single_exact [Std.Refl (α := X) (· ≤ ·)] (x : X) :
    Exact [(x,false)] (single x) := by
  refine ⟨List.forall_mem_singleton.mpr (Std.le_refl x), ?_, rfl, ?_⟩
  · intro bit
    cases bit <;> simp [single, Sign.allows]
  · simp [atImage, single]

variable [LT X] [DecidableLT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
  {zs : Family X} {c : Answer X}

omit [DecidableLT X] in
private theorem Exact.miss (h : Exact xs a) {z : X} (lt : z < a.image) :
    atImage z xs = [] ∧ ∀ b, (z,b) ∉ xs := by
  have ne (u) (hu : u ∈ xs) : u.1 ≠ z :=
    (Std.ne_of_lt (Std.lt_of_lt_of_le lt (h.least u hu))).symm
  exact ⟨List.filter_eq_nil_iff.mpr fun u hu e => ne u hu (of_decide_eq_true e),
    fun b hb => ne _ hb rfl⟩

theorem choose_exact (ha : Exact xs a) (hc : Exact zs c) :
    Exact (xs ++ zs) (choose a c) := by
  unfold choose
  split
  · rename_i lt
    obtain ⟨miss, none⟩ := hc.miss lt
    refine ⟨List.forall_mem_append.mpr ⟨ha.least, fun z hz =>
      Std.le_trans (Std.le_of_lt lt) (hc.least z hz)⟩, ?_, ?_, ?_⟩
    · intro bit
      simpa only [List.mem_append, none, or_false] using ha.signs bit
    · rw [List.length_append, ha.total, hc.total]
    · change (atImage a.image (xs ++ zs)).length = a.mass
      rw [atImage, List.filter_append, ← atImage, ← atImage, miss, List.append_nil]
      exact ha.mass
  · rename_i ge
    split
    · rename_i lt
      obtain ⟨miss, none⟩ := ha.miss lt
      refine ⟨List.forall_mem_append.mpr ⟨fun z hz =>
        Std.le_trans (Std.le_of_lt lt) (ha.least z hz), hc.least⟩, ?_, ?_, ?_⟩
      · intro bit
        simpa only [List.mem_append, none, false_or] using hc.signs bit
      · rw [List.length_append, ha.total, hc.total]
      · change (atImage c.image (xs ++ zs)).length = c.mass
        rw [atImage, List.filter_append, ← atImage, miss, List.nil_append]
        exact hc.mass
    · rename_i le
      have eq := ((Std.lt_trichotomy a.image c.image).resolve_left ge).resolve_right le
      refine ⟨List.forall_mem_append.mpr ⟨ha.least, ?_⟩, ?_, ?_, ?_⟩
      · rw [show (Answer.mk a.image _ _ _).image = a.image from rfl, eq]
        exact hc.least
      · intro bit
        simp only [List.mem_append, ha.signs, union_sign]
        rw [eq, hc.signs]
      · rw [List.length_append, ha.total, hc.total]
      · change (atImage a.image (xs ++ zs)).length = _
        rw [atImage, List.filter_append, List.length_append, ← atImage, ← atImage,
          ha.mass, eq, hc.mass]

end Basic

theorem length_cross (f : X → Y → Z) (e : Bool) (xs : Family X) (ys : Family Y) :
    (cross f e xs ys).length = xs.length * ys.length := by
  simp only [cross, List.length_flatMap, List.length_map, List.map_const', List.sum_replicate_nat]

section Products

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z] {f : X → Y → Z} {e : Bool}

private theorem hit_cross (tie : ∀ u ∈ xs, ∀ v ∈ ys,
    f u.1 v.1 = f a.image b.image ↔ u.1 = a.image ∧ v.1 = b.image) :
    atImage (f a.image b.image) (cross f e xs ys) =
      cross f e (atImage a.image xs) (atImage b.image ys) := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    obtain ⟨hit, rest⟩ := List.forall_mem_cons.mp tie
    specialize ih rest
    let pair := fun v : Y × Bool => (f u.1 v.1, u.2 ^^ v.2 ^^ e)
    change atImage _ (ys.map pair ++ cross f e us ys) = _
    rw [atImage, List.filter_append, ← atImage, ← atImage, ih]
    by_cases h : u.1 = a.image
    · have eq : atImage (f a.image b.image) (ys.map pair) = (atImage b.image ys).map pair := by
        rw [atImage, List.filter_map]
        apply congrArg (List.map pair)
        apply List.filter_congr
        intro v hv
        simp only [Function.comp_apply, pair]
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, hit v hv, h, eq_self, true_and]
      rw [eq]
      unfold atImage
      rw [List.filter_cons, decide_eq_true h]
      rfl
    · have miss : atImage (f a.image b.image) (ys.map pair) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro w hw ok
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
        exact h (((hit v hv).mp (of_decide_eq_true ok)).1)
      rw [miss, List.nil_append]
      unfold atImage
      rw [List.filter_cons, decide_eq_false h]
      rfl

variable [LE X] [LE Y] [LE Z]

theorem combine_exact (ha : Exact xs a) (hb : Exact ys b)
    (strict : ∀ u ∈ xs, ∀ v ∈ ys, f a.image b.image ≤ f u.1 v.1 ∧
      (f u.1 v.1 = f a.image b.image ↔ u.1 = a.image ∧ v.1 = b.image)) :
    Exact (cross f e xs ys) (combine f e a b) := by
  have ties := fun u hu v hv => (strict u hu v hv).2
  constructor
  · intro w hw
    obtain ⟨u, hu, mem⟩ := List.mem_flatMap.mp hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp mem
    exact (strict u hu v hv).1
  · intro bit
    simp only [combine, product_sign]
    constructor
    · intro hw
      obtain ⟨u, hu, mem⟩ := List.mem_flatMap.mp hw
      obtain ⟨v, hv, eq⟩ := List.mem_map.mp mem
      obtain ⟨ux, vy⟩ := (ties u hu v hv).mp (congrArg Prod.fst eq)
      refine ⟨u.2, v.2, (ha.signs _).mp ?_, (hb.signs _).mp ?_, congrArg Prod.snd eq⟩
      · rw [← ux]; exact hu
      · rw [← vy]; exact hv
    · rintro ⟨i, j, hi, hj, rfl⟩
      exact List.mem_flatMap.mpr ⟨_, (ha.signs i).mpr hi,
        List.mem_map.mpr ⟨_, (hb.signs j).mpr hj, rfl⟩⟩
  · rw [length_cross, ha.total, hb.total]; rfl
  · simp only [combine, hit_cross ties, length_cross, ha.mass, hb.mass]

def project (g : X → Y) (a : Answer X) : Answer Y :=
  ⟨g a.image, a.sign, a.total, a.mass⟩

omit [DecidableEq Z] [LE Z] in
theorem project_exact {g : X → Y} (ha : Exact xs a)
    (strict : ∀ u ∈ xs, g a.image ≤ g u.1 ∧ (g u.1 = g a.image ↔ u.1 = a.image)) :
    Exact (xs.map (fun x => (g x.1,x.2))) (project g a) := by
  constructor
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact (strict u hu).1
  · intro bit
    constructor
    · intro hv
      obtain ⟨u, hu, eq⟩ := List.mem_map.mp hv
      have e := (strict u hu).2.mp (congrArg Prod.fst eq)
      apply (ha.signs bit).mp
      rw [← e, ← show u.2 = bit from congrArg Prod.snd eq]
      exact hu
    · intro pos
      exact List.mem_map.mpr ⟨_, (ha.signs bit).mpr pos, rfl⟩
  · exact (List.length_map _).trans ha.total
  · rw [atImage, List.filter_map, List.length_map]
    refine Eq.trans (congrArg List.length (List.filter_congr ?_)) ha.mass
    intro u hu
    simp only [Function.comp_apply, project, (strict u hu).2]

end Products
end Canon.Blocks
