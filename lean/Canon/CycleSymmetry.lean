import Std

/-!
# Colour-preserving symmetries of alternating cycles

Edges are the points being permuted. Their left and right mates encode
incidence. Products act in written order. A true character bit means negative.

* `cycleBij` and `cycle_order` classify a single cycle by one edge image.
* `copiesBij`, `familyBij` and `family_order` classify all disjoint unions.
* `family_odd_iff` and `parts_survive_iff` decide when a negative fixer exists.
* `family_parity` and `LeftPairs.negative_transport` justify changes of labels.
* `family_reachable_iff` and `components_perm` recover the component sizes.
-/

namespace Canon.CycleSymmetry

variable {α β γ : Type}

/-- An explicit two-sided bijection, also used to witness exact counts. -/
structure Bij (α β : Type) where
  toFun : α → β
  inv : β → α
  left : ∀ x, inv (toFun x) = x
  right : ∀ y, toFun (inv y) = y

instance : CoeFun (Bij α β) (fun _ => α → β) := ⟨Bij.toFun⟩

namespace Bij

def refl (α : Type) : Bij α α := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def symm (e : Bij α β) : Bij β α := ⟨e.inv, e.toFun, e.right, e.left⟩

def trans (e : Bij α β) (f : Bij β γ) : Bij α γ where
  toFun x := f (e x)
  inv y := e.inv (f.inv y)
  left x := by rw [f.left, e.left]
  right y := by rw [e.right, f.right]

theorem inj (e : Bij α β) {x y : α} (h : e x = e y) : x = y := by
  rw [← e.left x, ← e.left y, h]

@[ext] theorem ext {e f : Bij α β} (h : ∀ x, e x = f x) : e = f := by
  have inv : ∀ y, e.inv y = f.inv y :=
    fun y => e.inj (by rw [e.right, h, f.right])
  cases e
  cases f
  congr <;> exact funext (by assumption)

end Bij

/-- All edge permutations respecting both colours. -/
structure Auto (L R : α → α) extends Bij α α where
  mapL : ∀ x, toFun (L x) = L (toFun x)
  mapR : ∀ x, toFun (R x) = R (toFun x)

namespace Auto

variable {L R : α → α}

instance : CoeFun (Auto L R) (fun _ => α → α) := ⟨fun g => g.toBij.toFun⟩

@[ext] theorem ext {g h : Auto L R} (e : ∀ x, g x = h x) : g = h := by
  have eq : g.toBij = h.toBij := Bij.ext e
  cases g
  cases h
  congr

def one (L R : α → α) : Auto L R :=
  ⟨Bij.refl α, fun _ => rfl, fun _ => rfl⟩

def mul (g h : Auto L R) : Auto L R where
  toBij := g.toBij.trans h.toBij
  mapL x := by change h (g (L x)) = L (h (g x)); rw [g.mapL, h.mapL]
  mapR x := by change h (g (R x)) = R (h (g x)); rw [g.mapR, h.mapR]

def symm (g : Auto L R) : Auto L R where
  toBij := g.toBij.symm
  mapL x := g.toBij.inj (by change g (g.inv (L x)) = g (L (g.inv x)); rw [g.mapL, g.right, g.right])
  mapR x := g.toBij.inj (by change g (g.inv (R x)) = g (R (g.inv x)); rw [g.mapR, g.right, g.right])

theorem mul_assoc (g h j : Auto L R) : (g.mul h).mul j = g.mul (h.mul j) := rfl
theorem one_mul (g : Auto L R) : (one L R).mul g = g := rfl
theorem mul_one (g : Auto L R) : g.mul (one L R) = g := rfl
theorem symm_mul (g : Auto L R) : g.symm.mul g = one L R := Auto.ext g.right
theorem mul_symm (g : Auto L R) : g.mul g.symm = one L R := Auto.ext g.left

end Auto

/-! ## One cycle -/

abbrev Port (k : Nat) := Fin k × Bool

variable {k : Nat} [NeZero k]

def left (x : Port k) : Port k := (x.1, !x.2)

def right (x : Port k) : Port k :=
  if x.2 then (x.1 + 1, false) else (x.1 - 1, true)

abbrev Cycle (k : Nat) [NeZero k] := Auto (left (k := k)) right

def base (k : Nat) [NeZero k] : Port k := (0, false)

omit [NeZero k] in
private theorem add_comm (a b : Fin k) : a + b = b + a := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_add, Nat.add_comm]

omit [NeZero k] in
private theorem add_assoc (a b c : Fin k) : a + b + c = a + (b + c) := by
  apply Fin.ext
  simp only [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

omit [NeZero k] in
@[simp] private theorem sub_add (a b : Fin k) : a - b + b = a := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_sub, Nat.mod_add_mod, show k - b.val + a.val + b.val = a.val + k by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

omit [NeZero k] in
@[simp] private theorem add_sub (a b : Fin k) : a + b - b = a := by
  apply Fin.ext
  rw [Fin.val_sub, Fin.val_add, Nat.add_mod_mod, show k - b.val + (a.val + b.val) = a.val + k by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

omit [NeZero k] in
private theorem cancel_add {a b c : Fin k} (h : a + c = b + c) : a = b := by
  rw [← add_sub a c, ← add_sub b c, h]

@[simp] private theorem sub_zero (a : Fin k) : a - 0 = a := by
  simpa using sub_add a 0

omit [NeZero k] in
@[simp] private theorem sub_sub (a b : Fin k) : a - (a - b) = b := by
  apply cancel_add (c := a - b)
  rw [sub_add, add_comm b, sub_add]

theorem matchings (x : Port k) :
    left (left x) = x ∧ left x ≠ x ∧ right (right x) = x ∧ right x ≠ x := by
  obtain ⟨i, b⟩ := x
  cases b <;> simp [left, right]

/-- Images of the base edge parametrise rotations and reflections. -/
def move (p x : Port k) : Port k :=
  (if p.2 then p.1 - x.1 else p.1 + x.1, x.2 ^^ p.2)

@[simp] theorem move_base (p : Port k) : move p (base k) = p := by
  simp [move, base]

omit [NeZero k] in
theorem move_left (p x : Port k) : move p (left x) = left (move p x) := by
  obtain ⟨i, b⟩ := x
  obtain ⟨a, c⟩ := p
  cases b <;> cases c <;> rfl

theorem move_right (p x : Port k) : move p (right x) = right (move p x) := by
  obtain ⟨i, b⟩ := x
  obtain ⟨a, c⟩ := p
  cases b <;> cases c <;> simp [move, right]
  · apply cancel_add (c := 1)
    rw [add_assoc, sub_add, sub_add]
  · apply cancel_add (c := i - 1)
    rw [sub_add, add_assoc, add_comm 1, sub_add, sub_add]
  · exact (add_assoc ..).symm
  · apply cancel_add (c := 1)
    rw [sub_add]
    apply cancel_add (c := i)
    rw [add_assoc, add_comm 1, sub_add, sub_add]

def motion (p : Port k) : Cycle k where
  toFun := move p
  inv x := (if p.2 then p.1 - x.1 else x.1 - p.1, x.2 ^^ p.2)
  left x := by
    obtain ⟨a, c⟩ := p
    cases c <;> simp [move, add_comm a]
  right x := by
    obtain ⟨a, c⟩ := p
    cases c <;> simp [move, add_comm a]
  mapL := move_left p
  mapR := move_right p

/-- Induction along the connected two-colour graph, including the double edge. -/
theorem connected {P : Port k → Prop} (start : P (base k))
    (l : ∀ x, P x → P (left x)) (r : ∀ x, P x → P (right x)) (x : Port k) : P x := by
  have reach (n : Nat) : P (Fin.ofNat k n, false) := by
    induction n with
    | zero => exact start
    | succ n ih =>
      have step : P (Fin.ofNat k n + Fin.ofNat k 1, false) := r _ (l _ ih)
      rw [Fin.add_ofNat, Fin.val_ofNat] at step
      have eq : Fin.ofNat k (n % k + 1) = Fin.ofNat k (n + 1) :=
        Fin.ext (Nat.mod_add_mod ..)
      rwa [eq] at step
  obtain ⟨i, b⟩ := x
  have h := reach i.val
  rw [Fin.ofNat_val_eq_self] at h
  cases b
  · exact h
  · exact l _ h

theorem determined {g h : Cycle k} (e : g (base k) = h (base k)) : g = h := by
  apply Auto.ext
  refine connected (P := fun x => g x = h x) e ?_ ?_
  · intro x ih
    rw [g.mapL, h.mapL, ih]
  · intro x ih
    rw [g.mapR, h.mapR, ih]

def cycleBij (k : Nat) [NeZero k] : Bij (Cycle k) (Port k) where
  toFun g := g (base k)
  inv := motion
  left g := determined (move_base (g (base k)))
  right := move_base

/-! ## Counting without a finite-type library -/

/-- A cardinality claim includes existence of an exact ranking. -/
def Size (α : Type) (n : Nat) : Prop := Nonempty (Bij α (Fin n))

namespace Size

variable {a b d : Nat}

theorem fin (n : Nat) : Size (Fin n) n := ⟨Bij.refl _⟩

theorem bool : Size Bool 2 :=
  ⟨⟨fun b => if b then 1 else 0, fun i => i == 1, by decide, by decide⟩⟩

theorem via (e : Bij α β) (h : Size β a) : Size α a := by
  obtain ⟨f⟩ := h
  exact ⟨e.trans f⟩

theorem singleton (x : α) (h : ∀ y, x = y) : Size α 1 :=
  ⟨⟨fun _ => 0, fun _ => x, h, fun _ => Subsingleton.elim _ _⟩⟩

private def grid (a b : Nat) : Bij (Fin a × Fin b) (Fin (a * b)) where
  toFun x := ⟨b * x.1.val + x.2.val, by
    have le := Nat.mul_le_mul_right b x.1.isLt
    rw [Nat.succ_mul, Nat.mul_comm x.1.val] at le
    omega⟩
  inv i :=
    have pos : 0 < b := Nat.pos_of_ne_zero (fun hb => by have := i.pos; simp [hb] at this)
    (⟨i.val / b, (Nat.div_lt_iff_lt_mul pos).mpr i.isLt⟩, ⟨i.val % b, Nat.mod_lt _ pos⟩)
  left x := Prod.ext (Fin.ext (by
      simp only [Nat.mul_add_div x.2.pos, Nat.div_eq_of_lt x.2.isLt, Nat.add_zero]))
    (Fin.ext (by simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt x.2.isLt]))
  right i := Fin.ext (Nat.div_add_mod ..)

theorem prod (x : Size α a) (y : Size β b) : Size (α × β) (a * b) := by
  obtain ⟨e⟩ := x
  obtain ⟨f⟩ := y
  refine via ⟨fun p => (e p.1, f p.2), fun q => (e.inv q.1, f.inv q.2), ?_, ?_⟩ ⟨grid a b⟩
  · intro p
    simp [e.left, f.left]
  · intro q
    simp [e.right, f.right]

private def split (A : Fin (d + 1) → Type) :
    Bij (∀ i, A i) (A 0 × (∀ i : Fin d, A i.succ)) where
  toFun f := (f 0, fun i => f i.succ)
  inv p := Fin.cases p.1 p.2
  left f := by funext i; cases i using Fin.cases <;> simp
  right p := by simp

theorem pi {A : Fin d → Type} {n : Fin d → Nat} (h : ∀ i, Size (A i) (n i)) :
    Size (∀ i, A i) (List.ofFn n).prod := by
  induction d with
  | zero =>
    rw [List.ofFn_zero, List.prod_nil]
    exact singleton (fun i => Fin.elim0 i) fun _ => funext (fun i => Fin.elim0 i)
  | succ d ih =>
    rw [List.ofFn_succ, List.prod_cons]
    exact via (split A) (prod (h 0) (ih (A := fun i => A i.succ) (n := fun i => n i.succ)
      (fun i => h i.succ)))

theorem power (h : Size α a) (d : Nat) : Size (Fin d → α) (a ^ d) := by
  induction d with
  | zero => exact singleton (fun i => Fin.elim0 i) fun _ => funext (fun i => Fin.elim0 i)
  | succ d ih =>
    rw [Nat.pow_succ, Nat.mul_comm]
    exact via (split (fun _ => α)) (prod h ih)

end Size

theorem cycle_order (k : Nat) [NeZero k] : Size (Cycle k) (2 * k) := by
  rw [Nat.mul_comm]
  exact Size.via (cycleBij k) (Size.prod (Size.fin k) Size.bool)

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

namespace Bij

variable {n : Nat}

private def swap (j x : Fin (n + 1)) : Fin (n + 1) :=
  if x = 0 then j else if x = j then 0 else x

@[simp] private theorem swap_zero (j : Fin (n + 1)) : swap j 0 = j := by simp [swap]
@[simp] private theorem swap_self (j : Fin (n + 1)) : swap j j = 0 := by
  by_cases h : j = 0 <;> simp [swap, h]

@[simp] private theorem swap_swap (j x : Fin (n + 1)) : swap j (swap j x) = x := by
  by_cases h : x = 0
  · simp [h]
  by_cases e : x = j
  · simp [e]
  simp [swap, h, e]

private def exchange (j : Fin (n + 1)) : Bij (Fin (n + 1)) (Fin (n + 1)) :=
  ⟨swap j, swap j, swap_swap j, swap_swap j⟩

private def extend (p : Bij (Fin n) (Fin n)) : Bij (Fin (n + 1)) (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun i => (p i).succ)
  inv := Fin.cases 0 (fun i => (p.inv i).succ)
  left i := by cases i using Fin.cases <;> simp [p.left]
  right i := by cases i using Fin.cases <;> simp [p.right]

private theorem nonzero (p : Bij (Fin (n + 1)) (Fin (n + 1))) (h : p 0 = 0)
    (i : Fin n) : p i.succ ≠ 0 :=
  fun eq => Fin.succ_ne_zero i (p.inj (eq.trans h.symm))

private def shrink (p : Bij (Fin (n + 1)) (Fin (n + 1))) (h : p 0 = 0) :
    Bij (Fin n) (Fin n) where
  toFun i := (p i.succ).pred (nonzero p h i)
  inv i := (p.inv i.succ).pred (by
    intro eq
    exact Fin.succ_ne_zero i ((p.right i.succ).symm.trans ((congrArg p.toFun eq).trans h)))
  left i := by apply Fin.succ_inj.mp; simp [p.left]
  right i := by apply Fin.succ_inj.mp; simp [p.right]

private theorem extend_shrink (p : Bij (Fin (n + 1)) (Fin (n + 1))) (h : p 0 = 0) :
    extend (shrink p h) = p := by
  apply Bij.ext
  intro i
  cases i using Fin.cases <;> simp [extend, shrink, h]

private theorem extend_inj (p q : Bij (Fin n) (Fin n)) (h : extend p = extend q) : p = q := by
  apply Bij.ext
  intro i
  have eq := congrArg (fun f => f.toFun i.succ) h
  simpa [extend] using eq

/-- Choose the image of zero, swap it back to zero, then remove zero. -/
def permStep (n : Nat) :
    Bij (Bij (Fin (n + 1)) (Fin (n + 1))) (Fin (n + 1) × Bij (Fin n) (Fin n)) where
  toFun p := (p 0, shrink (p.trans (exchange (p 0))) (by simp [trans, exchange]))
  inv x := (extend x.2).trans (exchange x.1)
  left p := by
    dsimp only
    rw [extend_shrink]
    exact Bij.ext fun _ => swap_swap ..
  right x := by
    apply Prod.ext
    · simp [trans, exchange, extend]
    · apply extend_inj
      rw [extend_shrink]
      apply Bij.ext
      intro i
      simp [trans, exchange, extend]

end Bij

theorem permutation_order (m : Nat) : Size (Bij (Fin m) (Fin m)) (factorial m) := by
  induction m with
  | zero => exact Size.singleton (Bij.refl _) fun _ => Bij.ext (fun i => Fin.elim0 i)
  | succ m ih => exact Size.via (Bij.permStep m) (Size.prod (Size.fin _) ih)

/-! ## Several cycles of one size -/

variable {m : Nat}

abbrev CopyEdge (k m : Nat) := Fin m × Port k

def copyL (x : CopyEdge k m) : CopyEdge k m := (x.1, left x.2)
def copyR (x : CopyEdge k m) : CopyEdge k m := (x.1, right x.2)

abbrev Copies (k m : Nat) [NeZero k] := Auto (copyL (k := k) (m := m)) copyR

def target (g : Copies k m) (i : Fin m) : Fin m := (g (i, base k)).1

theorem same_copy (g : Copies k m) (i : Fin m) (x : Port k) :
    (g (i, x)).1 = target g i := by
  refine connected (P := fun y => (g (i, y)).1 = target g i) rfl ?_ ?_ x
  · intro y ih
    change (g (copyL (i, y))).1 = _
    rw [g.mapL]
    exact ih
  · intro y ih
    change (g (copyR (i, y))).1 = _
    rw [g.mapR]
    exact ih

theorem target_mul (g h : Copies k m) (i : Fin m) :
    target (g.mul h) i = target h (target g i) :=
  same_copy h _ (g (i, base k)).2

def exchangeCopies (g : Copies k m) : Bij (Fin m) (Fin m) where
  toFun := target g
  inv := target g.symm
  left i := by
    rw [← target_mul]
    exact congrArg Prod.fst (g.left (i, base k))
  right i := by
    rw [← target_mul]
    exact congrArg Prod.fst (g.right (i, base k))

def internal (g : Copies k m) (i : Fin m) : Cycle k where
  toFun x := (g (i, x)).2
  inv y := (g.inv (target g i, y)).2
  left x := by
    rw [← same_copy g i x]
    exact congrArg Prod.snd (g.left (i, x))
  right y := by
    have e : (g.inv (target g i, y)).1 = i :=
      (same_copy g.symm _ _).trans ((exchangeCopies g).left i)
    have h : (i, (g.inv (target g i, y)).2) = g.inv (target g i, y) := Prod.ext e.symm rfl
    rw [h, g.right]
  mapL x := congrArg Prod.snd (g.mapL (i, x))
  mapR x := congrArg Prod.snd (g.mapR (i, x))

theorem copies_apply (g : Copies k m) (i : Fin m) (x : Port k) :
    g (i, x) = (target g i, internal g i x) :=
  Prod.ext (same_copy g i x) rfl

theorem internal_mul (g h : Copies k m) (i : Fin m) :
    internal (g.mul h) i = (internal g i).mul (internal h (target g i)) := by
  apply Auto.ext
  intro x
  change (h (g (i, x))).2 = _
  rw [copies_apply g]
  rfl

/-- Each source cycle carries its own motion before the components are permuted. -/
def assemble (v : Fin m → Cycle k) (p : Bij (Fin m) (Fin m)) : Copies k m where
  toFun x := (p x.1, v x.1 x.2)
  inv y := (p.inv y.1, (v (p.inv y.1)).inv y.2)
  left x := by simp [p.left, Bij.left]
  right y := by simp [p.right, Bij.right]
  mapL x := Prod.ext rfl ((v x.1).mapL x.2)
  mapR x := Prod.ext rfl ((v x.1).mapR x.2)

def copiesBij (k m : Nat) [NeZero k] :
    Bij (Copies k m) ((Fin m → Cycle k) × Bij (Fin m) (Fin m)) where
  toFun g := (internal g, exchangeCopies g)
  inv x := assemble x.1 x.2
  left g := Auto.ext fun x => (copies_apply g x.1 x.2).symm
  right _ := Prod.ext (funext fun _ => Auto.ext fun _ => rfl) (Bij.ext fun _ => rfl)

theorem copies_order (k m : Nat) [NeZero k] :
    Size (Copies k m) ((2 * k) ^ m * factorial m) :=
  Size.via (copiesBij k m) (Size.prod (Size.power (cycle_order k) m) (permutation_order m))

/-! ## Detecting size intrinsically -/

/-- One step follows the left mate, then the right mate. -/
def walk (L R : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => R (L (walk L R n x))

theorem Auto.map_walk {L R : α → α} (g : Auto L R) (n : Nat) (x : α) :
    g (walk L R n x) = walk L R n (g x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk, g.mapR, g.mapL, ih, walk]

theorem walk_base (k : Nat) [NeZero k] (n : Nat) :
    walk left right n (base k) = (Fin.ofNat k n, false) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk, ih]
    change (Fin.ofNat k n + Fin.ofNat k 1, false) = _
    rw [Fin.add_ofNat, Fin.val_ofNat]
    exact Prod.ext (Fin.ext (Nat.mod_add_mod ..)) rfl

theorem period (x : Port k) (n : Nat) : walk left right n x = x ↔ k ∣ n := by
  have b : walk left right n (base k) = base k ↔ k ∣ n := by
    rw [walk_base]
    simp [base, Fin.ext_iff, Nat.dvd_iff_mod_eq_zero]
  let g := motion x
  have e : g (base k) = x := move_base x
  rw [← e, ← g.map_walk]
  exact ⟨fun h => b.mp (g.toBij.inj h), fun h => congrArg g.toFun (b.mpr h)⟩

/-! ## An arbitrary finite multiplicity vector

Index `i` represents half-length `i.val + 1`. Its multiplicity may be zero.
-/

variable {d : Nat} {μ : Fin d → Nat}

abbrev Edge (μ : Fin d → Nat) := (i : Fin d) × CopyEdge (i.val + 1) (μ i)

def familyL (x : Edge μ) : Edge μ := ⟨x.1, copyL x.2⟩
def familyR (x : Edge μ) : Edge μ := ⟨x.1, copyR x.2⟩

abbrev Family (μ : Fin d → Nat) := Auto (familyL (μ := μ)) familyR

theorem family_matchings (x : Edge μ) :
    familyL (familyL x) = x ∧ familyL x ≠ x ∧ familyR (familyR x) = x ∧ familyR x ≠ x := by
  obtain ⟨i, j, p⟩ := x
  obtain ⟨ll, ln, rr, rn⟩ := matchings p
  simp [familyL, familyR, copyL, copyR, ll, ln, rr, rn]

theorem family_period (x : Edge μ) (n : Nat) :
    walk familyL familyR n x = x ↔ x.1.val + 1 ∣ n := by
  obtain ⟨i, j, p⟩ := x
  have eq : walk familyL familyR n (⟨i, j, p⟩ : Edge μ) = ⟨i, j, walk left right n p⟩ := by
    induction n with
    | zero => rfl
    | succ n ih => rw [walk, ih, walk]; rfl
  rw [eq]
  simp [period]

theorem same_size (g : Family μ) (x : Edge μ) : (g x).1 = x.1 := by
  have eq (n : Nat) : (g x).1.val + 1 ∣ n ↔ x.1.val + 1 ∣ n := by
    rw [← family_period, ← family_period, ← g.map_walk]
    exact ⟨g.toBij.inj, congrArg g.toFun⟩
  apply Fin.ext
  exact Nat.succ.inj (Nat.dvd_antisymm ((eq _).mpr (Nat.dvd_refl _))
    ((eq _).mp (Nat.dvd_refl _)))

private def restrict (g : Family μ) (i : Fin d) (x : CopyEdge (i.val + 1) (μ i)) :
    CopyEdge (i.val + 1) (μ i) :=
  cast (congrArg (fun j : Fin d => CopyEdge (j.val + 1) (μ j)) (same_size g ⟨i, x⟩))
    (g ⟨i, x⟩).2

private theorem repack (g : Family μ) (i : Fin d) (x : CopyEdge (i.val + 1) (μ i)) :
    (⟨i, restrict g i x⟩ : Edge μ) = g ⟨i, x⟩ :=
  Sigma.ext (same_size g ⟨i, x⟩).symm (cast_heq ..)

private theorem unpack {i : Fin d} {x y : CopyEdge (i.val + 1) (μ i)}
    (e : (⟨i, x⟩ : Edge μ) = ⟨i, y⟩) : x = y := eq_of_heq (Sigma.mk.inj e).2

/-- Restrict any automorphism to a single half-length. -/
def block (g : Family μ) (i : Fin d) : Copies (i.val + 1) (μ i) where
  toFun := restrict g i
  inv := restrict g.symm i
  left x := by
    apply unpack
    rw [repack, repack]
    exact g.left _
  right y := by
    apply unpack
    rw [repack, repack]
    exact g.right _
  mapL x := by
    apply unpack
    rw [repack]
    change g (familyL ⟨i, x⟩) = familyL ⟨i, restrict g i x⟩
    rw [g.mapL, repack]
  mapR x := by
    apply unpack
    rw [repack]
    change g (familyR ⟨i, x⟩) = familyR ⟨i, restrict g i x⟩
    rw [g.mapR, repack]

theorem family_apply (g : Family μ) (i : Fin d) (x : CopyEdge (i.val + 1) (μ i)) :
    g ⟨i, x⟩ = ⟨i, block g i x⟩ := (repack g i x).symm

theorem block_mul (g h : Family μ) (i : Fin d) :
    block (g.mul h) i = (block g i).mul (block h i) := by
  apply Auto.ext
  intro x
  apply unpack
  change (⟨i, block (g.mul h) i x⟩ : Edge μ) = ⟨i, block h i (block g i x)⟩
  rw [← family_apply, ← family_apply, ← family_apply]
  rfl

def union (v : ∀ i : Fin d, Copies (i.val + 1) (μ i)) : Family μ where
  toFun x := ⟨x.1, v x.1 x.2⟩
  inv x := ⟨x.1, (v x.1).inv x.2⟩
  left x := by simp [Bij.left]
  right x := by simp [Bij.right]
  mapL x := congrArg (Sigma.mk x.1) ((v x.1).mapL x.2)
  mapR x := congrArg (Sigma.mk x.1) ((v x.1).mapR x.2)

@[simp] theorem block_union (v : ∀ i : Fin d, Copies (i.val + 1) (μ i)) (i : Fin d) :
    block (union v) i = v i :=
  Auto.ext fun x => unpack (family_apply (union v) i x).symm

def familyBij (μ : Fin d → Nat) : Bij (Family μ) (∀ i, Copies (i.val + 1) (μ i)) where
  toFun := block
  inv := union
  left g := Auto.ext fun x => (family_apply g x.1 x.2).symm
  right v := funext (block_union v)

/-- Exact order of the full two-colour stabiliser in normal form. -/
theorem family_order (μ : Fin d → Nat) :
    Size (Family μ)
      (List.ofFn fun i : Fin d => (2 * (i.val + 1)) ^ μ i * factorial (μ i)).prod :=
  Size.via (familyBij μ) (Size.pi fun i => copies_order (i.val + 1) (μ i))

/-! ## Antisymmetry on the left pairs -/

def xorList : List Bool → Bool
  | [] => false
  | b :: bs => b ^^ xorList bs

def xorFin (f : Fin d → Bool) : Bool := xorList (List.ofFn f)

private theorem xor_perm {xs ys : List Bool} (p : xs.Perm ys) : xorList xs = xorList ys := by
  induction p with
  | nil => rfl
  | cons x _ ih => rw [xorList, xorList, ih]
  | swap x y xs => simp only [xorList, Bool.xor_left_comm y x]
  | trans _ _ ih jh => exact ih.trans jh

private theorem xor_zero {xs : List α} {f : α → Bool} (h : ∀ x ∈ xs, f x = false) :
    xorList (xs.map f) = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a, b⟩ := List.forall_mem_cons.mp h
    rw [List.map_cons, xorList, a, ih b]
    rfl

theorem xorFin_perm (p : Bij (Fin d) (Fin d)) (f : Fin d → Bool) :
    xorFin (fun i => f (p i)) = xorFin f := by
  have hd : ((List.finRange d).map p.toFun).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (List.nodup_finRange d).imp (fun ne eq => ne (p.inj eq))
  have perm := (List.perm_ext_iff_of_nodup hd (List.nodup_finRange d)).mpr (by
    intro i
    exact iff_of_true (List.mem_map.mpr ⟨p.inv i, List.mem_finRange _, p.right i⟩)
      (List.mem_finRange _))
  apply xor_perm
  simpa only [List.finRange, List.map_ofFn, Function.comp_def] using perm.map f

theorem xorFin_xor (f g : Fin d → Bool) :
    xorFin (fun i => f i ^^ g i) = (xorFin f ^^ xorFin g) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [xorFin, List.ofFn_succ, xorList]
    unfold xorFin at ih
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    simp only [Bool.xor_assoc]
    rw [Bool.xor_left_comm (g 0)]

theorem xorFin_const (d : Nat) (b : Bool) :
    xorFin (fun _ : Fin d => b) = (b && decide (d % 2 = 1)) := by
  induction d with
  | zero => simp [xorFin, xorList]
  | succ d ih =>
    rw [xorFin, List.ofFn_succ, xorList, ← xorFin, ih]
    cases b
    · simp
    · by_cases h : d % 2 = 1
      · simp [h, show (d + 1) % 2 ≠ 1 by omega]
      · simp [h, show (d + 1) % 2 = 1 by omega]

theorem xorFin_single (j : Fin d) (b : Bool) :
    xorFin (fun i => if i = j then b else false) = b := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    rw [xorFin, List.ofFn_succ, xorList, ← xorFin]
    cases j using Fin.cases with
    | zero =>
      simp only [↓reduceIte, Fin.succ_ne_zero, xorFin_const, Bool.false_and, Bool.xor_false]
    | succ i =>
      simp only [ite_eq_right (Fin.succ_ne_zero i).symm, Fin.succ_inj, ih, Bool.false_xor]

def reflection (g : Cycle k) : Bool := (g (base k)).2

/-- Count a reversal at a left pair when its false slot reaches a true slot. -/
def cycleNegative (g : Cycle k) : Bool := xorFin fun i => (g (i, false)).2

theorem orientation (g : Cycle k) (x : Port k) :
    (g x).2 = (x.2 ^^ reflection g) := by
  have e : motion (g (base k)) = g := (cycleBij k).left g
  exact congrArg (fun h : Cycle k => (h x).2) e.symm

theorem cycle_sign (g : Cycle k) :
    cycleNegative g = (reflection g && decide (k % 2 = 1)) := by
  simp only [cycleNegative, orientation, Bool.false_xor, xorFin_const]

theorem cycle_negative_iff (g : Cycle k) :
    cycleNegative g = true ↔ reflection g = true ∧ k % 2 = 1 := by
  simp [cycle_sign]

theorem cycle_character (g h : Cycle k) :
    cycleNegative (g.mul h) = (cycleNegative g ^^ cycleNegative h) := by
  have e : reflection (g.mul h) = (reflection g ^^ reflection h) :=
    orientation h (g (base k))
  rw [cycle_sign, cycle_sign, cycle_sign, e, Bool.and_xor_distrib_right]

theorem reflection_involution (g : Cycle k) (h : reflection g = true) (x : Port k) :
    g (g x) = x := by
  obtain ⟨⟨a, b⟩, e⟩ : ∃ p, g = motion p := ⟨_, ((cycleBij k).left g).symm⟩
  subst g
  have hb : b = true := by
    change (move (a, b) (base k)).2 = true at h
    rwa [move_base] at h
  subst b
  change move (a, true) (move (a, true) x) = x
  simp [move]

/-- Every reflection consists of exactly k disjoint transpositions.
The false member of each orbit is its unique representative. -/
theorem reflection_swaps (g : Cycle k) (h : reflection g = true) :
    ∃ e : Bij (Port k) (Port k), ∀ x, g (e x) = e (left x) := by
  let f (x : Port k) := if x.2 then g (x.1, false) else x
  have inv (x : Port k) : (if (f x).2 then (g (f x)).1 else (f x).1, (f x).2) = x := by
    obtain ⟨i, b⟩ := x
    cases b <;> simp [f, orientation, h, reflection_involution g h]
  refine ⟨⟨f, fun y => (if y.2 then (g y).1 else y.1, y.2), inv, ?_⟩, ?_⟩
  · rintro ⟨i, b⟩
    cases b
    · rfl
    · have eq : ((g (i, true)).1, false) = g (i, true) :=
        Prod.ext rfl (by simp [orientation, h])
      change g ((g (i, true)).1, false) = _
      rw [eq, reflection_involution g h]
  · rintro ⟨i, b⟩
    cases b
    · rfl
    · exact reflection_involution g h (i, false)

def copiesNegative (g : Copies k m) : Bool := xorFin fun i => cycleNegative (internal g i)

def familyNegative (g : Family μ) : Bool := xorFin fun i => copiesNegative (block g i)

theorem copies_character (g h : Copies k m) :
    copiesNegative (g.mul h) = (copiesNegative g ^^ copiesNegative h) := by
  simp only [copiesNegative, internal_mul, cycle_character]
  rw [xorFin_xor]
  exact congrArg (fun b => copiesNegative g ^^ b)
    (xorFin_perm (exchangeCopies g) (fun i => cycleNegative (internal h i)))

theorem family_character (g h : Family μ) :
    familyNegative (g.mul h) = (familyNegative g ^^ familyNegative h) := by
  simp only [familyNegative, block_mul, copies_character]
  rw [xorFin_xor]

theorem exchanges_positive (p : Bij (Fin m) (Fin m)) :
    copiesNegative (assemble (fun _ => Auto.one left right) p : Copies k m) = false := by
  change xorFin (fun _ : Fin m => xorFin fun _ : Fin k => false) = false
  simp [xorFin_const]

theorem xorFin_true {f : Fin d → Bool} (h : xorFin f = true) : ∃ i, f i = true := by
  apply Classical.byContradiction
  intro hn
  have zero : f = fun _ => false := funext fun i =>
    Bool.eq_false_iff.mpr (fun e => hn ⟨i, e⟩)
  simp [zero, xorFin_const] at h

theorem copies_odd_iff (k m : Nat) [NeZero k] :
    (∃ g : Copies k m, copiesNegative g = true) ↔ 0 < m ∧ k % 2 = 1 := by
  constructor
  · rintro ⟨g, h⟩
    obtain ⟨i, hi⟩ := xorFin_true h
    exact ⟨i.pos, ((cycle_negative_iff _).mp hi).2⟩
  · rintro ⟨pos, odd⟩
    let j : Fin m := ⟨0, pos⟩
    let v : Fin m → Cycle k := fun i => motion (0, decide (i = j))
    refine ⟨assemble v (Bij.refl _), ?_⟩
    have eq (i : Fin m) : cycleNegative (v i) = if i = j then true else false := by
      rw [cycle_sign, reflection]
      change ((move (0, decide (i = j)) (base k)).2 && _) = _
      simp [move_base, odd]
    change xorFin (fun i => cycleNegative (v i)) = true
    exact (congrArg xorFin (funext eq)).trans (xorFin_single j true)

theorem family_odd_iff (μ : Fin d → Nat) :
    (∃ g : Family μ, familyNegative g = true) ↔
      ∃ i : Fin d, 0 < μ i ∧ (i.val + 1) % 2 = 1 := by
  constructor
  · rintro ⟨g, h⟩
    obtain ⟨i, hi⟩ := xorFin_true h
    exact ⟨i, (copies_odd_iff _ _).mp ⟨block g i, hi⟩⟩
  · rintro ⟨i, hi⟩
    obtain ⟨g, hg⟩ := (copies_odd_iff _ _).mpr hi
    let v : ∀ j, Copies (j.val + 1) (μ j) := fun j =>
      if e : i = j then e ▸ g else Auto.one copyL copyR
    refine ⟨union v, ?_⟩
    have eq (j : Fin d) : copiesNegative (block (union v) j) = if j = i then true else false := by
      rw [block_union]
      by_cases h : i = j
      · subst j
        simp [v, hg]
      · rw [show v j = Auto.one copyL copyR by simp [v, h], ite_eq_right (Ne.symm h)]
        exact exchanges_positive (Bij.refl _)
    exact (congrArg xorFin (funext eq)).trans (xorFin_single i true)

/-! ## Moving the result to other edge labels -/

section Transport

variable {L R : α → α} {L' R' : β → β} (e : Bij α β)
  (le : ∀ x, e (L x) = L' (e x)) (re : ∀ x, e (R x) = R' (e x))

private theorem inv_intertwine {F : α → α} {G : β → β}
    (h : ∀ x, e (F x) = G (e x)) (y : β) : e.inv (G y) = F (e.inv y) := by
  apply e.inj
  rw [h, e.right, e.right]

include le re in
def Auto.transport (g : Auto L R) : Auto L' R' where
  toBij := (e.symm.trans g.toBij).trans e
  mapL y := by
    change e (g (e.inv (L' y))) = L' (e (g (e.inv y)))
    rw [inv_intertwine e le, g.mapL, le]
  mapR y := by
    change e (g (e.inv (R' y))) = R' (e (g (e.inv y)))
    rw [inv_intertwine e re, g.mapR, re]

include le re in
def autoBij : Bij (Auto L R) (Auto L' R') where
  toFun := Auto.transport e le re
  inv := Auto.transport e.symm (inv_intertwine e le) (inv_intertwine e re)
  left g := by
    apply Auto.ext
    intro x
    change e.inv (e (g (e.inv (e x)))) = g x
    rw [e.left, e.left]
  right h := by
    apply Auto.ext
    intro y
    change e (e.inv (h (e (e.inv y)))) = h y
    rw [e.right, e.right]

include le re in
theorem autoBij_apply (g : Auto L R) (x : α) : autoBij e le re g (e x) = e (g x) := by
  change e (g (e.inv (e x))) = e (g x)
  rw [e.left]

end Transport

/-! ## Partitions presented as lists -/

def multiplicity (d : Nat) (parts : List Nat) (i : Fin d) : Nat := parts.count (i.val + 1)

theorem parts_order (d : Nat) (parts : List Nat) :
    Size (Family (multiplicity d parts))
      (List.ofFn fun i : Fin d =>
        (2 * (i.val + 1)) ^ parts.count (i.val + 1) * factorial (parts.count (i.val + 1))).prod :=
  family_order _

/-- Specialise to a separately implemented factorial and product formula. -/
theorem parts_order_eq {d order : Nat} {parts : List Nat} (fac : Nat → Nat)
    (zero : fac 0 = 1) (step : ∀ n, fac (n + 1) = (n + 1) * fac n)
    (eq : order = (List.ofFn fun i : Fin d =>
      (2 * (i.val + 1)) ^ parts.count (i.val + 1) * fac (parts.count (i.val + 1))).prod) :
    Size (Family (multiplicity d parts)) order := by
  have h : fac = factorial := by
    funext n
    induction n with
    | zero => exact zero
    | succ n ih => rw [step, ih, factorial]
  rw [eq, h]
  exact parts_order d parts

theorem parts_odd_iff {parts : List Nat} (bounds : ∀ k ∈ parts, 0 < k ∧ k ≤ d) :
    (∃ g : Family (multiplicity d parts), familyNegative g = true) ↔
      ∃ k ∈ parts, k % 2 = 1 := by
  rw [family_odd_iff]
  constructor
  · rintro ⟨i, pos, odd⟩
    exact ⟨i.val + 1, List.count_pos_iff.mp pos, odd⟩
  · rintro ⟨k, hk, odd⟩
    obtain ⟨pos, le⟩ := bounds k hk
    refine ⟨⟨k - 1, by omega⟩, ?_⟩
    simpa [multiplicity, Nat.sub_add_cancel pos, List.count_pos_iff, odd] using hk

theorem parts_survive_iff {parts : List Nat} (bounds : ∀ k ∈ parts, 0 < k ∧ k ≤ d) :
    (parts.all fun k => k % 2 == 0) = true ↔
      ∀ g : Family (multiplicity d parts), familyNegative g = false := by
  rw [List.all_eq_true]
  constructor
  · intro even g
    apply Bool.eq_false_iff.mpr
    intro odd
    obtain ⟨k, hk, ho⟩ := (parts_odd_iff bounds).mp ⟨g, odd⟩
    have := eq_of_beq (even k hk)
    omega
  · intro pos k hk
    apply beq_iff_eq.mpr
    apply Classical.byContradiction
    intro h
    obtain ⟨g, odd⟩ := (parts_odd_iff bounds).mpr ⟨k, hk, by omega⟩
    rw [pos g] at odd
    contradiction

/-! ## Inversion parity

Use an arbitrary injective rank and subtract the parity of the original
enumeration. This allows both the rank and the enumeration to change.
-/

def inversions (rank : α → Nat) : List α → Bool
  | [] => false
  | x :: xs => xorList (xs.map fun y => decide (rank y < rank x)) ^^ inversions rank xs

def edgeParity (rank : α → Nat) (xs : List α) (g : Bij α α) : Bool :=
  inversions rank (xs.map g.toFun) ^^ inversions rank xs

theorem edgeParity_sorted {r : α → Nat} {xs : List α}
    (sorted : xs.Pairwise fun x y => r x < r y) (g : Bij α α) :
    edgeParity r xs g = inversions r (xs.map g.toFun) := by
  have zero : inversions r xs = false := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨head, tail⟩ := List.pairwise_cons.mp sorted
      rw [inversions, ih tail, Bool.xor_false]
      exact xor_zero fun y hy => decide_eq_false (Nat.not_lt_of_ge (Nat.le_of_lt (head y hy)))
  rw [edgeParity, zero, Bool.xor_false]

theorem inversions_map (rank : β → Nat) (f : α → β) (xs : List α) :
    inversions rank (xs.map f) = inversions (rank ∘ f) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, inversions, ih, List.map_map]; rfl

private theorem inv_swap {rank : α → Nat} (hr : Function.Injective rank)
    {x y : α} (ne : x ≠ y) (xs : List α) :
    inversions rank (y :: x :: xs) = !inversions rank (x :: y :: xs) := by
  have diff : rank x ≠ rank y := fun e => ne (hr e)
  simp only [inversions, List.map_cons, xorList]
  rcases Nat.lt_or_gt_of_ne diff with h | h
  · simp [h, Nat.not_lt_of_ge (Nat.le_of_lt h), Bool.xor_left_comm]
  · simp [h, Nat.not_lt_of_ge (Nat.le_of_lt h), Bool.xor_left_comm]

private theorem xor_regroup (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  simp only [Bool.xor_assoc, Bool.xor_left_comm b c]

private theorem inv_perm {r s : α → Nat} (hr : Function.Injective r) (hs : Function.Injective s)
    {xs ys : List α} (p : xs.Perm ys) :
    (inversions r xs ^^ inversions s xs) = (inversions r ys ^^ inversions s ys) := by
  induction p with
  | nil => rfl
  | @cons x xs ys p ih =>
    simp only [inversions]
    rw [xor_perm (p.map (fun y => decide (r y < r x))),
      xor_perm (p.map (fun y => decide (s y < s x))),
      xor_regroup, ih, ← xor_regroup]
  | swap x y xs =>
    by_cases h : x = y
    · rw [h]
    · rw [inv_swap hr h, inv_swap hs h, Bool.not_xor, Bool.xor_not, Bool.not_not]
  | trans _ _ ih jh => exact ih.trans jh

theorem edgeParity_perm {r : α → Nat} (hr : Function.Injective r) {xs ys : List α}
    (p : xs.Perm ys) (g : Bij α α) : edgeParity r xs g = edgeParity r ys g := by
  rw [edgeParity, edgeParity, inversions_map, inversions_map]
  exact inv_perm (fun _ _ h => g.inj (hr h)) hr p

private theorem map_all {xs : List α} (nd : xs.Nodup) (all : ∀ x, x ∈ xs) (g : Bij α α) :
    (xs.map g.toFun).Perm xs := by
  have nd' : (xs.map g.toFun).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact nd.imp (fun ne eq => ne (g.inj eq))
  exact (List.perm_ext_iff_of_nodup nd' nd).mpr fun x =>
    iff_of_true (List.mem_map.mpr ⟨_, all (g.inv x), g.right x⟩) (all x)

theorem edgeParity_mul {r : α → Nat} (hr : Function.Injective r)
    {xs : List α} (nd : xs.Nodup) (all : ∀ x, x ∈ xs) (g h : Bij α α) :
    edgeParity r xs (g.trans h) = (edgeParity r xs g ^^ edgeParity r xs h) := by
  rw [← edgeParity_perm hr (map_all nd all g) h]
  simp only [edgeParity, List.map_map]
  exact (show ∀ a b c : Bool, (a ^^ b) = ((c ^^ b) ^^ (a ^^ c)) by decide) _ _ _

theorem edgeParity_rank {r s : α → Nat} (hr : Function.Injective r) (hs : Function.Injective s)
    {xs : List α} (nd : xs.Nodup) (all : ∀ x, x ∈ xs) (g : Bij α α) :
    edgeParity r xs g = edgeParity s xs g := by
  have eq := inv_perm hr hs (map_all nd all g)
  unfold edgeParity
  exact (show ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → (a ^^ c) = (b ^^ d) by decide) _ _ _ _ eq

theorem edgeParity_transport {L R : α → α} {L' R' : β → β} (e : Bij α β)
    (le : ∀ x, e (L x) = L' (e x)) (re : ∀ x, e (R x) = R' (e x)) (rank : β → Nat)
    (xs : List α) (g : Auto L R) :
    edgeParity rank (xs.map e.toFun) (autoBij e le re g).toBij =
      edgeParity (rank ∘ e.toFun) xs g.toBij := by
  have eq : (autoBij e le re g).toFun ∘ e.toFun = e.toFun ∘ g.toFun :=
    funext (autoBij_apply e le re g)
  rw [edgeParity, List.map_map, eq, ← List.map_map, inversions_map, inversions_map rank e.toFun xs]
  rfl

/-- One selected slot per left incidence, with its partner recoverable by L. -/
structure LeftPairs (L : α → α) where
  slot : α → Bool
  flip : ∀ x, slot (L x) = !slot x
  invol : ∀ x, L (L x) = x
  roots : List α
  distinct : roots.Nodup
  mem : ∀ x, x ∈ roots ↔ slot x = false

def pack (L : α → α) (xs : List α) : List α := xs.flatMap fun x => [x, L x]

namespace LeftPairs

variable {L : α → α}

private theorem pack_cons (x : α) (xs : List α) :
    pack L (x :: xs) = x :: L x :: pack L xs := rfl

private theorem mem_pack {x : α} {xs : List α} :
    x ∈ pack L xs ↔ ∃ y ∈ xs, x = y ∨ x = L y := by
  simp [pack]

variable (P : LeftPairs L)

theorem cover (x : α) : x ∈ pack L P.roots := by
  rw [mem_pack]
  cases h : P.slot x with
  | false => exact ⟨x, (P.mem x).mpr h, .inl rfl⟩
  | true =>
    exact ⟨L x, (P.mem _).mpr (by rw [P.flip, h]; rfl), .inr (P.invol x).symm⟩

theorem nodup : (pack L P.roots).Nodup := by
  have initial : ∀ x ∈ P.roots, P.slot x = false := fun _ h => (P.mem _).mp h
  have nd := P.distinct
  generalize P.roots = xs at initial nd ⊢
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    obtain ⟨hx, hc⟩ := List.forall_mem_cons.mp initial
    rw [pack_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ih hc tail⟩
    · rw [List.mem_cons, mem_pack]
      rintro (eq | ⟨y, hy, eq | eq⟩)
      · have := congrArg P.slot eq
        simp [P.flip, hx] at this
      · exact fresh (eq.symm ▸ hy)
      · have := congrArg P.slot eq
        simp [P.flip, hx, hc y hy] at this
    · rw [mem_pack]
      rintro ⟨y, hy, eq | eq⟩
      · have := congrArg P.slot eq
        simp [P.flip, hx, hc y hy] at this
      · have := congrArg L eq
        rw [P.invol, P.invol] at this
        exact fresh (this.symm ▸ hy)

private def root (x : α) : α := if P.slot x then L x else x

private theorem root_mate (x : α) : P.root (L x) = P.root x := by
  cases h : P.slot x <;> simp [root, P.flip, P.invol, h]

private theorem root_eq {x y : α} (e : P.root x = P.root y) :
    x = y ∨ x = L y := by
  cases hx : P.slot x <;> cases hy : P.slot y <;> simp [root, hx, hy] at e
  · exact .inl e
  · exact .inr e
  · exact .inr ((P.invol x).symm.trans (congrArg L e))
  · exact .inl ((P.invol x).symm.trans ((congrArg L e).trans (P.invol y)))

/-- An adapted rank places the two slots consecutively, false first. -/
private def adjacent (r : α → Nat) (x : α) : Nat := 2 * r (P.root x) + (P.slot x).toNat

private theorem adjacent_inj {r : α → Nat} (hr : Function.Injective r) :
    Function.Injective (P.adjacent r) := by
  intro x y h
  unfold adjacent at h
  have e : P.root x = P.root y := by
    apply hr
    cases hx : P.slot x <;> cases hy : P.slot y <;> simp [hx, hy] at h <;> omega
  rcases P.root_eq e with eq | rfl
  · exact eq
  · rw [P.flip, P.root_mate] at h
    cases hy : P.slot y <;> simp [hy] at h

private theorem no_cross {r : α → Nat} (hr : Function.Injective r)
    {z : α} {xs : List α} (out : z ∉ pack L xs) :
    xorList ((pack L xs).map fun y => decide (P.adjacent r y < P.adjacent r z)) = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [pack_cons, List.mem_cons, List.mem_cons] at out
    have ne : r (P.root z) ≠ r (P.root x) := by
      intro h
      exact out ((P.root_eq (hr h)).imp_right Or.inl)
    have same : P.adjacent r x < P.adjacent r z ↔ P.adjacent r (L x) < P.adjacent r z := by
      unfold adjacent
      rw [P.root_mate, P.flip]
      cases P.slot x <;> cases P.slot z <;> simp only [Bool.not_true, Bool.not_false,
        Bool.toNat_false, Bool.toNat_true] <;> omega
    rw [pack_cons, List.map_cons, List.map_cons, xorList, xorList, ih (fun h => out (.inr (.inr h)))]
    simp [same]

private theorem inv_pack {r : α → Nat} (hr : Function.Injective r)
    {xs : List α} (nd : (pack L xs).Nodup) :
    inversions (P.adjacent r) (pack L xs) = xorList (xs.map P.slot) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [pack_cons, List.nodup_cons, List.mem_cons, List.nodup_cons] at nd
    have within : decide (P.adjacent r (L x) < P.adjacent r x) = P.slot x := by
      unfold adjacent
      rw [P.root_mate, P.flip]
      cases P.slot x <;> simp
    rw [pack_cons, inversions, List.map_cons, xorList, within,
      P.no_cross hr (fun h => nd.1 (.inr h)), inversions, P.no_cross hr nd.2.1, ih nd.2.2]
    simp [xorList]

/-- Reversals inside pairs are exactly the parity of the entire permutation. -/
theorem parity {r : α → Nat} (hr : Function.Injective r) (g : Bij α α)
    (commute : ∀ x, g (L x) = L (g x)) :
    edgeParity r (pack L P.roots) g = xorList (P.roots.map (P.slot ∘ g.toFun)) := by
  have img : (pack L P.roots).map g.toFun = pack L (P.roots.map g.toFun) := by
    simp [pack, List.map_flatMap, List.flatMap_map, commute]
  have nd := (map_all P.nodup P.cover g).nodup_iff.mpr P.nodup
  rw [img] at nd
  have zero : xorList (P.roots.map P.slot) = false :=
    xor_zero fun x hx => (P.mem x).mp hx
  rw [edgeParity_rank hr (P.adjacent_inj hr) P.nodup P.cover, edgeParity, img,
    P.inv_pack hr nd, P.inv_pack hr P.nodup, zero, Bool.xor_false, List.map_map]

end LeftPairs

/-! ## The inversion character on the family -/

private def rows (f : Fin d → List α) := (List.finRange d).flatMap f

private theorem rows_mem {f : Fin d → List α} {x : α} : x ∈ rows f ↔ ∃ i, x ∈ f i := by
  simp [rows, List.mem_finRange]

private theorem rows_nodup (f : Fin d → List α) (nd : ∀ i, (f i).Nodup)
    (key : α → Fin d) (proj : ∀ i x, x ∈ f i → key x = i) : (rows f).Nodup := by
  rw [rows, List.Nodup, List.pairwise_flatMap]
  refine ⟨fun i _ => nd i, (List.nodup_finRange d).imp ?_⟩
  intro i j ne x hx y hy eq
  subst y
  exact ne ((proj i x hx).symm.trans (proj j x hy))

private theorem xor_append (xs ys : List Bool) :
    xorList (xs ++ ys) = (xorList xs ^^ xorList ys) := by
  induction xs with
  | nil => simp [xorList]
  | cons x xs ih => rw [List.cons_append, xorList, ih, xorList, Bool.xor_assoc]

private theorem xor_rows (f : Fin d → List α) (b : α → Bool) :
    xorList ((rows f).map b) = xorFin fun i => xorList ((f i).map b) := by
  have eq (xs : List (Fin d)) :
      xorList ((xs.flatMap f).map b) = xorList (xs.map (fun i => xorList ((f i).map b))) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons, List.map_append, xor_append, ih, List.map_cons, xorList]
  rw [rows, eq, List.finRange, List.map_ofFn]
  rfl

private def copyRoots (k m : Nat) : List (CopyEdge k m) :=
  rows fun j => List.ofFn fun i => (j, i, false)

omit [NeZero k] in
private theorem copyRoots_mem (x : CopyEdge k m) :
    x ∈ copyRoots k m ↔ x.2.2 = false := by
  obtain ⟨j, i, b⟩ := x
  simp [copyRoots, rows_mem, List.mem_ofFn, eq_comm]

private theorem copyRoots_nodup (k m : Nat) : (copyRoots k m).Nodup := by
  unfold copyRoots
  apply rows_nodup (key := Prod.fst)
  · intro j
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i l hi hl h
    simp [Fin.ext_iff, Nat.ne_of_lt h]
  · intro j x hx
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hx
    rfl

/-- All the false slots in size, copy and pair order. -/
def familyRoots (μ : Fin d → Nat) : List (Edge μ) :=
  rows fun i => (copyRoots (i.val + 1) (μ i)).map (Sigma.mk i)

def familyPairs (μ : Fin d → Nat) : LeftPairs (familyL (μ := μ)) where
  slot x := x.2.2.2
  flip _ := rfl
  invol x := by simp [familyL, copyL, left]
  roots := familyRoots μ
  distinct := by
    unfold familyRoots
    apply rows_nodup (key := Sigma.fst)
    · intro i
      rw [List.Nodup, List.pairwise_map]
      exact (copyRoots_nodup _ _).imp (fun ne eq => ne (unpack eq))
    · intro i x hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      rfl
  mem x := by
    obtain ⟨i, x⟩ := x
    rw [familyRoots, rows_mem]
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨y, hy, e⟩ := List.mem_map.mp hj
      cases e
      exact (copyRoots_mem _).mp hy
    · intro h
      exact ⟨i, List.mem_map.mpr ⟨x, (copyRoots_mem _).mpr h, rfl⟩⟩

theorem family_reversals (g : Family μ) :
    xorList ((familyRoots μ).map ((familyPairs μ).slot ∘ g.toFun)) = familyNegative g := by
  rw [familyRoots, xor_rows, familyNegative]
  apply congrArg xorFin
  funext i
  rw [List.map_map, copyRoots, xor_rows, copiesNegative]
  apply congrArg xorFin
  funext j
  rw [List.map_ofFn, cycleNegative]
  apply congrArg xorFin
  funext x
  change (g ⟨i, j, x, false⟩).2.2.2 = _
  rw [family_apply]
  rfl

theorem family_parity {rank : Edge μ → Nat} (hr : Function.Injective rank)
    {xs : List (Edge μ)} (nd : xs.Nodup) (all : ∀ x, x ∈ xs) (g : Family μ) :
    edgeParity rank xs g.toBij = familyNegative g := by
  let P := familyPairs μ
  have perm := (List.perm_ext_iff_of_nodup nd P.nodup).mpr
    (fun x => iff_of_true (all x) (P.cover x))
  rw [edgeParity_perm hr perm, P.parity hr g.toBij g.mapL]
  exact family_reversals g

section Relabelling

variable {L R : α → α} {L' R' : β → β}

/-- The product of left reversals with any one orientation chosen per pair. -/
def LeftPairs.negative (P : LeftPairs L) (g : Bij α α) : Bool :=
  xorList (P.roots.map (P.slot ∘ g.toFun))

/-- All false slots in the standard paired boundary, including the empty one. -/
def portPairs (n : Nat) : LeftPairs (left (k := n)) where
  slot := Prod.snd
  flip _ := rfl
  invol x := by simp [left]
  roots := List.ofFn fun i => (i, false)
  distinct := by
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj lt
    simp [Fin.ext_iff, Nat.ne_of_lt lt]
  mem x := by
    obtain ⟨i, b⟩ := x
    simp [List.mem_ofFn, eq_comm]

theorem port_negative {n : Nat} (g : Bij (Port n) (Port n)) :
    (portPairs n).negative g = xorFin fun i => (g (i, false)).2 := by
  simp [LeftPairs.negative, portPairs, List.map_ofFn, xorFin, Function.comp_def]

theorem cycle_parity {rank : Port k → Nat} (hr : Function.Injective rank)
    {xs : List (Port k)} (nd : xs.Nodup) (all : ∀ x, x ∈ xs) (g : Cycle k) :
    edgeParity rank xs g.toBij = cycleNegative g := by
  let P := portPairs k
  have perm := (List.perm_ext_iff_of_nodup nd P.nodup).mpr
    (fun x => iff_of_true (all x) (P.cover x))
  rw [edgeParity_perm hr perm, P.parity hr g.toBij g.mapL]
  exact port_negative _

private theorem exists_rank (P : LeftPairs L) : ∃ r : α → Nat, Function.Injective r := by
  classical
  let xs := pack L P.roots
  have bound (x : α) : xs.idxOf x < xs.length := List.idxOf_lt_length_of_mem (P.cover x)
  refine ⟨fun x => xs.idxOf x, ?_⟩
  intro x y h
  have hx := List.getElem_idxOf (bound x)
  have hy := List.getElem_idxOf (bound y)
  have eq : (⟨xs.idxOf x, bound x⟩ : Fin xs.length) = ⟨xs.idxOf y, bound y⟩ := Fin.ext h
  exact hx.symm.trans ((congrArg xs.get eq).trans hy)

theorem LeftPairs.negative_mul (P : LeftPairs L) (g h : Bij α α)
    (lg : ∀ x, g (L x) = L (g x)) (lh : ∀ x, h (L x) = L (h x)) :
    P.negative (g.trans h) = (P.negative g ^^ P.negative h) := by
  obtain ⟨r, hr⟩ := exists_rank P
  have comp (x) : (g.trans h) (L x) = L ((g.trans h) x) := by
    change h (g (L x)) = L (h (g x))
    rw [lg, lh]
  unfold LeftPairs.negative
  rw [← P.parity hr _ comp, ← P.parity hr _ lg, ← P.parity hr _ lh,
    edgeParity_mul hr P.nodup P.cover]

theorem LeftPairs.negative_transport (P : LeftPairs L) (Q : LeftPairs L')
    (e : Bij α β) (le : ∀ x, e (L x) = L' (e x)) (re : ∀ x, e (R x) = R' (e x))
    (g : Auto L R) : Q.negative (autoBij e le re g).toBij = P.negative g.toBij := by
  obtain ⟨r, hr⟩ := exists_rank Q
  have hcomp : Function.Injective (r ∘ e.toFun) := fun _ _ h => e.inj (hr h)
  have nd : ((pack L P.roots).map e.toFun).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact P.nodup.imp (fun ne eq => ne (e.inj eq))
  have p := (List.perm_ext_iff_of_nodup Q.nodup nd).mpr (fun y =>
    iff_of_true (Q.cover y) (List.mem_map.mpr ⟨_, P.cover (e.inv y), e.right y⟩))
  unfold LeftPairs.negative
  rw [← Q.parity hr _ (autoBij e le re g).mapL, edgeParity_perm hr p, edgeParity_transport,
    P.parity hcomp _ g.mapL]

/-- Pull the exact odd-fixer test back to any isomorphic system, with arbitrary
choices of the positive slots in that system. -/
theorem transported_odd_iff (P : LeftPairs L) (e : Bij α (Edge μ))
    (le : ∀ x, e (L x) = familyL (e x)) (re : ∀ x, e (R x) = familyR (e x)) :
    (∃ g : Auto L R, P.negative g.toBij = true) ↔
      ∃ i : Fin d, 0 < μ i ∧ (i.val + 1) % 2 = 1 := by
  have eq (g : Auto L R) : familyNegative (autoBij e le re g) = P.negative g.toBij :=
    (family_reversals _).symm.trans (P.negative_transport (familyPairs μ) e le re g)
  rw [← family_odd_iff]
  constructor
  · rintro ⟨g, h⟩
    exact ⟨_, (eq g).trans h⟩
  · rintro ⟨g, h⟩
    refine ⟨(autoBij e le re).inv g, ?_⟩
    rw [← eq, Bij.right, h]

end Relabelling

/-! ## Component labels and their multiset of lengths -/

abbrev Component (μ : Fin d → Nat) := (i : Fin d) × Fin (μ i)

def component (x : Edge μ) : Component μ := ⟨x.1, x.2.1⟩

def components (μ : Fin d → Nat) : List (Component μ) :=
  rows fun i => (List.finRange (μ i)).map (Sigma.mk i)

theorem components_nodup (μ : Fin d → Nat) : (components μ).Nodup := by
  unfold components
  apply rows_nodup (key := Sigma.fst)
  · intro i
    rw [List.Nodup, List.pairwise_map]
    apply (List.nodup_finRange (μ i)).imp
    intro x y ne eq
    exact ne (eq_of_heq (Sigma.mk.inj eq).2)
  · intro i x hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    rfl

theorem components_mem (c : Component μ) : c ∈ components μ :=
  rows_mem.mpr ⟨c.1, List.mem_map.mpr ⟨c.2, List.mem_finRange _, rfl⟩⟩

theorem family_reachable_iff (x y : Edge μ) :
    (∀ U : Edge μ → Prop, (∀ z, U z → U (familyL z) ∧ U (familyR z)) → U x → U y) ↔
      component x = component y := by
  constructor
  · intro h
    exact h (fun z => component x = component z) (fun _ hz => ⟨hz, hz⟩) rfl
  · obtain ⟨i, j, p⟩ := x
    obtain ⟨a, b, q⟩ := y
    intro eq U closed hx
    change (⟨i, j⟩ : Component μ) = ⟨a, b⟩ at eq
    cases eq
    let g := motion p
    have start : U ⟨i, j, g (base _)⟩ := by
      rw [show g (base _) = p from move_base _]
      exact hx
    have reach : ∀ t, U ⟨i, j, g t⟩ := by
      refine connected (P := fun t => U ⟨i, j, g t⟩) start ?_ ?_
      · intro t h
        rw [g.mapL]
        exact (closed _ h).1
      · intro t h
        rw [g.mapR]
        exact (closed _ h).2
    have h := reach (g.inv q)
    rwa [g.right] at h

private theorem replicate_count (parts sizes : List Nat) (k : Nat) :
    (sizes.flatMap fun i => List.replicate (parts.count i) i).count k =
      sizes.count k * parts.count k := by
  induction sizes with
  | nil => simp
  | cons i sizes ih =>
    rw [List.flatMap_cons, List.count_append, List.count_replicate, List.count_cons, ih,
      Nat.add_mul]
    by_cases h : i = k <;> simp [h, Nat.add_comm]

/-- Every part occurs with the prescribed multiplicity, in arbitrary input order. -/
theorem components_perm {parts : List Nat} (bounds : ∀ k ∈ parts, 0 < k ∧ k ≤ d) :
    ((components (multiplicity d parts)).map (fun c => c.1.val + 1)).Perm parts := by
  let sizes := (List.finRange d).map fun i => i.val + 1
  have nd : sizes.Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (List.nodup_finRange d).imp (fun ne eq => ne (Fin.ext (Nat.succ.inj eq)))
  have eq : (components (multiplicity d parts)).map (fun c => c.1.val + 1) =
      sizes.flatMap (fun i => List.replicate (parts.count i) i) := by
    unfold components rows sizes
    rw [List.map_flatMap, List.flatMap_map]
    apply congrArg (fun f => (List.finRange d).flatMap f)
    funext i
    rw [List.map_map]
    change ((List.finRange (parts.count (i.val + 1))).map fun _ => i.val + 1) = _
    rw [List.map_const', List.length_finRange]
  rw [eq, List.perm_iff_count]
  intro k
  rw [replicate_count, nd.count]
  by_cases hk : k ∈ parts
  · obtain ⟨pos, le⟩ := bounds k hk
    have hm : k ∈ sizes :=
      List.mem_map.mpr ⟨⟨k - 1, by omega⟩, List.mem_finRange _, Nat.sub_add_cancel pos⟩
    simp [hm]
  · simp [List.count_eq_zero.mpr hk]

/-! ## Small kernel regressions -/

/-- A double edge permits a negative exchange. At half-length two it is
essential to keep the two colours distinct. -/
theorem short_cycles :
    cycleNegative (motion ((0, true) : Port 1)) = true ∧
    cycleNegative (motion ((1, true) : Port 2)) = false ∧
    cycleNegative (motion ((1, false) : Port 3)) = false ∧
    cycleNegative (motion ((1, true) : Port 3)) = true ∧
    right ((0, true) : Port 2) ≠ left ((0, true) : Port 2) := by
  decide +kernel

/-- Two odd copies allow a negative action on just one copy. Reversing both
is positive. The connected case at ten has a positive reflection. -/
theorem twenty_port_examples :
    copiesNegative (assemble (fun i : Fin 2 => motion ((0, i == 0) : Port 5))
      (Bij.refl _)) = true ∧
    copiesNegative (assemble (fun _ : Fin 2 => motion ((0, true) : Port 5))
      (Bij.refl _)) = false ∧
    cycleNegative (motion ((7, true) : Port 10)) = false := by
  decide +kernel

/-- Swapping just one left pair fails to commute
with the right matching on a four-edge cycle. -/
theorem reject_broken_matching :
    let bad := fun x : Port 2 => if x.1 = 0 then left x else x
    bad (right (base 2)) ≠ right (bad (base 2)) := by
  decide +kernel

end Canon.CycleSymmetry
