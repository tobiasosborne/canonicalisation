import Canon.LineAction

/-!
# Loop transport in a twisted action groupoid algebra

The centre has one coordinate for each unobstructed conjugacy class of
loops. The same calculation works on the difference of two composition
tables with a common ambient associator.
-/

namespace Canon.Inertia

open Composition Chain Skeleton Lean.Grind LineCheck

variable {G X P R : Type} {K : Group G} {A : RightAction K X}

structure Loop (A : RightAction K X) where
  src : X
  deg : G
  fixed : A.act src deg = src

@[ext] theorem Loop.ext {p q : Loop A} (x : p.src = q.src) (g : p.deg = q.deg) : p = q := by
  cases p; cases q; cases x; cases g; rfl

theorem all_moves (K : Group G) : IsSubgroup K (fun _ => True) :=
  ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩

private theorem left_cancel {x y g : G} (h : K.mul g x = K.mul g y) : x = y := by
  have eq := congrArg (K.mul (K.inv g)) h
  rwa [← K.mul_assoc, ← K.mul_assoc, K.inv_mul, K.one_mul, K.one_mul] at eq

/-- The arrow label satisfies h·(h⁻¹gh) = g·h in application order. -/
theorem square (K : Group G) (g h : G) : K.mul h (normalise K h g h) = K.mul g h := by
  rw [normalise, ← K.mul_assoc, ← K.mul_assoc, K.mul_inv, K.one_mul]

def slide (p : Loop A) (h : G) : Loop A where
  src := A.act p.src h
  deg := normalise K h p.deg h
  fixed := by rw [A.act_mul, square, ← A.act_mul, p.fixed]

theorem slide_one (p : Loop A) : slide p K.one = p := by
  refine Loop.ext (A.act_one p.src) ?_
  apply left_cancel (g := K.one)
  change K.mul _ (normalise _ _ _ _) = _
  rw [square, K.one_mul, K.mul_one]

theorem slide_mul (p : Loop A) (h k : G) : slide (slide p h) k = slide p (K.mul h k) := by
  refine Loop.ext (A.act_mul p.src h k) ?_
  apply left_cancel (g := K.mul h k)
  change K.mul _ (normalise _ _ (normalise _ _ _ _) _) = K.mul _ (normalise _ _ _ _)
  rw [square, K.mul_assoc, square, ← K.mul_assoc, square, K.mul_assoc]

def action (A : RightAction K X) : RightAction K (Loop A) where
  act := slide
  act_one := slide_one
  act_mul := slide_mul

theorem stabilises (p : Loop A) (h : G) : slide p h = p ↔
    A.act p.src h = p.src ∧ K.mul p.deg h = K.mul h p.deg := by
  constructor
  · intro eq
    have d : normalise K h p.deg h = p.deg := congrArg Loop.deg eq
    exact ⟨congrArg Loop.src eq, (square K p.deg h).symm.trans (congrArg (K.mul h) d)⟩
  · rintro ⟨src, comm⟩
    exact Loop.ext src (left_cancel (g := h) ((square K p.deg h).trans comm))

variable [IntModule P] {a b : X → G → G → P}

/-- Difference of the two ways of multiplying to obtain the same arrow. -/
def shift (a : X → G → G → P) (p : Loop A) (h : G) : P :=
  a p.src p.deg h - a p.src h (slide p h).deg

theorem shift_mul (closed : Closed A (fun _ => True) a) (p : Loop A) (h k : G) :
    shift a p (K.mul h k) = shift a p h + shift a (slide p h) k := by
  have f := closed p.src p.deg h k trivial trivial trivial
  have g := closed p.src h (slide p h).deg k trivial trivial trivial
  have l := closed p.src h k (slide (slide p h) k).deg trivial trivial trivial
  rw [p.fixed] at f
  rw [show K.mul h (slide p h).deg = K.mul p.deg h from square K _ _] at g
  rw [show K.mul k (slide (slide p h) k).deg = K.mul (slide p h).deg k from square K _ _] at l
  simp only [shift, ← slide_mul, show (slide p h).src = A.act p.src h from rfl]
  grind

/-- The phase on the conjugation action is a genuine cocycle. -/
def cocycle (closed : Closed A (fun _ => True) a) (unit : Normalised K a) :
    Cocycle (action A) (fun _ => True) P where
  phase := shift a
  unit p := by rw [shift, slide_one, (unit _ _).1, (unit _ _).2]; grind
  mul p h k _ _ := shift_mul closed p h k

/-- A common twist cancels from the difference, even when neither
composition table by itself gives an associative ordinary algebra. -/
theorem relative {ω : G → G → G → P}
    (l : Pointed.Coherent A ω a) (r : Pointed.Coherent A ω b) :
    Closed A (fun _ => True) (fun x g h => b x g h - a x g h) := by
  apply closed_difference (ω := ω)
  · intro x g h k _ _ _
    have c := l x g h k
    unfold Pointed.d₂ at c
    grind
  · intro x g h k _ _ _
    have c := r x g h k
    unfold Pointed.d₂ at c
    grind

theorem relative_unit (l : Normalised K a) (r : Normalised K b) :
    Normalised K (fun x g h => b x g h - a x g h) := by
  intro x g
  simp only [(l x g).1, (l x g).2, (r x g).1, (r x g).2]
  grind

theorem regauge (a : X → G → G → P) (u : X → G → P) (p : Loop A) (h : G) :
    shift (fun x g k => a x g k + Pointed.d₁ A u x g k) p h =
      shift a p h + u p.src p.deg - u (slide p h).src (slide p h).deg := by
  simp only [shift, Pointed.d₁]
  rw [p.fixed, show K.mul h (slide p h).deg = K.mul p.deg h from square K _ _]
  change _ = _ - u (A.act p.src h) _
  grind

theorem obstruction (closed : Closed A (fun _ => True) a) (unit : Normalised K a)
    (p : Loop A) : (cocycle closed unit).Obstructed p ↔
      ∃ h, A.act p.src h = p.src ∧ K.mul p.deg h = K.mul h p.deg ∧
        a p.src p.deg h ≠ a p.src h p.deg := by
  constructor
  · rintro ⟨h, ⟨_,eq⟩, ne⟩
    change slide p h = p at eq
    change shift a p h ≠ 0 at ne
    rw [shift,eq] at ne
    exact ⟨h, ((stabilises p h).mp eq).1, ((stabilises p h).mp eq).2, by grind⟩
  · rintro ⟨h, eq, commute, ne⟩
    have stay := (stabilises p h).mpr ⟨eq,commute⟩
    refine ⟨h, ⟨trivial,stay⟩, ?_⟩
    change shift a p h ≠ 0
    rw [shift,stay]
    grind

variable {n : Nat} {b₀ : CycleSymmetry.Bij (Fin n) (Loop A)}
  {E : Array (Edge n P)} {t : Forest n P}

/-- A replayed conflict in an exact loop table always compresses to a
commuting pair at the queried object. The statement includes the converse. -/
theorem verified_obstruction [DecidableEq P]
    (closed : Closed A (fun _ => True) a) (unit : Normalised K a)
    (table : (cocycle closed unit).Presents b₀ E) (ok : check E t) (i : Fin n) :
    normal t i = none ↔
      ∃ h, A.act (b₀ i).src h = (b₀ i).src ∧ K.mul (b₀ i).deg h = K.mul h (b₀ i).deg ∧
        a (b₀ i).src (b₀ i).deg h ≠ a (b₀ i).src h (b₀ i).deg := by
  rw [Cocycle.obstruction _ (all_moves K) table ok, obstruction]

section Central

variable [Field R] [DecidableEq X] (χ : Character P R)

/-- Compare the two products with the basis arrow (x,h), coefficient
by coefficient. The output (z,g·h) ranges over every arrow exactly once
as z and g vary. On the right the unique candidate second degree is h⁻¹gh. -/
def Central (A : RightAction K X) (a : X → G → G → P) (v : X × G → R) : Prop :=
  ∀ z g x h,
    (if A.act z g = x then χ.scale.act (a z g h) (v (z,g)) else 0) =
    (if z = x then χ.scale.act (a x h (normalise K h g h))
      (v (A.act x h, normalise K h g h)) else 0)

def Supported (A : RightAction K X) (v : X × G → R) : Prop :=
  ∀ x g, A.act x g ≠ x → v (x,g) = 0

def onLoops (v : X × G → R) (p : Loop A) : R := v (p.src,p.deg)

/-- Commuting with the object identities eliminates all nonloops. -/
theorem supported (unit : Normalised K a) {v : X × G → R} (h : Central χ A a v) :
    Supported A v := by
  intro x g ne
  have eq := h x g (A.act x g) K.one
  rwa [ite_eq_left rfl, ite_eq_right (Ne.symm ne), (unit x g).2, Scale.one] at eq

omit [DecidableEq X] in
theorem unrelated {z : X} {g : G} (ne : A.act z g ≠ z) (h : G) :
    A.act (A.act z h) (normalise K h g h) ≠ A.act z h := by
  intro eq
  have p : Arrow A (fun _ => True) z (A.act z h) h := ⟨trivial,rfl⟩
  exact ne (((normalise_iff (all_moves K) p p _).mp ⟨trivial,eq⟩).2)

theorem centre_iff (closed : Closed A (fun _ => True) a) (unit : Normalised K a)
    (v : X × G → R) :
    Central χ A a v ↔ Supported A v ∧
    (cocycle closed unit).Equivariant χ.scale (onLoops v) := by
  constructor
  · intro central
    refine ⟨supported χ unit central, fun p h _ => ?_⟩
    have eq := central p.src p.deg p.src h
    rw [ite_eq_left p.fixed, ite_eq_left rfl] at eq
    change v ((slide p h).src, (slide p h).deg) =
      χ.scale.act (a p.src p.deg h - a p.src h (slide p h).deg) (v (p.src,p.deg))
    apply χ.scale.cancel (p := a p.src h (slide p h).deg)
    rw [← χ.scale.add, show ∀ a b : P, a-b+b = a by intros; grind]
    exact eq.symm
  · rintro ⟨off, ok⟩ z g x h
    by_cases loop : A.act z g = z
    · by_cases src : z = x
      · subst x
        rw [ite_eq_left loop, ite_eq_left rfl]
        have eq := ok ⟨z,g,loop⟩ h trivial
        change v (A.act z h, normalise K h g h) =
          χ.scale.act (a z g h - a z h (normalise K h g h)) (v (z,g)) at eq
        rw [eq, ← χ.scale.add, show ∀ a b : P, a-b+b = a by intros; grind]
      · rw [loop, ite_eq_right src, ite_eq_right src]
    · rw [off z g loop, Scale.zero, ite_self]
      split
      next hzx =>
        subst x
        rw [off _ _ (unrelated loop h), Scale.zero]
      next => rfl

/-- The full table has one row per loop and group element, in that order. -/
def equations (a : X → G → G → P) (b : CycleSymmetry.Bij (Fin n) (Loop A))
    (elements : List G) : Array (Edge n P) :=
  ((List.finRange n).flatMap fun i =>
    elements.map fun h => Edge.mk i (b.inv (slide (b i) h)) (shift a (b i) h)).toArray

omit [DecidableEq X] in
theorem presents (closed : Closed A (fun _ => True) a) (unit : Normalised K a)
    (b : CycleSymmetry.Bij (Fin n) (Loop A)) (elements : List G) (all : ∀ h, h ∈ elements) :
    (cocycle closed unit).Presents b (equations a b elements) := by
  apply Cocycle.table
  · intro e he
    simp only [equations, List.mem_toArray, List.mem_flatMap, List.mem_map] at he
    obtain ⟨i, _, h, _, rfl⟩ := he
    exact ⟨h, ⟨trivial, (b.right _).symm⟩, rfl⟩
  · intro i g _
    refine ⟨⟨i,b.inv (slide (b i) g),shift a (b i) g⟩, ?_, rfl, b.right _, rfl⟩
    exact List.mem_toArray.mpr (List.mem_flatMap.mpr
      ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨g,all g,rfl⟩⟩)

/-- The exact pullback from the submitted graph to all coefficients of
the original algebra, including arrows between different objects. -/
theorem via_graph (closed : Closed A (fun _ => True) a) (unit : Normalised K a)
    (tab : (cocycle closed unit).Presents b₀ E) (v : X × G → R) :
    Central χ A a v ↔ Supported A v ∧
    Solutions χ.scale E (fun i => onLoops v (b₀ i)) := by
  rw [centre_iff _ closed unit, Cocycle.solutions_iff _ _ (all_moves K) tab]

def inflate (b : CycleSymmetry.Bij (Fin n) (Loop A)) (z : Fin n → R) (u : X × G) : R :=
  if h : A.act u.1 u.2 = u.1 then z (b.inv ⟨u.1,u.2,h⟩) else 0

theorem inflate_loop (b : CycleSymmetry.Bij (Fin n) (Loop A)) (z : Fin n → R) (i : Fin n) :
    onLoops (inflate b z) (b i) = z i := by
  simp only [onLoops, inflate, dite_eq_left (b i).fixed]
  exact congrArg z (b.left i)

theorem restore (b : CycleSymmetry.Bij (Fin n) (Loop A)) {v : X × G → R}
    (off : Supported A v) :
    inflate b (fun i => onLoops v (b i)) = v := by
  funext u
  unfold inflate
  split
  next h => simp only [b.right]; rfl
  next h => exact (off _ _ h).symm

theorem coordinates [DecidableEq P]
    (closed : Closed A (fun _ => True) a) (unit : Normalised K a)
    (tab : (cocycle closed unit).Presents b₀ E) (ok : check E t) :
    Quartic.Compact.Coordinates (Central χ A a)
      (fun r : {i // Live t i} => fun v => onLoops v (b₀ r.val)) := by
  intro q
  obtain ⟨f, sol, read, unique⟩ := LineCheck.coordinates χ ok q
  refine ⟨inflate b₀ f, (via_graph χ closed unit tab _).mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x g ne
    exact dite_eq_right ne
  · simpa only [inflate_loop] using sol
  · intro i
    exact (inflate_loop b₀ f i.val).trans (read i)
  · intro v hv reads
    obtain ⟨off, h⟩ := (via_graph χ closed unit tab v).mp hv
    have eq := unique (fun i => onLoops v (b₀ i)) h reads
    exact (restore b₀ off).symm.trans (congrArg (inflate b₀) eq)

theorem subspace (closed : Closed A (fun _ => True) a) (unit : Normalised K a)
    (tab : (cocycle closed unit).Presents b₀ E) :
    QuarticCheck.Subspace (Central χ A a) := by
  have eq := via_graph χ closed unit tab
  have lin := LineCheck.subspace χ E
  constructor
  · exact (eq _).mpr ⟨fun _ _ _ => rfl, lin.zero⟩
  · intro f g cf cg
    obtain ⟨of',hf⟩ := (eq f).mp cf
    obtain ⟨og,hg⟩ := (eq g).mp cg
    exact (eq _).mpr ⟨fun x d ne => by simp only [of' x d ne, og x d ne]; grind, lin.add hf hg⟩
  · intro s f cf
    obtain ⟨off,hf⟩ := (eq f).mp cf
    exact (eq _).mpr ⟨fun x d ne => by simp only [off x d ne]; grind, lin.smul s hf⟩

/-- Count *central vectors of the full algebra* by replaying the graph
on loops only. The dimension theorem requires a faithful phase character. -/
theorem centre_dim [DecidableEq P]
    (closed : Closed A (fun _ => True) a) (unit : Normalised K a)
    (tab : (cocycle closed unit).Presents b₀ E) (ok : check E t) :
    QuarticCheck.HasDim (Central χ A a) (roots t).length := by
  have size := QuarticCheck.Size.listed (P := Live t)
    ((List.nodup_finRange n).filter (fun i => decide (Live t i))) (fun _ => mem_roots)
  obtain ⟨xs, dis, all, len⟩ := QuarticCheck.Size.enumerate size
  change xs.length = (roots t).length at len
  rw [← len]
  exact (coordinates χ closed unit tab ok).dim (subspace χ closed unit tab)
    (fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩) dis all

end Central

/-! ## Exact rational examples with two signs -/

/-- The faithful sign character used for commuting and alternating slots. -/
def sign : Character (Fin 2) Rat where
  weight p := if p = 0 then 1 else -1
  one := rfl
  add := by decide +kernel
  faithful := by unfold Function.Injective; decide +kernel

namespace Klein

open Pointed.Klein Pointed.Klein.V
open CycleSymmetry (Bij)

abbrev base := Pointed.point group

def degree (i : Fin 4) := #[V.e,V.a,V.b,V.c][i.val]

def index : V → Fin 4
  | .e => 0
  | .a => 1
  | .b => 2
  | .c => 3

def labels : Bij (Fin 4) (Loop base) where
  toFun i := ⟨(), degree i, rfl⟩
  inv p := index p.deg
  left := by decide +kernel
  right p := by
    obtain ⟨⟨⟩,g,_⟩ := p
    cases g <;> rfl

def elements : List V := [V.e,V.a,V.b,V.c]
theorem all (g) : g ∈ elements := by cases g <;> decide +kernel

def product (p : Fin 2) : Unit → V → V → Fin 2 := fun _ => representative p

theorem closed (p : Fin 2) : Closed base (fun _ => True) (product p) := by
  intro _ g h k _ _ _
  exact (realised p ((show ∀ x : Fin 2, x+x = 0 by decide +kernel) p)).1.assoc g h k

theorem unit (p : Fin 2) : Normalised group (product p) := by
  intro _ g
  cases g <;> cases p <;> simp [product, representative, group]

def system (p : Fin 2) := equations (product p) labels elements

def certificate (p : Fin 2) : Forest 4 (Fin 2) := fun i =>
  ⟨i,0,0, if p = 0 ∨ i = 0 then none else some (if i = 1 then 6 else 4*i.val+1)⟩

set_option maxRecDepth 4096 in
theorem checked : ∀ p : Fin 2, check (system p) (certificate p) := by decide +kernel

theorem dimensions :
    QuarticCheck.HasDim (Central sign base (product 0)) 4 ∧
    QuarticCheck.HasDim (Central sign base (product 1)) 1 := by
  have dim (p : Fin 2) := centre_dim sign (closed p) (unit p)
    (presents (closed p) (unit p) labels elements all) (checked p)
  exact ⟨dim 0, dim 1⟩

end Klein
end Canon.Inertia
