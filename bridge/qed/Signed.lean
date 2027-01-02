import Partition
import Canon.Composition

/-!
# Cancellation by a sign character

A move may change the sign of the integrand. `Cancel` is the algebra, for any
finite set and any function into a module where `a = -a` forces `a = 0`.
`signs` is the Boolean check that ties it to the library's signed answers.

The integrand is again an arbitrary function `f`. That every listed move
multiplies it by the stated sign is a hypothesis of every theorem about it.
-/

set_option autoImplicit false

namespace Bridge
open Canon Canon.QEDGraph Canon.QEDChords
open Lean.Grind Lean.Grind.AddCommMonoid Lean.Grind.AddCommGroup Lean.Grind.IntModule

/-- The sign of a parity. An odd move has sign minus one. -/
def unit (odd : Bool) : Int := if odd then -1 else 1

section Sum
variable {M : Type} [IntModule M] {α β : Type}

/-- The sum of `f` over a list, with values in a module. -/
def sum (f : α → M) : List α → M
  | [] => 0
  | a::xs => f a + sum f xs

theorem sum_append (f : α → M) (xs ys : List α) : sum f (xs ++ ys) = sum f xs + sum f ys := by
  induction xs with
  | nil => rw [List.nil_append, sum, zero_add]
  | cons a xs ih => rw [List.cons_append, sum, ih, sum, add_assoc]

theorem sum_perm (f : α → M) {xs ys : List α} (p : xs.Perm ys) : sum f xs = sum f ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [sum, sum, ih]
  | swap => simp only [sum]; exact add_left_comm ..
  | trans _ _ h g => exact h.trans g

theorem sum_map (f : β → M) (g : α → β) (xs : List α) :
    sum f (xs.map g) = sum (fun a => f (g a)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons, sum, ih]

theorem sum_congr {f g : α → M} {xs : List α} (h : ∀ x ∈ xs, f x = g x) : sum f xs = sum g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [sum, sum, h a (by simp), ih fun x hx => h x (by simp [hx])]

theorem sum_zero {f : α → M} {xs : List α} (h : ∀ x ∈ xs, f x = 0) : sum f xs = 0 := by
  rw [sum_congr h]
  clear h
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [sum, ih, zero_add]

theorem sum_neg (f : α → M) (xs : List α) : sum (fun x => -f x) xs = -sum f xs := by
  induction xs with
  | nil => exact neg_zero.symm
  | cons a xs ih => rw [sum, sum, ih, neg_add]

theorem sum_flatMap (f : α → M) (g : β → List α) (xs : List β) :
    sum f (xs.flatMap g) = sum (fun b => sum f (g b)) xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => rw [List.flatMap_cons, sum_append, ih, sum]

theorem sum_smul (c : α → Int) (a : M) (xs : List α) :
    sum (fun x => c x • a) xs = (xs.map c).sum • a := by
  induction xs with
  | nil => exact (zero_zsmul a).symm
  | cons x xs ih => rw [sum, ih, List.map_cons, List.sum_cons, add_zsmul]

theorem unit_smul (b : Bool) (a : M) : unit b • a = if b then -a else a := by
  cases b
  · exact one_zsmul a
  · exact (neg_zsmul 1 a).trans (congrArg _ (one_zsmul a))

theorem unit_smul_twice (b : Bool) (a : M) : unit b • (unit b • a) = a := by
  cases b
  · rw [unit, ite_eq_right (by decide), one_zsmul, one_zsmul]
  · rw [unit_smul, unit_smul]
    exact neg_neg a

end Sum

/-! ## The algebra -/

namespace Cancel
open Composition

variable {M : Type} [IntModule M] {X : Type}

/-- One odd move of a finite set onto itself cancels the sum. No group is
needed, and nothing has to be known about the fixed points of the move. -/
theorem total (half : ∀ a : M, a = -a → a = 0) (f : X → M) (xs : List X) (m : X → X)
    (onto : (xs.map m).Perm xs) (odd : ∀ x ∈ xs, f (m x) = -f x) : sum f xs = 0 :=
  half _ (by rw [← sum_neg, ← sum_congr odd, ← sum_map f m, sum_perm f onto])

/-- An object fixed by an odd move has value zero. -/
theorem fixed (half : ∀ a : M, a = -a → a = 0) {f : X → M} {x : X} {m : X → X}
    (fix : m x = x) (odd : f (m x) = -f x) : f x = 0 :=
  half _ (by rw [← odd, fix])

/-- A group element permutes every finite set that the group preserves. -/
theorem onto {G : Type} {K : Group G} (A : RightAction K X) {xs : List X} (distinct : xs.Nodup)
    (closed : ∀ x ∈ xs, ∀ g, A.act x g ∈ xs) (g : G) : (xs.map (A.act · g)).Perm xs := by
  have back (x : X) : A.act (A.act x g) (K.inv g) = x := by rw [A.act_mul, K.mul_inv, A.act_one]
  refine (List.perm_ext_iff_of_nodup ?_ distinct).mpr fun y => ⟨fun h => ?_, fun h => ?_⟩
  · exact List.pairwise_map.mpr (distinct.imp fun {x y} ne e => ne (by rw [← back x, e, back]))
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact closed x hx g
  · exact List.mem_map.mpr ⟨_, closed y h (K.inv g), by rw [A.act_mul, K.inv_mul, A.act_one]⟩

variable {G : Type} {K : Group G} (A : RightAction K X) (χ : G → Bool)
  (mul : ∀ g h, χ (K.mul g h) = (χ g ^^ χ h))
include mul

/-- The sign of a transport from `x` is a function of its target exactly when
the character is trivial on the stabiliser of `x`. -/
theorem defined_iff (x : X) :
    (∀ g h, A.act x g = A.act x h → χ g = χ h) ↔ ∀ k, A.act x k = x → χ k = false := by
  have one : χ K.one = false := by rw [← K.one_mul K.one, mul, Bool.xor_self]
  constructor
  · intro h k fix
    rw [← one]
    exact h _ _ (fix.trans (A.act_one x).symm)
  · intro h g k same
    have fix : A.act x (K.mul g (K.inv k)) = x := by
      rw [← A.act_mul, same, A.act_mul, K.mul_inv, A.act_one]
    have e := h _ fix
    have i : χ (K.inv k) = χ k := by
      have := mul k (K.inv k)
      rw [K.mul_inv, one] at this
      revert this
      cases χ k <;> cases χ (K.inv k) <;> decide
    rw [mul, i] at e
    revert e
    cases χ g <;> cases χ k <;> decide

variable (half : ∀ a : M, a = -a → a = 0) (f : X → M)
  (equivariant : ∀ x g, f (A.act x g) = unit (χ g) • f x)

omit mul in
include half equivariant in
/-- A symmetry of `x` with sign minus one forces the value at `x` to vanish. -/
theorem forced {x : X} {k : G} (fix : A.act x k = x) (odd : χ k = true) : f x = 0 :=
  fixed half (m := (A.act · k)) fix (by rw [equivariant, odd, unit_smul]; rfl)

omit mul in
include equivariant in
/-- The sum over images of `x` is the sum of the signs of their transports,
times the value at `x`. Any choice `σ` of one sign for each image will do. -/
theorem orbit {x : X} {ys : List X} (σ : X → Bool)
    (signs : ∀ y ∈ ys, ∃ g, A.act x g = y ∧ χ g = σ y) :
    sum f ys = (ys.map fun y => unit (σ y)).sum • f x := by
  rw [← sum_smul]
  refine sum_congr fun y hy => ?_
  obtain ⟨g, rfl, e⟩ := signs y hy
  rw [equivariant, e]

omit mul in
include half equivariant in
/-- A nontrivial character makes the sum over any invariant finite set vanish. -/
theorem invariant {xs : List X} (distinct : xs.Nodup) (closed : ∀ x ∈ xs, ∀ g, A.act x g ∈ xs)
    {g : G} (odd : χ g = true) : sum f xs = 0 :=
  total half f xs (A.act · g) (onto A distinct closed g)
    fun x _ => by rw [equivariant, odd, unit_smul]; rfl

/-- So with a nontrivial character every signed weight that is defined is
zero. The sign `σ` of the images is then itself an equivariant function. -/
theorem weight {x : X} {ys : List X} (distinct : ys.Nodup)
    (images : ∀ y, y ∈ ys ↔ ∃ g, A.act x g = y) (σ : X → Bool)
    (signs : ∀ g, σ (A.act x g) = χ g) {g : G} (odd : χ g = true) :
    (ys.map fun y => unit (σ y)).sum = 0 := by
  have sums : sum (fun y => unit (σ y)) ys = (ys.map fun y => unit (σ y)).sum := by
    clear distinct images
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [sum, ih, List.map_cons, List.sum_cons]
  rw [← sums]
  refine total (fun a h => by omega) _ ys (A.act · g) (onto A distinct ?_ g) fun y hy => ?_
  · intro y hy h
    obtain ⟨k, rfl⟩ := (images y).mp hy
    exact (images _).mpr ⟨_, (A.act_mul x k h).symm⟩
  · obtain ⟨k, rfl⟩ := (images y).mp hy
    rw [A.act_mul, signs, signs, mul, odd]
    cases χ k <;> rfl

end Cancel

/-! ## The character of the all-plus frame -/

/-- The photons carry `xk, yl, -xk, -yl`. Whether the momentum has the factor
`y`, and whether it has a minus sign. -/
def momentum (j : Nat) : Bool × Bool := (j % 2 == 1, decide (2 ≤ j))

/-- The effect of a renaming on the variables. Photon `j` receives the momentum
of photon `names[j]`. That is the old state at `(±x,±y)` or `(±y,±x)`, and the
parity returned is that of the two signs together, hence the sign of `xy`. -/
def frameSign (names : List Nat) : Option Bool :=
  match names.map momentum with
  | [a,b,c,d] =>
    if a.1 != b.1 && c == (a.1, !a.2) && d == (b.1, !b.2) then some (a.2 ^^ b.2) else none
  | _ => none

/-- The coefficient of `xy` in the product of two momenta, with `k·l=1` and
`k·k=l·l=0`. -/
def beams (i j : Nat) : Int :=
  if i % 2 = j % 2 then 0 else unit (decide (2 ≤ i)) * unit (decide (2 ≤ j))

/-- The product of two polarisations `E,F,E,F`, with `E·F=1` and `E·E=F·F=0`.
Both are orthogonal to `k` and `l`. -/
def polarisations (i j : Nat) : Int := if i % 2 = j % 2 then 0 else 1

/-- The renaming keeps every product of the external vectors, up to the sign on `xy`. -/
def keeps (odd : Bool) (names : List Nat) : Bool :=
  let g := fun j => names.getD j j
  (List.range 4).all fun i => (List.range 4).all fun j =>
    beams (g i) (g j) == unit odd * beams i j && polarisations (g i) (g j) == polarisations i j

/-- All 24 renamings of four photons. -/
def renamings : List (List Nat) :=
  ((List.range 4).flatMap fun a => (List.range 4).flatMap fun b => (List.range 4).flatMap fun c =>
    (List.range 4).map fun d => [a,b,c,d]).filter fun l => decide l.Nodup

/-- The sign read from the variables is the one seen by the scalar products,
and a renaming has such a sign exactly when it preserves the frame. -/
theorem frame_products : renamings.length = 24 ∧ ∀ g ∈ renamings, ∀ odd,
    frameSign g = some odd ↔ keeps odd g = true := by decide +kernel

/-- A move with the sign by which it multiplies the integrand. -/
structure Turn where
  odd : Bool
  move : Move
  deriving DecidableEq, Repr

/-- First `a`, then `b`. -/
def Turn.mul (a b : Turn) : Turn :=
  ⟨a.odd ^^ b.odd, a.move.reverse ^^ b.move.reverse,
    a.move.names.map fun j => b.move.names.getD j j⟩

/-- Signs multiply along products of renamings of the frame, by the
definition of the frame and not by inspection of the integrand. -/
theorem frame_mul : ∀ g ∈ renamings, ∀ h ∈ renamings, ∀ a ∈ frameSign g, ∀ b ∈ frameSign h,
    frameSign (g.map fun j => h.getD j j) = some (a ^^ b) := by decide +kernel

/-! ## The library's signed answers -/

/-- A representative, all moves fixing it with their signs, and its numbers of
members carried to it with sign plus and minus. There is no weight when a
fixing move has sign minus one. -/
structure Signed where
  rep : Word
  fixers : List Turn
  weight : Option (Nat × Nat)

/-- The factor of the representative's value. -/
def Signed.factor (c : Signed) : Int :=
  match c.weight with
  | some (p, m) => p - m
  | none => 0

/-- A word, the move that carries it to a representative, and that word. -/
structure Arrow where
  word : Word
  turn : Turn
  rep : Word

/-- The listed moves are closed under products and their signs multiply. -/
def character (turns : List Turn) : Bool :=
  decide (turns.map Turn.move).Nodup && decide (⟨false,false,[0,1,2,3]⟩ ∈ turns) &&
  turns.all fun a => turns.all fun b => decide (a.mul b ∈ turns)

def framed (turns : List Turn) : Bool := turns.all fun t => frameSign t.move.names == some t.odd

/-- Products of moves act on every representative as the moves do in turn. -/
def lawful (P : Nat) (turns : List Turn) (cs : List Signed) : Bool :=
  cs.all fun c => turns.all fun a =>
    let w := a.move.act P c.rep
    turns.all fun b => decide (b.move.act P w = (a.mul b).move.act P c.rep)

/-- There is one arrow for each word, and it goes where it says. -/
def transported (P : Nat) (turns : List Turn) (words : List Word) (arrows : List Arrow) : Bool :=
  decide (arrows.map Arrow.word = words) &&
  arrows.all fun a => decide (a.turn ∈ turns) && decide (a.turn.move.act P a.word = a.rep)

/-- All fixing moves are listed with their signs. They are all even exactly
when the sign of a move to a given image does not depend on the move. -/
def stabilised (P : Nat) (turns : List Turn) (cs : List Signed) : Bool :=
  cs.all fun c =>
    let images := turns.map fun t => (t.move.act P c.rep, t.odd)
    decide (c.fixers.Perm (turns.filter fun t => t.move.act P c.rep = c.rep)) &&
    (!c.fixers.any Turn.odd) == images.all fun a => images.all fun b => a.1 != b.1 || a.2 == b.2

/-- The arrows into a representative start at its class and give its weight. -/
def weighed (P : Nat) (turns : List Turn) (arrows : List Arrow) (cs : List Signed) : Bool :=
  cs.all fun c =>
    let mine := arrows.filter fun a => a.rep = c.rep
    decide ((mine.map Arrow.word).Perm (orbit (acts P (turns.map Turn.move)) c.rep)) &&
    decide (c.weight = if c.fixers.any Turn.odd then none else
      some (mine.countP fun a => !a.turn.odd, mine.countP fun a => a.turn.odd))

def signs (P : Nat) (turns : List Turn) (words : List Word) (arrows : List Arrow)
    (reps : List Word) (cs : List Signed) : Bool :=
  character turns && framed turns && decide (cs.map Signed.rep = reps) && lawful P turns cs &&
  transported P turns words arrows && stabilised P turns cs && weighed P turns arrows cs

/-- The representatives whose value is needed. -/
def needed (cs : List Signed) : List Signed := cs.filter fun c => c.factor != 0

theorem count_units (xs : List Arrow) : (xs.map fun a => unit a.turn.odd).sum =
    ((xs.countP fun a => !a.turn.odd : Nat) : Int) - (xs.countP fun a => a.turn.odd : Nat) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons, List.countP_cons]
    cases a.turn.odd <;> simp [unit] <;> omega

theorem sum_needed {M : Type} [IntModule M] (f : Word → M) (cs : List Signed) :
    sum (fun c => c.factor • f c.rep) cs = sum (fun c => c.factor • f c.rep) (needed cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [sum, ih, needed, needed, List.filter_cons]
    by_cases z : c.factor = 0
    · simp [z, zero_zsmul, zero_add]
    · simp [z, sum]

section Signs
variable {n p : Nat} {rows : List QEDBatch.Row} {words : List Word} {turns : List Turn}
  {base : List (Class Word)} {arrows : List Arrow} {cs : List Signed}
  (a : Accepted n p rows words (turns.map Turn.move) base)
  (ok : signs (p+1) turns words arrows (base.map Class.rep) cs = true)
include ok

/-- The accepted signs are a character of the listed group, and the character
that the frame dictates. -/
theorem signs_character : (∀ a ∈ turns, ∀ b ∈ turns, a.mul b ∈ turns) ∧
    (∀ a ∈ turns, ∀ b ∈ turns, a.move = b.move → a.odd = b.odd) ∧
    ∀ t ∈ turns, frameSign t.move.names = some t.odd := by
  simp only [signs, character, framed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨nd, _⟩, mul⟩, fr⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := ok
  refine ⟨mul, fun a ha b hb e => ?_, fr⟩
  have := (fr a ha).symm.trans ((congrArg (frameSign ·.names) e).trans (fr b hb))
  exact Option.some.inj this

/-- The accepted stabilisers are complete, and they contain an odd move exactly
when two listed moves reach one image with different signs. -/
theorem signs_defined {c : Signed} (hc : c ∈ cs) :
    (∀ t, t ∈ c.fixers ↔ t ∈ turns ∧ t.move.act (p+1) c.rep = c.rep) ∧
    ((∀ t ∈ c.fixers, t.odd = false) ↔ ∀ t ∈ turns, ∀ u ∈ turns,
      t.move.act (p+1) c.rep = u.move.act (p+1) c.rep → t.odd = u.odd) := by
  simp only [signs, stabilised, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq] at ok
  obtain ⟨perm, e⟩ := ok.1.2 c hc
  refine ⟨fun t => by rw [perm.mem_iff]; simp, ?_⟩
  rw [Bool.eq_iff_iff] at e
  simpa [Decidable.imp_iff_not_or] using e

section Value
variable {M : Type} [IntModule M] (half : ∀ a : M, a = -a → a = 0)
include a half

/-- The sum over all words needs the integrand only where the signed weight is
not zero. Both ways of cancelling are used, an odd symmetry of a
representative and a class whose two signs occur equally often. -/
theorem signed_words (f : Word → M) (equivariant : ∀ x ∈ words, ∀ t ∈ turns,
      f (t.move.act (p+1) x) = unit t.odd • f x) :
    (∀ c ∈ cs, c.weight = none → f c.rep = 0) ∧
    (∀ c ∈ cs, sum f (orbit (acts (p+1) (turns.map Turn.move)) c.rep) = c.factor • f c.rep) ∧
    sum f words = sum (fun c => c.factor • f c.rep) (needed cs) := by
  have hok := ok
  simp only [signs, transported, weighed, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨_, reps⟩, _⟩, _, arrow⟩, _⟩, weigh⟩ := ok
  have here (c) (hc : c ∈ cs) : c.rep ∈ words := by
    obtain ⟨d, hd, e⟩ := List.mem_map.mp (reps ▸ List.mem_map_of_mem hc : c.rep ∈ base.map Class.rep)
    rw [← e]
    exact (a.partition.mem _).mpr ⟨d, hd, a.partition.here d hd⟩
  have forced (c) (hc : c ∈ cs) (none : c.weight = none) : f c.rep = 0 := by
    have w := (weigh c hc).2
    rw [none] at w
    have odd : c.fixers.any Turn.odd = true := by
      cases h : c.fixers.any Turn.odd
      · simp [h] at w
      · rfl
    obtain ⟨t, ht, o⟩ := List.any_eq_true.mp odd
    obtain ⟨mem, fix⟩ := ((signs_defined hok hc).1 t).mp ht
    exact Cancel.fixed half fix (by rw [equivariant _ (here c hc) t mem, o, unit_smul]; rfl)
  have each (c) (hc : c ∈ cs) :
      sum f (orbit (acts (p+1) (turns.map Turn.move)) c.rep) = c.factor • f c.rep := by
    obtain ⟨members, w⟩ := weigh c hc
    rw [← sum_perm f members, sum_map, sum_congr (g := fun b => unit b.turn.odd • f c.rep), sum_smul,
      count_units]
    · cases h : c.fixers.any Turn.odd
      · simp only [h, Bool.false_eq_true, ite_false] at w
        rw [Signed.factor, w]
      · rw [forced c hc (by simpa [h] using w), zsmul_zero, zsmul_zero]
    · intro b hb
      obtain ⟨hb, e⟩ := List.mem_filter.mp hb
      obtain ⟨mem, reach⟩ := arrow b hb
      have inside : b.word ∈ words := (a.partition.mem _).mpr (by
        obtain ⟨d, hd, q⟩ := List.mem_map.mp
          (reps ▸ List.mem_map_of_mem hc : c.rep ∈ base.map Class.rep)
        refine ⟨d, hd, ?_⟩
        rw [q]
        exact members.mem_iff.mp (List.mem_map_of_mem (List.mem_filter.mpr ⟨hb, e⟩)))
      rw [← _root_.of_decide_eq_true e, ← reach, equivariant _ inside _ mem, unit_smul_twice]
  refine ⟨forced, each, ?_⟩
  have flat : (cs.flatMap fun c => orbit (acts (p+1) (turns.map Turn.move)) c.rep) =
      base.flatMap fun c => orbit (acts (p+1) (turns.map Turn.move)) c.rep := by
    rw [← List.flatMap_map Signed.rep, reps, List.flatMap_map]
  rw [← sum_perm f a.partition.cover, ← flat, sum_flatMap, sum_congr each]
  exact sum_needed _ cs

/-- The same on the library's complete list of diagrams. -/
theorem signed_tables (f : Graph → M) (equivariant : ∀ x ∈ words, ∀ t ∈ turns,
      f (table (p+1) (t.move.act (p+1) x)) = unit t.odd • f (table (p+1) x)) :
    sum f (tables n p) = sum (fun c => c.factor • f (table (p+1) c.rep)) (needed cs) := by
  rw [← sum_perm f a.perm, sum_map]
  exact (signed_words a ok half (fun w => f (table (p+1) w)) equivariant).2.2

/-- If no representative is needed the sum is zero, whatever the values are.
The sign of the closed electron loop is a common factor and plays no part. -/
theorem signed_cancels (none : needed cs = []) (f : Graph → M)
    (equivariant : ∀ x ∈ words, ∀ t ∈ turns,
      f (table (p+1) (t.move.act (p+1) x)) = unit t.odd • f (table (p+1) x)) :
    sum f (tables n p) = 0 ∧
    sum (fun g => unit (classify g).negative • f g) (tables n p) = 0 := by
  have zero : sum f (tables n p) = 0 := by
    rw [signed_tables a ok half f equivariant, none]
    rfl
  refine ⟨zero, ?_⟩
  rw [sum_congr (g := fun g => -f g), sum_neg, zero, neg_zero]
  intro g hg
  have r := mem_tables.mp hg
  have neg : (classify g).negative = true := by
    rw [r.single.classification (by rw [r.labels_count]; omega)]
  rw [neg, unit_smul]
  rfl

end Value
end Signs

/-! ## The one-loop box, decided by the kernel -/

/-- The 16 moves of the all-plus frame with their signs. -/
def allPlus : List Turn := [false,true].flatMap fun r =>
  renamings.filterMap fun g => (frameSign g).map fun odd => ⟨odd, r, g⟩

/-- Four photons on one circle and no internal photon. The cyclic order `0123`
is fixed by the odd rotation of the names. The other four words cancel in pairs. -/
def box : List Arrow := [
  ⟨[0,1,2,3], ⟨false,false,[0,1,2,3]⟩, [0,1,2,3]⟩, ⟨[0,3,2,1], ⟨true,false,[0,3,2,1]⟩, [0,1,2,3]⟩,
  ⟨[0,1,3,2], ⟨false,false,[0,1,2,3]⟩, [0,1,3,2]⟩, ⟨[0,2,1,3], ⟨true,false,[1,2,3,0]⟩, [0,1,3,2]⟩,
  ⟨[0,2,3,1], ⟨false,true,[0,1,2,3]⟩, [0,1,3,2]⟩, ⟨[0,3,1,2], ⟨true,false,[0,3,2,1]⟩, [0,1,3,2]⟩]

def boxClasses (first second : Option (Nat × Nat)) : List Signed :=
  [([0,1,2,3], first), ([0,1,3,2], second)].map fun (r, w) =>
    ⟨r, allPlus.filter fun t => t.move.act 4 r = r, w⟩

theorem box_signs :
    let check := signs 4 allPlus (box.map Arrow.word) box [[0,1,2,3],[0,1,3,2]]
    allPlus.length = 16 ∧ check (boxClasses none (some (2,2))) = true ∧
    needed (boxClasses none (some (2,2))) = [] ∧
    check (boxClasses (some (1,1)) (some (2,2))) = false ∧
    check (boxClasses none (some (3,1))) = false := by decide +kernel

/-- The unsigned weight is wrong here. This function has the required signs, and
four times its value at the representative is not its sum. -/
theorem signs_needed :
    let f : Word → Int := fun w => if w = [0,1,3,2] ∨ w = [0,2,3,1] then 1 else
      if w = [0,2,1,3] ∨ w = [0,3,1,2] then -1 else 0
    (∀ x ∈ box.map Arrow.word, ∀ t ∈ allPlus, f (t.move.act 4 x) = unit t.odd * f x) ∧
    sum f (box.map Arrow.word) = 0 ∧ 4 * f [0,1,3,2] ≠ 0 := by decide +kernel

/-! ## Axioms -/

/-- info: 'Bridge.Cancel.defined_iff' does not depend on any axioms -/
#guard_msgs in #print axioms Cancel.defined_iff

/-- info: 'Bridge.Cancel.weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cancel.weight

/-- info: 'Bridge.Cancel.invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cancel.invariant

/-- info: 'Bridge.frame_products' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frame_products

/-- info: 'Bridge.signed_tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms signed_tables

/-- info: 'Bridge.signed_cancels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms signed_cancels

end Bridge
