import Canon.ScalarLine
import Canon.Quartic.Directory
import Canon.Quartic.CompactSquares
import Canon.Quartic.OrdinaryAtlas

/-!
# Curvature contractions in the coefficient quotient

A base object is a matching of the actual 4n slots. The fibre records a
rational coefficient and a split at every vertex. The local equations
combine coefficients and impose a three-term identity at a vertex.
-/

namespace Canon.Coefficients.Curvature

open Composition Chain Skeleton Lean.Grind
open Canon.QuarticCheck Canon.Quartic.Compact

variable {n : Nat}

abbrev Spin (n : Nat) := Fin n → Fin 3
abbrev Weighted (n : Nat) := Rat × Spin n

/-- The matching code multiplies as functions. Our arrows multiply in
application order, so the product on moves is reversed once here. -/
def group (n : Nat) : Group (Move n) where
  one := Move.one n
  mul g h := h.mul g
  inv := Move.inv
  mul_assoc _ _ _ := Move.ext fun _ => by simp
  one_mul _ := Move.ext fun _ => by simp
  mul_one _ := Move.ext fun _ => by simp
  inv_mul _ := Move.ext fun _ => by simp
  mul_inv _ := Move.ext fun _ => by simp

def action (n : Nat) : RightAction (group n) (Matching n) where
  act x g := Matching.act g x
  act_one := act_one
  act_mul x g h := (act_mul h g x).symm

theorem all_moves (n : Nat) : IsSubgroup (group n) (fun _ => True) :=
  ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩

def move (g : Move n) (r : Weighted n) : Weighted n := (flip (parity g) r.1, g.carry r.2)

abbrev fibres (n : Nat) : Fibres (action n) (fun _ => True) where
  fibre _ := Weighted n
  carry {_ _ g} _ := move g
  id _ _ r := by change move (Move.one n) r = r; simp [move, parity_one, Move.carry_one]
  comp {_ _ _ g h} _ _ _ r := by
    change move (h.mul g) r = move h (move g r)
    simp only [move, parity_mul, Canon.Quartic.Compact.flip_flip, Move.carry_mul]

inductive Local : List (Weighted n) → List (Weighted n) → Prop
  | zero (x : Spin n) : Local [(0, x)] []
  | add (x : Spin n) (a b : Rat) : Local [(a,x), (b,x)] [(a+b,x)]
  | cycle (v : Fin n) (x : Spin n) (r : Rat) (a b c : Fin 3)
      (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
      Local [(r, put x v a), (r, put x v b), (r, put x v c)] []

theorem turn_injective (g : Move n) (v : Fin n) : Function.Injective (g.turn v) := by
  have inv (a : Fin 3) : g.inv.turn (g.on v) (g.turn v a) = a := by
    rw [← Move.turn_mul, show g.inv.mul g = Move.one n from Move.ext fun _ => by simp,
      Move.turn_one]
  intro a b h
  rw [← inv a, h, inv]

theorem carry_put (g : Move n) (x : Spin n) (v : Fin n) (a : Fin 3) :
    g.carry (put x v a) = put (g.carry x) (g.on v) (g.turn v a) := by
  funext w
  rw [← g.on_on_inv w]
  generalize g.inv.on w = u
  by_cases h : u = v
  · subst u
    simp [Move.carry_on, put]
  · have ne : g.on u ≠ g.on v := fun e => h (g.on_inj e)
    simp [Move.carry_on, put, ne, h]

theorem moved (g : Move n) {a b : List (Weighted n)} (e : Local a b) :
    Local (a.map (move g)) (b.map (move g)) := by
  cases e with
  | zero x => simpa [move, flip_zero] using Local.zero (g.carry x)
  | add x a b =>
    simpa [move, flip_add] using Local.add (g.carry x) (flip (parity g) a) (flip (parity g) b)
  | cycle v x r a b c ab ac bc =>
    simp only [List.map_cons, List.map_nil, move, carry_put]
    have inj := turn_injective g v
    exact .cycle _ _ _ _ _ _ (fun h => ab (inj h)) (fun h => ac (inj h)) (fun h => bc (inj h))

def equations (n : Nat) : Equations (fibres n) where
  atObj _ := ⟨Local⟩
  equivariant {_ _ g} _ _ _ h := moved g h

def value (f : Spin n → Rat) (u : Weighted n) := u.1 * f u.2

/-- Linear readouts of the general coefficient quotient at one matching. -/
def Admissible (M : Matching n) (f : Spin n → Rat) : Prop :=
  ∀ a b, (atObject (equations n) M).Equal a b → read (value f) a = read (value f) b

private theorem reorder (f : Fin 3 → Rat) (a b c : Fin 3) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    f a + f b + f c = f 0 + f 1 + f 2 := by
  have cases3 : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨
      (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨
      (i = 2 ∧ j = 0 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) := by decide
  have := cases3 a b c ab ac bc
  grind

theorem admissible_iff (M : Matching n) (f : Spin n → Rat) :
    Admissible M f ↔ Riemann M f := by
  constructor
  · intro ok
    constructor
    · intro v x
      have e := ok _ _ (.rule (.inl
        (Local.cycle v x 1 0 1 2 (by decide) (by decide) (by decide))))
      simp only [read, value] at e
      grind
    · intro g x
      have p : Arrow (action n) (fun _ => True) M M g.val :=
        ⟨trivial, Matching.maps_iff.mp g.property⟩
      have e := ok [(1, x)] [move g.val (1, x)]
        (.rule (.inr ⟨_, _, rfl, rfl, g.val, p, rfl⟩))
      cases h : parity g.val <;> simp [read, value, move, Canon.Quartic.Compact.flip, h] at e ⊢ <;> grind
  · intro hf a b e
    refine read_equal (P := atObject (equations n) M) (value f) ?_ e
    rintro u v (h | ⟨s,t,rfl,rfl,g,p,h⟩)
    · change Local u v at h
      cases h with
      | zero => simp [read, value]; grind
      | add => simp [read, value]; grind
      | cycle v x r a b c ab ac bc =>
        have eq := reorder (fun i => f (put x v i)) a b c ab ac bc
        rw [hf.bianchi] at eq
        simp only [read, value]
        grind
    · change move g s = t at h
      subst t
      have sg := hf.symm ⟨g, Matching.maps_iff.mpr p.2⟩ s.2
      change f (g.carry s.2) = flip (parity g) (f s.2) at sg
      simp only [read, value, move, sg]
      cases h : parity g <;> simp [Canon.Quartic.Compact.flip] <;> grind

open Matching

/-- A matching with arbitrary choices of split represents an actual
weighted mate word. -/
def eval (f : Matching n → Rat) (t : Term (fibres n)) : Rat := value (along f t.1) t.2

def Global (f : Matching n → Rat) : Prop :=
  ∀ a b, (whole (equations n)).Equal a b → read (eval f) a = read (eval f) b

private theorem along_move {f : Matching n → Rat} (hf : Curved f)
    {g : Move n} {M N : Matching n} (p : Maps g M N) (x : Spin n) :
    along f N (g.carry x) = flip (parity g) (along f M x) := by
  let h := spin (g.carry x)
  have e := hf.transport ((maps_act h N).mul p)
  have i : (h.mul g).inv = g.inv.mul h.inv := Move.ext fun _ => by simp [Move.inv, Move.mul]
  rw [parity_mul, i, Move.carry_mul] at e
  unfold h at e
  rw [parity_spin, Bool.false_xor, spin_inv_carry, Move.carry_inv] at e
  exact e

theorem global_of_curved {f : Matching n → Rat} (hf : Curved f) : Global f := by
  intro a b e
  refine read_equal (P := whole (equations n)) (eval f) ?_ e
  intro u v h
  cases h with
  | within M s t r =>
    rw [read_map, read_map]
    exact ((admissible_iff M _).mpr (hf.riemann M)) s t (.rule (.inl r))
  | carry s t p =>
    obtain ⟨M, z⟩ := s
    obtain ⟨N, y⟩ := t
    obtain ⟨g, hg, eq⟩ := p
    change move g z = y at eq
    subst y
    have tr := along_move hf (g := g) (M := M) (N := N) (maps_iff.mpr hg.2) z.2
    simp only [read, eval, value, move, tr]
    cases h : parity g <;> simp [Canon.Quartic.Compact.flip] <;> grind

private theorem spin_zero : spin (n := n) (fun _ => 0) = Move.one n := by
  refine Move.ext fun s => ?_
  rw [← slot_eta s, spin, build_slot, Move.one_apply]
  rfl

theorem Global.local_read {f : Matching n → Rat} (hf : Global f) (M : Matching n) :
    Admissible M (along f M) := by
  intro a b h
  let i : Weighted n → Term (fibres n) := fun s => ⟨M, s⟩
  have ok : ∀ a b, (atObject (equations n) M).rule a b →
      (whole (equations n)).Equal (a.map i) (b.map i) := by
    rintro u v (h | ⟨s,t,rfl,rfl,h⟩)
    · exact .rule (Rule.within (E := equations n) (x := id) M u v h)
    · exact .rule (Rule.carry (E := equations n) (x := id) (i s) (i t) h)
  have e := hf _ _ (h.map i ok)
  rw [read_map, read_map] at e
  exact e

theorem Global.keeps {f : Matching n → Rat} (hf : Global f) {g : Move n} (h : Keeps g) :
    Signs f g := by
  intro M
  let z : Spin n := fun _ => 0
  have hz : g.carry z = z := funext fun v => h (g.inv.on v)
  have p : Arrow (action n) (fun _ => True) M (act g M) g := ⟨trivial, rfl⟩
  have e := hf _ _ (.rule (Rule.carry (E := equations n) (x := id)
    ⟨M, (1, z)⟩ ⟨act g M, move g (1, z)⟩ ⟨g, p, rfl⟩))
  simp only [read, eval, value, move, hz, along] at e
  unfold z at e
  rw [spin_zero, act_one, act_one] at e
  cases h : parity g <;> simp [Canon.Quartic.Compact.flip, h] at e ⊢ <;> grind

theorem curved_of_global {f : Matching n → Rat} (hf : Global f) : Curved f where
  factors p M := by
    have e := hf.keeps (g := rename p) (fun v => build_turn _ _ v 0) M
    rwa [parity_rename, flip_false] at e
  antisymmetry v M := by
    have e := hf.keeps (g := within v swapPair) (fun u => by
      rw [within, build_turn]
      split <;> rfl) M
    rw [parity_within] at e
    exact e
  exchange v M := by
    have e := hf.keeps (g := within v swapPairs) (fun u => by
      rw [within, build_turn]
      split <;> rfl) M
    rw [parity_within] at e
    exact e
  bianchi v M := by
    have e := ((admissible_iff M _).mp (hf.local_read M)).bianchi v (fun _ => 0)
    have z : put (n := n) (fun _ => 0) v 0 = (fun _ => 0) := by funext u; simp [put]
    rw [along, along, along, spin_put _ v 1, spin_put _ v 2, z, spin_zero,
      act_mul, act_mul, act_one] at e
    exact e

/-- The admissible readouts are exactly the functionals on ordinary
contractions respecting the four physical identities. -/
theorem global_iff (f : Matching n → Rat) : Global f ↔ Curved f :=
  ⟨curved_of_global, global_of_curved⟩

theorem global_eq (n : Nat) : Global (n := n) = Curved (F := Rat) (n := n) :=
  funext fun f => propext (global_iff f)

/-- Evaluate *after* reducing the original expressions. At one site the
readout is admissible by the preceding identification. -/
theorem read_after_send (T : Section (action n) (fun _ => True))
    {f : Matching n → Rat} (hf : Curved f) (a : List (Term (fibres n))) :
    read (eval f) a =
      read (fun t => value (along f t.1.val) t.2) (a.map (send T)) := by
  have e := global_of_curved hf _ _ (round_trip (equations n) T a)
  rw [read_map (eval f) (forget T)] at e
  exact e

/-- An accepted binary directory supplies both the dimension and actual
coordinate functionals in the coefficient presentation. -/
theorem directory {cs : List Quartic.Directory.Cell} {es : List Entry}
    (h : Quartic.Directory.scan n 0 none cs = some es) (ok : complete n es) :
    HasDim (Global (n := n)) (es.map Entry.dim).sum ∧
    ∃ (claims : List Quartic.Compact.Claim) (M : Fin claims.length → Matching n),
      Quartic.Directory.layout n 0 (claims.map Quartic.Compact.Claim.graph) = cs ∧
      Coordinates (Global (n := n)) (element (cs := claims) M) := by
  obtain ⟨_, claims, M, layout, _, basis, dimension⟩ := Quartic.Directory.certified h ok
  rw [global_eq]
  exact ⟨dimension, claims, M, layout, basis⟩

/-- The second checker supplies a basis consisting only of ordinary
contractions for the very same presentation. -/
theorem ordinary {cs : List Quartic.Ordinary.Claim} {es : List Entry}
    (h : Quartic.Ordinary.checkRows n cs = some es) (ok : complete n es) :
    HasDim (Global (n := n)) (cs.map fun c => c.graph.dim).sum ∧
    ∃ M : Fin cs.length → Matching n,
      Coordinates (Global (n := n)) fun p : Quartic.Ordinary.Index cs =>
        fun f => f (Quartic.Ordinary.word M p) := by
  obtain ⟨M, hM⟩ := Quartic.Ordinary.complete_sound h ok
  rw [global_eq]
  exact ⟨hM.dimension, M, hM.basis⟩

/-- Closed kernel examples with the checkers' explicit descriptors. -/
theorem low_degrees : HasDim (Global (n := 1)) 1 ∧ HasDim (Global (n := 2)) 3 := by
  obtain ⟨M, h⟩ := basis_one
  rw [global_eq, global_eq]
  exact ⟨h.dimension, quadratic⟩

/-- No additional independent generators are introduced by the split
annotation. One legal arrow turns it into the plain mate word. -/
theorem forget_split (M : Matching n) (r : Rat) (x : Spin n) :
    (whole (equations n)).Equal [⟨M, (r,x)⟩] [⟨act (spin x) M, (r, fun _ => 0)⟩] := by
  refine .rule (Rule.carry (E := equations n) (x := id)
    ⟨M, (r,x)⟩ ⟨act (spin x) M, (r,fun _ => 0)⟩ ⟨spin x, ⟨trivial, rfl⟩, ?_⟩)
  change move (spin x) (r, x) = (r, fun _ => 0)
  rw [move, parity_spin, flip_false, spin_carry]

/-- Make a section *from the actual coverage theorem*. Arbitrary choices
of transport in this construction are immaterial by paths_independent. -/
theorem section_of_coverage {k : Nat} {M : Fin k → Matching n}
    (unique : ∀ N, ∃ i, Same (M i) N ∧ ∀ j, Same (M j) N → j = i) :
    ∃ T : Section (action n) (fun _ => True), ∀ N, T.rep N = N ↔ ∃ i, M i = N := by
  let i (N : Matching n) := Classical.choose (unique N)
  have path (N : Matching n) : Same N (M (i N)) := (Classical.choose_spec (unique N)).1.symm
  let g (N : Matching n) := Classical.choose (path N)
  have walk (N : Matching n) : Arrow (action n) (fun _ => True) N (M (i N)) (g N) :=
    ⟨trivial, maps_iff.mp (Classical.choose_spec (path N))⟩
  have inv (N : Matching n) (a : Move n) (_ : True) : M (i (act a N)) = M (i N) := by
    have e : Same (M (i (act a N))) N := ((path (act a N)).symm).trans ⟨_, (maps_act a N).inv⟩
    exact congrArg M ((Classical.choose_spec (unique N)).2 _ e)
  refine ⟨⟨fun N => M (i N), g, walk, inv⟩, fun N => ?_⟩
  change M (i N) = N ↔ ∃ j, M j = N
  constructor
  · exact fun h => ⟨_, h⟩
  · rintro ⟨j,rfl⟩
    exact congrArg M ((Classical.choose_spec (unique (M j))).2 j (Same.refl _)).symm

/-- An accepted atlas suffices for exact termwise reduction. The local
tests are derivability in the signed split presentations, not equality
of unsigned diagrams or equality of the total dimensions. -/
theorem atlas_descent {cs : List Quartic.Compact.Claim}
    {M : Fin cs.length → Matching n} (h : Complete cs M) :
    ∃ T : Section (action n) (fun _ => True),
      (∀ N, T.rep N = N ↔ ∃ i, M i = N) ∧
      ∀ [DecidableEq (Site T)] (a b : List (Term (fibres n))),
      (whole (equations n)).Equal a b ↔
        ∀ c : Site T, (atObject (equations n) c.val).Equal
          ((a.map (send T)).flatMap (pick T c)) ((b.map (send T)).flatMap (pick T c)) := by
  obtain ⟨T, sites⟩ := section_of_coverage h.unique
  exact ⟨T, sites, fun {_} a b => coordinate_iff (equations n) T (all_moves n) a b⟩

end Canon.Coefficients.Curvature
