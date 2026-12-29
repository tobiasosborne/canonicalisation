import Canon.Quartic.Signed

/-!
# Contractions of curvature tensors

A matching of the slots is a complete contraction of `n` curvature tensors.
Slots `4 v, ..., 4 v + 3` are the indices `a b c d` of the tensor `R_abcd` at
position `v`, and matched slots carry the same summed index. A functional on
contractions gives a number to every matching. It respects the curvature
relations when it satisfies the four conditions in `Curved`. These are stated
for single tensors and refer to no representative, orbit or frequency.
-/

namespace Canon.Quartic.Compact

open Lean.Grind Canon.QuarticCheck
open CycleSymmetry (Bij)
open Matching

variable {n : Nat} {F : Type} [Field F]

/-! ## Elementary moves -/

/-- Rename the tensors, keeping the order of the slots in each. -/
def rename (p : Bij (Fin n) (Fin n)) : Move n := (Move.bij n).inv (p, fun _ => Bij.refl _)

/-- Permute the slots of the tensor at `v` only. -/
def within (v : Fin n) (p : Bij (Fin 4) (Fin 4)) : Move n :=
  (Move.bij n).inv (Bij.refl _, fun u => if u = v then p else Bij.refl _)

/-- Exchange the first two slots. -/
def swapPair : Bij (Fin 4) (Fin 4) :=
  ⟨fun i => #v[1, 0, 2, 3] i, fun i => #v[1, 0, 2, 3] i, by decide, by decide⟩

/-- Exchange the first pair of slots with the second. -/
def swapPairs : Bij (Fin 4) (Fin 4) :=
  ⟨fun i => #v[2, 3, 0, 1] i, fun i => #v[2, 3, 0, 1] i, by decide, by decide⟩

/-- Read the slots `a b c d` in the order `a c d b`. -/
def cycle : Bij (Fin 4) (Fin 4) :=
  ⟨fun i => #v[0, 3, 1, 2] i, fun i => #v[0, 2, 3, 1] i, by decide, by decide⟩

/-- Numbers for all complete contractions that respect
`R_bacd = -R_abcd`, `R_cdab = R_abcd`, `R_abcd + R_acdb + R_adbc = 0` and the
exchange of commuting factors. -/
structure Curved (f : Matching n → F) : Prop where
  factors : ∀ p N, f (act (rename p) N) = f N
  antisymmetry : ∀ v N, f (act (within v swapPair) N) = -f N
  exchange : ∀ v N, f (act (within v swapPairs) N) = f N
  bianchi : ∀ v N, f N + f (act (within v cycle) N) + f (act (within v (cycle.trans cycle)) N) = 0

theorem curved_subspace (n : Nat) : Subspace (Curved (F := F) (n := n)) where
  zero := ⟨fun _ _ => rfl, fun _ _ => by grind, fun _ _ => rfl, fun _ _ => by grind⟩
  add hf hg := ⟨fun p N => by rw [hf.factors, hg.factors],
    fun v N => by rw [hf.antisymmetry, hg.antisymmetry]; grind,
    fun v N => by rw [hf.exchange, hg.exchange],
    fun v N => by have := hf.bianchi v N; have := hg.bianchi v N; grind⟩
  smul a _ hf := ⟨fun p N => by rw [hf.factors], fun v N => by rw [hf.antisymmetry]; grind,
    fun v N => by rw [hf.exchange], fun v N => by have := hf.bianchi v N; grind⟩

/-! ## The action of the elementary moves -/

section Bijections

variable (p : Bij (Fin n) (Fin n)) (q : Fin n → Bij (Fin 4) (Fin 4))

theorem build_slot (v : Fin n) (i : Fin 4) :
    (Move.bij n).inv (p, q) (slot v i) = slot (p v) (q v i) := by
  change (tab _) _ = _
  simp

theorem build_on (v : Fin n) : ((Move.bij n).inv (p, q)).on v = p v := by
  rw [Move.on, build_slot, vertex_slot]

theorem build_inside (v : Fin n) (i : Fin 4) : ((Move.bij n).inv (p, q)).inside v i = q v i := by
  rw [Move.inside, build_slot, place_slot]

theorem build_turn (v : Fin n) (a : Fin 3) :
    ((Move.bij n).inv (p, q)).turn v a = splitOf (q v 0) (q v a.succ) := by
  rw [Move.turn, build_inside, build_inside]

/-- Slot permutations after a renaming. -/
theorem build_mul (p' : Bij (Fin n) (Fin n)) (q' : Fin n → Bij (Fin 4) (Fin 4)) :
    ((Move.bij n).inv (p, q)).mul ((Move.bij n).inv (p', q')) =
      (Move.bij n).inv (p'.trans p, fun v => (q' v).trans (q (p' v))) := Move.ext fun s => by
  rw [← slot_eta s, Move.mul_apply, build_slot, build_slot, build_slot]
  rfl

end Bijections

theorem act_mul (g h : Move n) (M : Matching n) : act (g.mul h) M = act g (act h M) :=
  maps_iff.mp ((maps_act g (act h M)).mul (maps_act h M))

theorem act_one (M : Matching n) : act (Move.one n) M = M := maps_iff.mp (Maps.one M)

/-! ## Moves that keep the antisymmetric pairs -/

/-- A move that maps the split `ab|cd` to itself at every tensor. -/
def Keeps (g : Move n) : Prop := ∀ v, g.turn v 0 = 0

/-- The functional changes by the slot parity under the move. -/
def Signs (f : Matching n → F) (g : Move n) : Prop :=
  ∀ N, f (act g N) = flip (parity g) (f N)

theorem Signs.one (f : Matching n → F) : Signs f (Move.one n) := fun N => by
  rw [act_one, parity_one, flip_false]

theorem Signs.mul {f : Matching n → F} {g h : Move n} (hg : Signs f g) (hh : Signs f h) :
    Signs f (g.mul h) := fun N => by
  rw [act_mul, hg, hh, flip_flip, parity_mul]

theorem parity_build (p : Bij (Fin n) (Fin n)) (q : Fin n → Bij (Fin 4) (Fin 4)) :
    parity ((Move.bij n).inv (p, q)) =
      odds (List.finRange n) fun v => splitOf (q v 0) (q v 2) == splitOf (q v 0) (q v 1) + 2 :=
  odds_congr fun v _ => by
    rw [Move.odd, build_turn, build_turn]
    rfl

theorem parity_rename (p : Bij (Fin n) (Fin n)) : parity (rename p) = false :=
  (parity_build p _).trans (odds_false _)

theorem parity_within (v : Fin n) (q : Bij (Fin 4) (Fin 4)) :
    parity (within v q) = (splitOf (q 0) (q 2) == splitOf (q 0) (q 1) + 2) := by
  rw [within, parity_build, odds_single (List.nodup_finRange n) (List.mem_finRange v)
    fun u _ h => ?_]
  · rw [ite_eq_left rfl]
  · rw [ite_eq_right h]
    rfl

theorem within_refl (v : Fin n) : within v (Bij.refl _) = Move.one n := Move.ext fun s => by
  rw [← slot_eta s, within, build_slot, Move.one_apply]
  split <;> rfl

theorem within_mul (v : Fin n) (p q : Bij (Fin 4) (Fin 4)) :
    (within v p).mul (within v q) = within v (q.trans p) := by
  rw [within, within, within, build_mul]
  refine congrArg _ (Prod.ext rfl (funext fun u => ?_))
  change (if u = v then q else Bij.refl _).trans (if u = v then p else Bij.refl _) =
    if u = v then q.trans p else Bij.refl _
  split <;> rfl

/-- Apply a slot permutation or the identity. -/
def power (b : Bool) (p : Bij (Fin 4) (Fin 4)) : Bij (Fin 4) (Fin 4) := if b then p else Bij.refl _

private def word (a b c d : Bool) : Bij (Fin 4) (Fin 4) :=
  (((power d swapPairs).trans (power c swapPair)).trans (power b swapPairs)).trans
    (power a swapPair)

private theorem word_table : ∀ p q r s : Fin 4, [p, q, r, s].Nodup → splitOf p q = 0 →
    ∃ a b c d : Bool, word a b c d 0 = p ∧ word a b c d 1 = q ∧ word a b c d 2 = r ∧
      word a b c d 3 = s := by decide +kernel

/-- Slot permutations that keep the split `ab|cd` are products of the two
exchanges that act on a curvature tensor by a sign. -/
private theorem dihedral {q : Bij (Fin 4) (Fin 4)} (h : splitOf (q 0) (q 1) = 0) :
    ∃ a b c d, q = word a b c d := by
  have nd : ((List.finRange 4).map q.toFun).Nodup :=
    (List.nodup_finRange 4).map _ fun _ _ ne e => ne (q.inj e)
  obtain ⟨a, b, c, d, h0, h1, h2, h3⟩ := word_table _ _ _ _ nd h
  refine ⟨a, b, c, d, Bij.ext fun i => ?_⟩
  match i with
  | 0 => exact h0.symm
  | 1 => exact h1.symm
  | 2 => exact h2.symm
  | 3 => exact h3.symm

/-- The four relations determine the action of every move that keeps the
antisymmetric pairs. -/
theorem Curved.keeps {f : Matching n → F} (hf : Curved f) {g : Move n} (hg : Keeps g) :
    Signs f g := by
  -- One tensor.
  have swap (v : Fin n) (b : Bool) : Signs f (within v (power b swapPair)) := by
    cases b
    · exact within_refl v ▸ Signs.one f
    · intro N
      rw [parity_within]
      exact hf.antisymmetry v N
  have swaps (v : Fin n) (b : Bool) : Signs f (within v (power b swapPairs)) := by
    cases b
    · exact within_refl v ▸ Signs.one f
    · intro N
      rw [parity_within]
      exact hf.exchange v N
  have single (v : Fin n) {q : Bij (Fin 4) (Fin 4)} (h : splitOf (q 0) (q 1) = 0) :
      Signs f (within v q) := by
    obtain ⟨a, b, c, d, rfl⟩ := dihedral h
    rw [word, ← within_mul, ← within_mul, ← within_mul]
    exact (swap v a).mul ((swaps v b).mul ((swap v c).mul (swaps v d)))
  -- Several tensors, one after the other.
  have many (q : Fin n → Bij (Fin 4) (Fin 4)) (h : ∀ v, splitOf (q v 0) (q v 1) = 0)
      (l : List (Fin n)) (nd : l.Nodup) : Signs f ((Move.bij n).inv
        (Bij.refl _, fun v => if v ∈ l then q v else Bij.refl _)) := by
    induction l with
    | nil =>
      have : (Move.bij n).inv (Bij.refl _, fun v => if v ∈ [] then q v else Bij.refl _) =
          Move.one n := Move.ext fun s => by
        rw [← slot_eta s, build_slot, Move.one_apply]
        simp only [List.not_mem_nil, ite_false]
        rfl
      exact this ▸ Signs.one f
    | cons v l ih =>
      rw [List.nodup_cons] at nd
      have : (Move.bij n).inv (Bij.refl _, fun u => if u ∈ v :: l then q u else Bij.refl _) =
          (within v (q v)).mul ((Move.bij n).inv
            (Bij.refl _, fun u => if u ∈ l then q u else Bij.refl _)) := by
        rw [within, build_mul]
        refine congrArg _ (Prod.ext rfl (funext fun u => ?_))
        change _ = (if u ∈ l then q u else Bij.refl _).trans (if u = v then q v else Bij.refl _)
        by_cases e : u = v
        · subst e
          simp only [List.mem_cons_self, nd.1, ite_true, ite_false]
          rfl
        · simp only [List.mem_cons, e, false_or, ite_false]
          rfl
      exact this ▸ (single v (h v)).mul (ih nd.2)
  -- Split off the renaming.
  have split : g = (rename (Move.bij n g).1).mul ((Move.bij n).inv
      (Bij.refl _, fun v => if v ∈ List.finRange n then (Move.bij n g).2 v else Bij.refl _)) := by
    rw [rename, build_mul]
    simp only [List.mem_finRange, ite_true]
    exact ((Move.bij n).left g).symm
  have renamed (p : Bij (Fin n) (Fin n)) : Signs f (rename p) := fun N => by
    rw [parity_rename]
    exact hf.factors p N
  rw [split]
  exact (renamed _).mul (many (Move.bij n g).2 (fun v => hg v) _ (List.nodup_finRange n))

/-! ## All contractions along one diagram -/

/-- Read the slots `a b c d` in the order `a b c d`, `a c d b` or `a d b c`. -/
def turnBy (a : Fin 3) : Bij (Fin 4) (Fin 4) :=
  if a = 0 then Bij.refl _ else if a = 1 then cycle else cycle.trans cycle

/-- Choose one of the three orders at every tensor. The contraction
`act (spin x) M` antisymmetrises the split `x v` of the slots of `M` at `v`. -/
def spin (x : Fin n → Fin 3) : Move n := (Move.bij n).inv (Bij.refl _, fun v => turnBy (x v))

private theorem turnBy_table : ∀ k a : Fin 3,
    splitOf (turnBy k 0) (turnBy k a.succ) = a + -k ∧
      (splitOf (turnBy k 0) (turnBy k 2) == splitOf (turnBy k 0) (turnBy k 1) + 2) = false := by
  decide +kernel

theorem spin_on (x : Fin n → Fin 3) (v : Fin n) : (spin x).on v = v := build_on _ _ v

theorem spin_turn (x : Fin n → Fin 3) (v : Fin n) (a : Fin 3) :
    (spin x).turn v a = a + -x v := by
  rw [spin, build_turn, (turnBy_table _ _).1]

theorem parity_spin (x : Fin n → Fin 3) : parity (spin x) = false := by
  rw [spin, parity_build, odds_congr fun v _ => (turnBy_table (x v) 0).2, odds_false]

theorem spin_carry (x : Fin n → Fin 3) : (spin x).carry x = fun _ => 0 := funext fun v => by
  have := (spin x).carry_on x v
  rw [spin_on] at this
  rw [this, spin_turn]
  grind

theorem spin_inv_carry (x : Fin n → Fin 3) : (spin x).inv.carry (fun _ => 0) = x := by
  rw [← spin_carry x, Move.carry_inv]

/-- Changing the order at one tensor by the slot cycle. -/
theorem spin_put (x : Fin n → Fin 3) (v : Fin n) (a : Fin 3) :
    spin (put x v a) = (within v (turnBy a)).mul (spin (put x v 0)) := by
  rw [spin, spin, within, build_mul]
  refine congrArg _ (Prod.ext rfl (funext fun u => ?_))
  change turnBy (put x v a u) =
    (turnBy (put x v 0 u)).trans (if u = v then turnBy a else Bij.refl _)
  by_cases h : u = v <;> simp only [put, h, ite_true, ite_false] <;> rfl

/-- The values of a functional on the contractions along `M`. -/
def along (f : Matching n → F) (M : Matching n) (x : Fin n → Fin 3) : F := f (act (spin x) M)

/-- The literal curvature relations give a signed invariant function on every
diagram. -/
theorem Curved.riemann {f : Matching n → F} (hf : Curved f) (M : Matching n) :
    Riemann M (along f M) where
  bianchi v x := by
    have := hf.bianchi v (act (spin (put x v 0)) M)
    rw [along, along, along, spin_put x v 1, spin_put x v 2, act_mul, act_mul]
    exact this
  symm g x := by
    -- Compare the two orders after moving `M` by its symmetry `g`.
    let y := g.val.carry x
    let h := ((spin y).mul g.val).mul (spin x).inv
    have target : act h (act (spin x) M) = act (spin y) M := by
      rw [← act_mul, show h.mul (spin x) = (spin y).mul g.val from Move.ext fun s => by simp [h],
        act_mul, maps_iff.mp g.property]
    have keeps : Keeps h := fun v => by
      have back := congrFun (spin_inv_carry x)
      have hc : h.carry (fun _ => 0) = fun _ => 0 := by
        rw [Move.carry_mul, spin_inv_carry, Move.carry_mul, spin_carry]
      have := h.carry_on (fun _ => 0) v
      rw [hc] at this
      exact this.symm
    have signs := hf.keeps keeps (act (spin x) M)
    rw [target] at signs
    rw [along, along]
    refine signs.trans (congrArg (flip · _) ?_)
    rw [parity_mul, parity_mul, parity_inv, parity_spin, parity_spin, Bool.false_xor,
      Bool.xor_false]

end Canon.Quartic.Compact
