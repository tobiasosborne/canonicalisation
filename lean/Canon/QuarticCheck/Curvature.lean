import Canon.QuarticCheck.Fourier
import Canon.QuarticCheck.Symmetry

/-!
# Curvature invariants of one diagram

A vertex offers the three ways to split its four slots into pairs. A function
of all these choices is a curvature invariant of a diagram when it satisfies
the first Bianchi identity at every vertex and does not change under the
symmetries of the diagram. In character coordinates a symmetry permutes signs
and multiplies by powers of a cube root of unity.
-/

namespace Canon.QuarticCheck

open Lean.Grind
open Matching

variable {n : Nat}

/-! ## Pairings of four slots -/

/-- The partner of a place in the split that puts 0 with `a + 1`. -/
def partner (a : Fin 3) (i : Fin 4) : Fin 4 := ⟨(i.val ^^^ (a.val + 1)) % 4, by omega⟩

/-- The split that puts `i` with `j`. -/
def splitOf (i j : Fin 4) : Fin 3 := ⟨((i.val ^^^ j.val) - 1) % 3, by omega⟩

theorem partner_split : ∀ a i, splitOf i (partner a i) = a := by decide

private theorem push_split : ∀ p q r s : Fin 4, p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
    ∀ (a : Fin 3) (i : Fin 4), #v[p, q, r, s] (partner a i) =
      partner (splitOf p (#v[p, q, r, s] a.succ)) (#v[p, q, r, s] i) := by decide +kernel

private theorem push_affine : ∀ p q r s : Fin 4, p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
    ∀ a : Fin 3, splitOf p (#v[p, q, r, s] a.succ) =
      signed (splitOf p r == splitOf p q + 2) a + splitOf p q := by decide +kernel

namespace Move

/-- Where a move sends each split of the slots at `v`. -/
def turn (g : Move n) (v : Fin n) (a : Fin 3) : Fin 3 := splitOf (g.inside v 0) (g.inside v a.succ)

/-- Whether the three splits undergo an odd permutation. -/
def odd (g : Move n) (v : Fin n) : Bool := g.turn v 1 == g.turn v 0 + 2

private theorem listed (g : Move n) (v : Fin n) (i : Fin 4) :
    #v[g.inside v 0, g.inside v 1, g.inside v 2, g.inside v 3] i = g.inside v i := by
  match i with
  | 0 | 1 | 2 | 3 => rfl

/-- The image split pairs the images of paired slots. This characterises `turn`. -/
theorem turn_spec (g : Move n) (v : Fin n) (a : Fin 3) (i : Fin 4) :
    g.inside v (partner a i) = partner (g.turn v a) (g.inside v i) := by
  have ne {i j : Fin 4} (h : i ≠ j) : g.inside v i ≠ g.inside v j := fun e => h (g.inside_inj v e)
  have := push_split _ _ _ _ (ne (i := 0) (j := 1) (by decide)) (ne (i := 0) (j := 2) (by decide))
    (ne (i := 0) (j := 3) (by decide)) (ne (i := 1) (j := 2) (by decide))
    (ne (i := 1) (j := 3) (by decide)) (ne (i := 2) (j := 3) (by decide)) a i
  simpa only [listed, turn] using this

theorem turn_affine (g : Move n) (v : Fin n) (a : Fin 3) :
    g.turn v a = signed (g.odd v) a + g.turn v 0 := by
  have ne {i j : Fin 4} (h : i ≠ j) : g.inside v i ≠ g.inside v j := fun e => h (g.inside_inj v e)
  have := push_affine _ _ _ _ (ne (i := 0) (j := 1) (by decide)) (ne (i := 0) (j := 2) (by decide))
    (ne (i := 0) (j := 3) (by decide)) (ne (i := 1) (j := 2) (by decide))
    (ne (i := 1) (j := 3) (by decide)) (ne (i := 2) (j := 3) (by decide)) a
  simp only [listed] at this
  exact this

theorem turn_one (v : Fin n) (a : Fin 3) : (one n).turn v a = a := by
  simp only [turn, inside, one_apply, place_slot]
  exact partner_split a 0 ▸ (by revert a; decide)

theorem turn_mul (g h : Move n) (v : Fin n) (a : Fin 3) :
    (g.mul h).turn v a = g.turn (h.on v) (h.turn v a) := by
  have inside_mul (i : Fin 4) : (g.mul h).inside v i = g.inside (h.on v) (h.inside v i) := by
    rw [inside, mul_apply, apply_slot h, ← inside]
  rw [← partner_split ((g.mul h).turn v a) ((g.mul h).inside v 0), ← turn_spec, inside_mul,
    inside_mul, turn_spec, turn_spec, partner_split]

/-- Transport the choices at the vertices along a move. -/
def carry (g : Move n) (x : Fin n → Fin 3) : Fin n → Fin 3 :=
  fun w => g.turn (g.inv.on w) (x (g.inv.on w))

theorem carry_on (g : Move n) (x : Fin n → Fin 3) (v : Fin n) :
    g.carry x (g.on v) = g.turn v (x v) := by rw [carry, on_inv_on]

theorem carry_one (x : Fin n → Fin 3) : (one n).carry x = x := funext fun v => by
  have := carry_on (one n) x v
  rwa [on_one, turn_one] at this

theorem carry_mul (g h : Move n) (x : Fin n → Fin 3) :
    (g.mul h).carry x = g.carry (h.carry x) := funext fun w => by
  rw [← (g.mul h).on_on_inv w]
  generalize (g.mul h).inv.on w = v
  rw [carry_on, on_mul, carry_on, carry_on, turn_mul]

theorem carry_inv (g : Move n) (x : Fin n → Fin 3) : g.inv.carry (g.carry x) = x := by
  rw [← carry_mul, show g.inv.mul g = one n from ext fun s => by simp, carry_one]

end Move

/-! ## The space of invariants -/

section Space

variable {F : Type} [Field F]

/-- Linear functionals on products of `n` curvature tensors contracted along `M`.
Each argument picks a split of the four slots at every vertex. -/
structure Curvature (M : Matching n) (f : (Fin n → Fin 3) → F) : Prop where
  bianchi : Bianchi f
  symm : ∀ (g : Aut M) (x : Fin n → Fin 3), f (g.val.carry x) = f x

theorem curvature_subspace (M : Matching n) : Subspace (Curvature (F := F) M) where
  zero := ⟨fun _ _ => by grind, fun _ _ => rfl⟩
  add hf hg := ⟨fun v x => by have := hf.bianchi v x; have := hg.bianchi v x; grind,
    fun g x => by rw [hf.symm, hg.symm]⟩
  smul a _ hf := ⟨fun v x => by have := hf.bianchi v x; grind, fun g x => by rw [hf.symm]⟩

omit [Field F] in
/-- Generators suffice in the invariance condition. -/
theorem symm_of_gen {M : Matching n} {S : List (Aut M)} {f : (Fin n → Fin 3) → F}
    (h : ∀ g ∈ S, ∀ x, f (g.val.carry x) = f x) {g : Aut M} (hg : Gen S g) (x : Fin n → Fin 3) :
    f (g.val.carry x) = f x := by
  induction hg with
  | one => exact congrArg f (Move.carry_one x)
  | @step a b ha _ ih =>
    change f ((a.val.mul b.val).carry x) = f x
    rw [Move.carry_mul, h a ha, ih]
  | @back a b ha _ ih =>
    change f ((a.val.inv.mul b.val).carry x) = f x
    rw [Move.carry_mul, ← h a ha, ← Move.carry_mul]
    rw [show a.val.mul a.val.inv = Move.one n from Move.ext fun s => by simp, Move.carry_one, ih]

end Space

/-- All choices, in some order. -/
theorem all_choices (n : Nat) : ∃ l : List (Fin n → Fin 3), ∀ x, x ∈ l := by
  obtain ⟨l, _, all, _⟩ := Size.enumerate
    (CycleSymmetry.Size.power (CycleSymmetry.Size.fin 3) n)
  exact ⟨l, all⟩

/-- Rational invariants have the dimension computed with a cube root of unity. -/
theorem rational_dim {M : Matching n} {d : Nat} (h : HasDim (Curvature (F := Eis) M) d) :
    HasDim (Curvature (F := Rat) M) d := by
  obtain ⟨l, all⟩ := all_choices n
  refine Eis.descend (curvature_subspace M) (curvature_subspace M) (fun f => ?_) all h
  constructor
  · intro hf
    exact ⟨⟨fun v x => congrArg Eis.re (hf.bianchi v x), fun g x => congrArg Eis.re (hf.symm g x)⟩,
      ⟨fun v x => congrArg Eis.im (hf.bianchi v x), fun g x => congrArg Eis.im (hf.symm g x)⟩⟩
  · rintro ⟨hr, hi⟩
    exact ⟨fun v x => Eis.ext (hr.bianchi v x) (hi.bianchi v x),
      fun g x => Eis.ext (hr.symm g x) (hi.symm g x)⟩

/-! ## The action on signs -/

namespace Move

/-- The signs `e'` obtained by pulling `e` back along `g`. -/
def Pulls (g : Move n) (e e' : Nat) : Prop :=
  ∀ v : Fin n, e'.testBit v = (e.testBit (g.on v) ^^ g.odd v)

/-- The exponent picked up on the way. -/
def shift (g : Move n) (e : Nat) : Fin 3 :=
  lsum (List.finRange n) fun v => signed (e.testBit (g.on v)) (g.turn v 0)

theorem phase_carry (g : Move n) {e e' : Nat} (h : g.Pulls e e') (x : Fin n → Fin 3) :
    phase n e (g.carry x) = phase n e' x + g.shift e := by
  rw [phase, ← lsum_perm (finRange_perm fun _ _ => g.on_inj), lsum_map, phase, shift, ← lsum_add]
  refine lsum_congr fun v _ => ?_
  rw [carry_on, turn_affine, h v]
  cases e.testBit (g.on v) <;> cases g.odd v <;>
    simp only [signed, Bool.false_eq_true, ite_true, ite_false, Bool.false_xor, Bool.true_xor,
      Bool.not_true, Bool.not_false] <;> grind

theorem Pulls.unique {g : Move n} {e a b : Nat} (ha : g.Pulls e a) (hb : g.Pulls e b)
    (la : a < 2 ^ n) (lb : b < 2 ^ n) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact (ha ⟨i, hi⟩).trans (hb ⟨i, hi⟩).symm
  · have le : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le la le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lb le)]

theorem Pulls.source {g : Move n} {a b e : Nat} (ha : g.Pulls a e) (hb : g.Pulls b e)
    (la : a < 2 ^ n) (lb : b < 2 ^ n) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have h1 := ha (g.inv.on ⟨i, hi⟩)
    have h2 := hb (g.inv.on ⟨i, hi⟩)
    rw [on_on_inv] at h1 h2
    simpa using h1.symm.trans h2
  · have le : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le la le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lb le)]

end Move

section Coefficients

variable {F : Type} [Field F] {w : F} (hw : Root w)
include hw

/-- Invariance of a combination of characters, read off from its coefficients. -/
theorem synth_invariant (g : Move n) {img : Fin (2 ^ n) → Fin (2 ^ n)}
    (pull : ∀ e, g.Pulls e.val (img e).val) (c : Nat → F) :
    (∀ x, synth w n c (g.carry x) = synth w n c x) ↔
      ∀ e, c (img e).val = c e.val * rot w (g.shift e.val) := by
  have inj : Function.Injective img := fun a b h =>
    Fin.ext ((pull a).source (h ▸ pull b) a.isLt b.isLt)
  have synth_fin (c : Nat → F) (x : Fin n → Fin 3) :
      synth w n c x = lsum (List.finRange (2 ^ n)) fun e => c e.val * rot w (phase n e.val x) := by
    have : List.range (2 ^ n) = (List.finRange (2 ^ n)).map Fin.val := by
      apply List.ext_getElem <;> simp
    rw [synth, this, lsum_map]
  -- The transported function has the moved coefficients.
  have moved (d : Nat → F) (hd : ∀ e, d (img e).val = c e.val * rot w (g.shift e.val))
      (x : Fin n → Fin 3) : synth w n c (g.carry x) = synth w n d x := by
    rw [synth_fin c, synth_fin d,
      ← lsum_perm (finRange_perm inj) fun e => d e.val * rot w (phase n e.val x), lsum_map]
    refine lsum_congr fun e _ => ?_
    rw [g.phase_carry (pull e), rot_add hw, hd]
    grind
  constructor
  · intro h
    have onto (e : Fin (2 ^ n)) : ∃ a, img a = e := by
      obtain ⟨a, _, ha⟩ := List.mem_map.mp ((finRange_perm inj).mem_iff.mpr (List.mem_finRange e))
      exact ⟨a, ha⟩
    let pre (e : Fin (2 ^ n)) := Classical.choose (onto e)
    have hpre (e) : img (pre e) = e := Classical.choose_spec (onto e)
    let d : Nat → F := fun e => if h : e < 2 ^ n then
      c (pre ⟨e, h⟩).val * rot w (g.shift (pre ⟨e, h⟩).val) else 0
    have hd (e : Fin (2 ^ n)) : d (img e).val = c e.val * rot w (g.shift e.val) := by
      have : pre (img e) = e := inj (hpre (img e))
      simp only [d, dite_eq_left (img e).isLt, this]
    intro e
    rw [← hd e]
    exact synth_inj hw n (fun x => (h x).symm.trans (moved d hd x)) _ (img e).isLt
  · exact fun h x => moved c h x

end Coefficients

end Canon.QuarticCheck
