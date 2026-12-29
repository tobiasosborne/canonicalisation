import Canon.Quartic.Coordinates
import Canon.Quartic.Inversion
import Canon.QuarticCheck.Spins

/-!
# Curvature symmetries with their signs

A move that permutes the four slots of a curvature tensor changes the sign of
a contraction by the parity of the slot permutation. The atlas checker uses
functions without this sign. Reversing the sign of every frequency
coefficient with an odd number of set digits turns one convention into the
other. The labels of the atlas checker therefore serve both.
-/

namespace Canon.Quartic.Compact

open Lean.Grind Canon.QuarticCheck
open Matching

/-! ## Parities -/

section Parity

variable {ι κ : Type}

/-- Exclusive or over a list. -/
def odds (l : List ι) (p : ι → Bool) : Bool := l.foldr (fun i b => p i ^^ b) false

@[simp] theorem odds_nil (p : ι → Bool) : odds [] p = false := rfl
@[simp] theorem odds_cons (i : ι) (l : List ι) (p : ι → Bool) :
    odds (i :: l) p = (p i ^^ odds l p) := rfl

theorem odds_congr {l : List ι} {p q : ι → Bool} (h : ∀ i ∈ l, p i = q i) :
    odds l p = odds l q := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [odds_cons, odds_cons, h i List.mem_cons_self,
      ih fun j hj => h j (List.mem_cons_of_mem _ hj)]

theorem odds_xor (l : List ι) (p q : ι → Bool) :
    odds l (fun i => p i ^^ q i) = (odds l p ^^ odds l q) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [odds_cons, ih]
    cases p i <;> cases q i <;> cases odds l p <;> cases odds l q <;> rfl

theorem odds_map (l : List κ) (e : κ → ι) (p : ι → Bool) :
    odds (l.map e) p = odds l fun k => p (e k) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, odds_cons, odds_cons, ih]

theorem odds_perm {l m : List ι} (h : l.Perm m) (p : ι → Bool) : odds l p = odds m p := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [odds_cons, odds_cons, ih]
  | swap => simp only [odds_cons, ← Bool.xor_assoc, Bool.xor_comm]
  | trans _ _ ih ih' => exact ih.trans ih'

theorem odds_false (l : List ι) : odds l (fun _ => false) = false := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [odds_cons, ih]; rfl

theorem odds_single {l : List ι} (nd : l.Nodup) {j : ι} (hj : j ∈ l) {p : ι → Bool}
    (h : ∀ i ∈ l, i ≠ j → p i = false) : odds l p = p j := by
  induction l with
  | nil => cases hj
  | cons i l ih =>
    rw [List.nodup_cons] at nd
    rw [odds_cons]
    rcases List.mem_cons.mp hj with rfl | hj
    · rw [odds_congr fun k hk => h k (List.mem_cons_of_mem _ hk) fun e => nd.1 (e ▸ hk),
        odds_false, Bool.xor_false]
    · rw [h i List.mem_cons_self fun e => nd.1 (e ▸ hj), Bool.false_xor,
        ih nd.2 hj fun k hk => h k (List.mem_cons_of_mem _ hk)]

end Parity

variable {n : Nat} {F : Type} [Field F]

/-- Change the sign when the parity is odd. -/
def flip (b : Bool) (x : F) : F := if b then -x else x

@[simp] theorem flip_false (x : F) : flip false x = x := rfl
theorem flip_true (x : F) : flip true x = -x := rfl

theorem flip_flip (a b : Bool) (x : F) : flip a (flip b x) = flip (a ^^ b) x := by
  cases a <;> cases b <;> simp [flip] <;> grind

theorem flip_mul (a : Bool) (x y : F) : flip a (x * y) = flip a x * y := by
  cases a <;> simp [flip] <;> grind

theorem mul_flip (a : Bool) (x y : F) : x * flip a y = flip a (x * y) := by
  cases a <;> simp [flip] <;> grind

theorem flip_add (a : Bool) (x y : F) : flip a (x + y) = flip a x + flip a y := by
  cases a <;> simp [flip] <;> grind

theorem flip_zero (a : Bool) : flip a (0 : F) = 0 := by cases a <;> simp [flip] <;> grind

theorem flip_inj {a : Bool} {x y : F} (h : flip a x = flip a y) : x = y := by
  have := congrArg (flip a) h
  simpa only [flip_flip, Bool.xor_self, flip_false] using this

theorem flip_lsum {ι : Type} (a : Bool) (l : List ι) (f : ι → F) :
    flip a (lsum l f) = lsum l fun i => flip a (f i) := by
  induction l with
  | nil => exact flip_zero a
  | cons i l ih => rw [lsum_cons, lsum_cons, flip_add, ih]

/-! ## The sign of a move -/

/-- Parity of the slot permutations of a move, over all vertices. The parity
at one vertex is that of the induced permutation of the three splits. -/
def parity (g : Move n) : Bool := odds (List.finRange n) g.odd

/-- The parity of the slot permutation at one vertex, by counting inversions. -/
def inversions (p : Fin 4 → Fin 4) : Bool :=
  decide (p 0 > p 1) ^^ decide (p 0 > p 2) ^^ decide (p 0 > p 3) ^^
    decide (p 1 > p 2) ^^ decide (p 1 > p 3) ^^ decide (p 2 > p 3)

private theorem odd_table : ∀ p q r s : Fin 4, [p, q, r, s].Nodup →
    (splitOf p r == splitOf p q + 2) = (decide (p > q) ^^ decide (p > r) ^^ decide (p > s) ^^
      decide (q > r) ^^ decide (q > s) ^^ decide (r > s)) := by decide +kernel

/-- The parity used below is the usual sign of the slot permutation. -/
theorem odd_inversions (g : Move n) (v : Fin n) : g.odd v = inversions (g.inside v) := by
  refine odd_table _ _ _ _ ?_
  have : ((List.finRange 4).map (g.inside v)).Nodup :=
    (List.nodup_finRange 4).map _ fun _ _ ne e => ne (g.inside_inj v e)
  exact this

theorem odd_mul (g h : Move n) (v : Fin n) : (g.mul h).odd v = (g.odd (h.on v) ^^ h.odd v) := by
  have e1 := g.turn_mul h v 1
  have e0 := g.turn_mul h v 0
  rw [(g.mul h).turn_affine v 1, e0, g.turn_affine _ (h.turn v 1), h.turn_affine v 1,
    g.turn_affine _ (h.turn v 0)] at e1
  generalize (g.mul h).odd v = a at *
  generalize g.odd (h.on v) = b at *
  generalize h.odd v = c at *
  generalize h.turn v 0 = s at *
  generalize g.turn (h.on v) 0 = t at *
  revert e1
  clear e0
  revert a b c s t
  decide +kernel

theorem parity_mul (g h : Move n) : parity (g.mul h) = (parity g ^^ parity h) := by
  rw [parity, odds_congr fun v _ => odd_mul g h v, odds_xor, parity, parity,
    ← odds_perm (finRange_perm fun _ _ => h.on_inj) g.odd, odds_map]

theorem parity_one : parity (Move.one n) = false := by
  have := parity_mul (Move.one n) (Move.one n)
  rw [show (Move.one n).mul (Move.one n) = Move.one n from Move.ext fun s => by simp,
    Bool.xor_self] at this
  exact this

theorem parity_inv (g : Move n) : parity g.inv = parity g := by
  have := parity_mul g.inv g
  rw [show g.inv.mul g = Move.one n from Move.ext fun s => by simp, parity_one] at this
  cases h : parity g <;> cases h' : parity g.inv <;> simp_all

/-! ## Signed invariants of one diagram -/

/-- Linear functionals on the contractions of curvature tensors along `M`.
The argument selects, at each vertex, which split of the slots is
antisymmetrised. The three splits obey the first Bianchi identity. -/
structure Riemann (M : Matching n) (f : (Fin n → Fin 3) → F) : Prop where
  bianchi : Bianchi f
  symm : ∀ (g : Aut M) (x : Fin n → Fin 3), f (g.val.carry x) = flip (parity g.val) (f x)

theorem riemann_subspace (M : Matching n) : Subspace (Riemann (F := F) M) where
  zero := ⟨fun _ _ => by grind, fun _ _ => (flip_zero _).symm⟩
  add hf hg := ⟨fun v x => by have := hf.bianchi v x; have := hg.bianchi v x; grind,
    fun g x => by rw [hf.symm, hg.symm, flip_add]⟩
  smul a _ hf := ⟨fun v x => by have := hf.bianchi v x; grind,
    fun g x => by rw [hf.symm, mul_flip]⟩

/-- Parity of the number of set digits. -/
def digits (n e : Nat) : Bool := odds (List.finRange n) fun v => e.testBit v

/-- Reverse the sign of the coefficients with odd digit count. -/
def twist (n : Nat) (c : Nat → F) (e : Nat) : F := flip (digits n e) (c e)

theorem twist_twist (c : Nat → F) : twist n (twist n c) = c := funext fun e => by
  rw [twist, twist, flip_flip, Bool.xor_self, flip_false]

theorem digits_pull {g : Move n} {e e' : Nat} (h : g.Pulls e e') :
    digits n e' = (digits n e ^^ parity g) := by
  rw [digits, odds_congr fun v _ => h v, odds_xor, digits, parity,
    ← odds_perm (finRange_perm fun _ _ => g.on_inj) fun v : Fin n => e.testBit v, odds_map]

theorem synth_flip (w : F) (a : Bool) (c : Nat → F) (x : Fin n → Fin 3) :
    synth w n (fun e => flip a (c e)) x = flip a (synth w n c x) := by
  rw [synth, synth, flip_lsum]
  exact lsum_congr fun e _ => (flip_mul _ _ _).symm

section Coefficients

variable {w : F} (hw : Root w)
include hw

/-- Coefficients after a move, when the images of the signs are known. -/
theorem synth_carry (g : Move n) {img : Fin (2 ^ n) → Fin (2 ^ n)}
    (pull : ∀ e, g.Pulls e.val (img e).val) (inj : Function.Injective img) {c d : Nat → F}
    (hd : ∀ e, d (img e).val = c e.val * rot w (g.shift e.val)) (x : Fin n → Fin 3) :
    synth w n c (g.carry x) = synth w n d x := by
  have list : List.range (2 ^ n) = (List.finRange (2 ^ n)).map Fin.val := by
    apply List.ext_getElem <;> simp
  rw [synth, synth, list, lsum_map, lsum_map,
    ← lsum_perm (finRange_perm inj) fun e => d e.val * rot w (phase n e.val x), lsum_map]
  refine lsum_congr fun e _ => ?_
  rw [g.phase_carry (pull e), rot_add hw, hd]
  grind

/-- The signed condition on a function is the unsigned one on its twist. -/
theorem synth_signed (g : Move n) {img : Fin (2 ^ n) → Fin (2 ^ n)}
    (pull : ∀ e, g.Pulls e.val (img e).val) (c : Nat → F) :
    (∀ x, synth w n c (g.carry x) = flip (parity g) (synth w n c x)) ↔
      ∀ e, twist n c (img e).val = twist n c e.val * rot w (g.shift e.val) := by
  have inj : Function.Injective img := fun a b h =>
    Fin.ext ((pull a).source (h ▸ pull b) a.isLt b.isLt)
  have signs (e : Fin (2 ^ n)) :
      (twist n c (img e).val = twist n c e.val * rot w (g.shift e.val)) ↔
        flip (parity g) (c (img e).val) = c e.val * rot w (g.shift e.val) := by
    rw [twist, twist, digits_pull (pull e), ← flip_flip, ← flip_mul]
    exact ⟨flip_inj, congrArg _⟩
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
    rw [signs, ← hd e]
    refine synth_inj hw n (c := fun e => flip (parity g) (c e)) (fun x => ?_) _ (img e).isLt
    rw [synth_flip, ← h x, synth_carry hw g pull inj hd]
  · intro h x
    rw [synth_carry hw g pull inj (d := fun e => flip (parity g) (c e)) (fun e => (signs e).mp (h e)),
      synth_flip]

omit [Field F] hw in
/-- The images of all signs under a move. -/
theorem images (g : Move n) :
    ∃ img : Fin (2 ^ n) → Fin (2 ^ n), ∀ e, g.Pulls e.val (img e).val := by
  have h (e : Fin (2 ^ n)) : ∃ u : Fin (2 ^ n), g.Pulls e.val u.val := by
    obtain ⟨u, _, lt, pull⟩ := build_spec g n (Nat.le_refl n) e
    exact ⟨⟨u, lt⟩, pull⟩
  exact ⟨fun e => Classical.choose (h e), fun e => Classical.choose_spec (h e)⟩

/-- Twisting the coefficients exchanges the two conventions. -/
theorem riemann_twist (M : Matching n) (c : Nat → F) :
    Riemann M (synth w n (twist n c)) ↔ Curvature M (synth w n c) := by
  have same (g : Aut M) : (∀ x, synth w n (twist n c) (g.val.carry x) =
      flip (parity g.val) (synth w n (twist n c) x)) ↔
      ∀ x, synth w n c (g.val.carry x) = synth w n c x := by
    obtain ⟨img, pull⟩ := images g.val
    rw [synth_signed hw g.val pull, synth_invariant hw g.val pull, twist_twist]
  exact ⟨fun h => ⟨synth_bianchi hw n _, fun g => (same g).mp (h.symm g)⟩,
    fun h => ⟨synth_bianchi hw n _, fun g => (same g).mpr (h.symm g)⟩⟩

/-- Both conventions give spaces of the same dimension. -/
theorem riemann_dim {M : Matching n} {d : Nat} (h : HasDim (Curvature (F := F) M) d) :
    HasDim (Riemann (F := F) M) d := by
  let read (f : (Fin n → Fin 3) → F) (e : Nat) : F := ((3 : F) ^ n)⁻¹ * analyse w n e f
  let swap (f : (Fin n → Fin 3) → F) : (Fin n → Fin 3) → F := synth w n (twist n (read f))
  have back {f : (Fin n → Fin 3) → F} (hf : Bianchi f) : synth w n (read f) = f :=
    funext fun x => (synth_analyse hw n hf x).symm
  have twice {f : (Fin n → Fin 3) → F} (hf : Bianchi f) : swap (swap f) = f := by
    refine Eq.trans (funext fun x => ?_) (back hf)
    refine lsum_congr fun e he => ?_
    have := Field.mul_inv_cancel (three_pow_ne_zero hw n)
    have e1 : read (swap f) e = twist n (read f) e := by
      simp only [read, swap, analyse_synth hw n _ (List.mem_range.mp he)]
      grind
    rw [twist, e1, ← twist, twist_twist]
  have linear (x : Fin n → Fin 3) : Linear fun f => swap f x := by
    have := linear_lsum (List.range (2 ^ n))
      (fun e => flip (digits n e) (((3 : F) ^ n)⁻¹) * rot w (phase n e x))
      (t := fun e f => analyse w n e f)
      fun e => linear_sum (choices n) (fun x => rot w (-phase n e x)) fun x => x
    refine cast (congrArg Linear (funext fun f => lsum_congr fun e _ => ?_)) this
    simp only [twist, read, flip_mul]
    grind
  refine transfer (curvature_subspace M) linear (fun f hf => ?_) (fun f hf => ?_)
    (fun f hf => twice hf.bianchi) (fun f hf => twice hf.bianchi) h
  · rw [riemann_twist hw, back hf.bianchi]
    exact hf
  · have : Riemann M (synth w n (twist n (twist n (read f)))) := by
      rw [twist_twist, back hf.bianchi]
      exact hf
    exact (riemann_twist hw M _).mp this

end Coefficients

/-- A function over the larger field is signed invariant iff both rational
components are. -/
theorem riemann_split (M : Matching n) (f : (Fin n → Fin 3) → Eis) :
    Riemann M f ↔ Riemann M (fun x => (f x).re) ∧ Riemann M (fun x => (f x).im) := by
  have re (b : Bool) (z : Eis) : (flip b z).re = flip b z.re := by cases b <;> rfl
  have im (b : Bool) (z : Eis) : (flip b z).im = flip b z.im := by cases b <;> rfl
  constructor
  · intro hf
    exact ⟨⟨fun v x => congrArg Eis.re (hf.bianchi v x),
        fun g x => (congrArg Eis.re (hf.symm g x)).trans (re _ _)⟩,
      ⟨fun v x => congrArg Eis.im (hf.bianchi v x),
        fun g x => (congrArg Eis.im (hf.symm g x)).trans (im _ _)⟩⟩
  · rintro ⟨hr, hi⟩
    exact ⟨fun v x => Eis.ext (hr.bianchi v x) (hi.bianchi v x),
      fun g x => Eis.ext ((hr.symm g x).trans (re _ _).symm) ((hi.symm g x).trans (im _ _).symm)⟩

/-- The signed rational space has the dimension that the atlas checker verifies. -/
theorem riemann_rational {M : Matching n} {d : Nat} (h : HasDim (Curvature (F := Eis) M) d) :
    HasDim (Riemann (F := Rat) M) d := by
  obtain ⟨l, all⟩ := all_choices n
  exact Eis.descend (riemann_subspace M) (riemann_subspace M) (riemann_split M) all
    (riemann_dim ⟨Eis.omega_spec, Eis.three_ne_zero⟩ h)

end Canon.Quartic.Compact
