import Canon.Quartic.Signed

/-!
# What accepted labels say about signed functions

The coefficients of a signed invariant function follow the labels after the
twist. Each live root carries one invariant function over the field with a
cube root of unity. The coefficients of a rational function at complementary
frequencies are conjugate.
-/

namespace Canon.Quartic.Compact

open Lean.Grind Canon.QuarticCheck
open Matching

variable {n : Nat}

/-! ## Reading the checks -/

/-- Every label refers to a root that is labelled by itself. -/
theorem root_of {N : Nat} {Ts : List (Vector Nat N)} {L : Labels N} (ok : consistent Ts L = true)
    (e : Fin N) : ∃ r : Fin N, r.val = L.lab e / 3 ∧ L.lab r = 3 * r.val := by
  rw [consistent, Bool.and_eq_true, allFin_iff] at ok
  have := ok.1 e
  dsimp only at this
  split at this
  · rename_i h
    exact ⟨⟨_, h⟩, rfl, by simpa using this⟩
  · cases this

theorem label_bound {N : Nat} {Ts : List (Vector Nat N)} {L : Labels N}
    (ok : consistent Ts L = true) (e : Fin N) : L.lab e < 3 * N := by
  obtain ⟨r, hr, _⟩ := root_of ok e
  have := r.isLt
  omega

/-- One table entry gives an image and an exponent. -/
theorem table_spec (g : Move n) : ∃ img : Fin (2 ^ n) → Fin (2 ^ n), ∀ e,
    table g e / 4 = (img e).val ∧ Fin.ofNat 3 (table g e % 4) = g.shift e.val ∧
      g.Pulls e.val (img e).val := by
  have h (e : Fin (2 ^ n)) : ∃ u : Fin (2 ^ n), table g e / 4 = u.val ∧
      Fin.ofNat 3 (table g e % 4) = g.shift e.val ∧ g.Pulls e.val u.val := by
    obtain ⟨u, h, lt, pull⟩ := build_spec g n (Nat.le_refl n) e
    rw [show table g e = _ from h]
    refine ⟨⟨u, lt⟩, pack_div _ _, ?_, pull⟩
    rw [pack_mod]
    exact Fin.ext (Nat.mod_eq_of_lt (g.shift e.val).isLt)
  exact ⟨fun e => Classical.choose (h e), fun e => Classical.choose_spec (h e)⟩

section Field

variable {F : Type} [Field F] {w : F} (hw : Root w)
include hw

/-- The twisted coefficients of a signed function agree with every label. -/
theorem signed_sound {M : Matching n} (S : List (Aut M)) {c : Nat → F}
    (h : Riemann M (synth w n c)) :
    Sound w (twist n c) (label (S.map fun g => table g.val)) := by
  refine label_sound hw fun T hT e => ?_
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp hT
  obtain ⟨img, spec⟩ := table_spec g.val
  rw [(spec e).1, pow3, (spec e).2.1]
  exact (synth_signed hw g.val (img := img) (fun e => (spec e).2.2) c).mp (h.symm g) e

/-- The coefficients on the orbit of `r`, with the exponents of the labels. -/
def orbit (w : F) (L : Labels (2 ^ n)) (r e : Nat) : F :=
  if h : e < 2 ^ n then if L.lab ⟨e, h⟩ / 3 = r then pow3 w (L.lab ⟨e, h⟩) else 0 else 0

/-- Every live root carries a signed invariant function. -/
theorem orbit_riemann {M : Matching n} {S : List (Aut M)} (gen : ∀ g : Aut M, Gen S g)
    {L : Labels (2 ^ n)} (ok : consistent (S.map fun g => table g.val) L = true)
    {r : Fin (2 ^ n)} (live : alive L r = true) :
    Riemann M (synth w n (twist n (orbit w L r.val))) := by
  rw [riemann_twist hw]
  refine ⟨synth_bianchi hw n _, fun g => symm_of_gen (S := S) (fun g hg => ?_) (gen g)⟩
  obtain ⟨img, spec⟩ := table_spec g.val
  refine (synth_invariant hw g.val (img := img) (fun e => (spec e).2.2) _).mpr fun e => ?_
  rw [consistent, Bool.and_eq_true, List.all_eq_true] at ok
  have := allFin_iff.mp (ok.2 (table g.val) (List.mem_map.mpr ⟨g, hg, rfl⟩)) e
  dsimp only at this
  split at this
  · rename_i h
    have at' : (⟨table g.val e / 4, h⟩ : Fin (2 ^ n)) = img e := Fin.ext (spec e).1
    rw [at', Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at this
    have same : L.lab (img e) / 3 = L.lab e / 3 := by omega
    simp only [orbit, dite_eq_left (img e).isLt, dite_eq_left e.isLt, same]
    by_cases er : L.lab e / 3 = r.val
    · rw [ite_eq_left er, ite_eq_left er]
      rcases this with h | h
      · rw [h, ← (spec e).2.1, ← pow3, ← pow3_add hw, ← pow3_mod,
          show (3 * (L.lab e / 3) + (L.lab e % 3 + table g.val e % 4) % 3) % 3 =
            (L.lab e + table g.val e % 4) % 3 by omega, pow3_mod]
      · have dead := h.2
        rw [er, deadAt, dite_eq_left r.isLt] at dead
        rw [alive, Bool.and_eq_true, dead] at live
        cases live.2
    · rw [ite_eq_right er, ite_eq_right er]
      grind
  · cases this

end Field

/-! ## Rational functions -/

/-- The other embedding of the field. -/
def conj (z : Eis) : Eis := ⟨z.re - z.im, -z.im⟩

def trace (z : Eis) : Rat := 2 * z.re - z.im

theorem conj_add (x y : Eis) : conj (x + y) = conj x + conj y := by
  apply Eis.ext <;> simp [conj] <;> grind

theorem conj_zero : conj 0 = 0 := by ext <;> simp [conj] <;> grind

theorem conj_eq_zero {z : Eis} (h : conj z = 0) : z = 0 := by
  have h1 : z.re - z.im = 0 := congrArg Eis.re h
  have h2 : -z.im = 0 := congrArg Eis.im h
  apply Eis.ext <;> simp <;> grind

theorem trace_add (x y : Eis) : trace (x + y) = trace x + trace y := by
  simp [trace]; grind

theorem trace_zero : trace 0 = 0 := by simp [trace]; grind

/-- Traces against one and `ω` separate the field. -/
theorem trace_free {z : Eis} (h : trace z = 0) (h' : trace (Eis.omega * z) = 0) : z = 0 := by
  simp only [trace, Eis.re_mul, Eis.im_mul, Eis.omega] at h h'
  apply Eis.ext <;> simp <;> grind

open Eis (ofRat omega)

/-- The unnormalised coefficient of a rational function. -/
def spectrum (n : Nat) (f : (Fin n → Fin 3) → Rat) (e : Nat) : Eis :=
  analyse omega n e fun x => ofRat (f x)

theorem rot_conj (a : Fin 3) : conj (rot omega a) = rot omega (-a) := by
  match a with
  | 0 | 1 | 2 =>
    apply Eis.ext <;> simp [rot, omega, conj] <;> decide +kernel

/-- Complementary frequencies have conjugate coefficients. -/
theorem spectrum_conj (f : (Fin n → Fin 3) → Rat) {e : Nat} (he : e < 2 ^ n) :
    spectrum n f (2 ^ n - 1 - e) = conj (spectrum n f e) := by
  have sum (l : List (Fin n → Fin 3)) (g : (Fin n → Fin 3) → Eis) :
      conj (lsum l g) = lsum l fun x => conj (g x) := by
    induction l with
    | nil => exact conj_zero
    | cons x l ih => rw [lsum_cons, lsum_cons, conj_add, ih]
  rw [spectrum, spectrum, analyse, analyse, sum]
  refine lsum_congr fun x _ => ?_
  rw [phase_complement e he, ← rot_conj]
  apply Eis.ext <;> simp [conj, ofRat] <;> grind

/-- The coefficients of a signed rational function, up to a common factor,
form a signed function. -/
theorem spectrum_riemann {M : Matching n} {f : (Fin n → Fin 3) → Rat} (hf : Riemann M f) :
    Riemann M (synth omega n (spectrum n f)) ∧
      ∀ x, synth omega n (spectrum n f) x = 3 ^ n * ofRat (f x) := by
  have hw : Root omega := ⟨Eis.omega_spec, Eis.three_ne_zero⟩
  have big : Riemann M fun x => ofRat (f x) :=
    (riemann_split M _).mpr ⟨hf, (riemann_subspace M).zero⟩
  have value (x : Fin n → Fin 3) : synth omega n (spectrum n f) x = 3 ^ n * ofRat (f x) := by
    rw [synth_analyse hw n big.bianchi x, synth, synth, ← lsum_mul]
    refine lsum_congr fun e _ => ?_
    have := Field.mul_inv_cancel (three_pow_ne_zero hw n)
    rw [spectrum]
    grind
  refine ⟨?_, value⟩
  rw [show synth omega n (spectrum n f) = fun x => 3 ^ n * ofRat (f x) from funext value]
  exact (riemann_subspace M).smul _ big

/-- A rational function without coefficients is zero. -/
theorem spectrum_zero {M : Matching n} {f : (Fin n → Fin 3) → Rat} (hf : Riemann M f)
    (h : ∀ e, e < 2 ^ n → spectrum n f e = 0) (x : Fin n → Fin 3) : f x = 0 := by
  have hw : Root omega := ⟨Eis.omega_spec, Eis.three_ne_zero⟩
  have e1 := (spectrum_riemann hf).2 x
  rw [synth, lsum_eq_zero fun e he => by rw [h e (List.mem_range.mp he)]; grind] at e1
  rcases Field.of_mul_eq_zero e1.symm with h | h
  · exact absurd h (three_pow_ne_zero hw n)
  · exact congrArg Eis.re h

theorem digits_complement {e : Nat} (he : e < 2 ^ n) :
    digits n (2 ^ n - 1 - e) = (digits n e ^^ (n % 2 == 1)) := by
  have ones (k : Nat) : odds (List.finRange k) (fun _ => true) = (k % 2 == 1) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.finRange_succ, odds_cons, odds_map, ih]
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h, Nat.add_mod]
  rw [digits, digits, ← ones, ← odds_xor]
  refine odds_congr fun v _ => ?_
  rw [show 2 ^ n - 1 - e = 2 ^ n - (e + 1) by omega, Nat.testBit_two_pow_sub_succ he]
  simp [v.isLt]

end Canon.Quartic.Compact
