import Canon.Quartic.OrdinaryAtlas

/-!
# Probing a single curvature identity with checked Fourier labels

Every live root carries a signed invariant function. Conversely every
such function is a linear combination of these probes. Both directions
hold over the exact quadratic field used in the quartic checker.
-/

namespace Canon.Glued

open Lean.Grind QuarticCheck Quartic.Compact

abbrev Choice (n : Nat) := Fin n → Fin 3

variable {n : Nat} {M : Matching n} {S : List (Aut M)} {L : Labels (2 ^ n)}

/-- Characters with the same live root. -/
def members (L : Labels (2 ^ n)) (r : Fin (2 ^ n)) :=
  (List.finRange (2 ^ n)).filter fun e => L.lab e / 3 == r.val

/-- Only the frequencies of this orbit enter its probe. -/
def evaluate (L : Labels (2 ^ n)) (es : List (Fin (2 ^ n))) (x : Choice n) : Eis :=
  lsum es fun e =>
    flip (digits n e.val) (pow3 Eis.omega (L.lab e)) * rot Eis.omega (phase n e.val x)

def probe (L : Labels (2 ^ n)) (r : Fin (2 ^ n)) : Choice n → Eis := evaluate L (members L r)

private theorem filter_sum {ι : Type} (l : List ι) (p : ι → Bool) (f : ι → Eis) :
    lsum (l.filter p) f = lsum l (fun i => if p i then f i else 0) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.filter_cons, lsum_cons]
    split <;> simp only [lsum_cons, ih] <;> grind

private theorem as_fins (k : Nat) : List.range k = (List.finRange k).map Fin.val := by
  apply List.ext_getElem <;> simp

theorem probe_eq (L : Labels (2 ^ n)) (r : Fin (2 ^ n)) :
    probe L r = synth Eis.omega n (twist n (orbit Eis.omega L r.val)) := by
  funext x
  rw [probe, evaluate, members, filter_sum, synth, as_fins, lsum_map]
  refine lsum_congr fun e _ => ?_
  simp only [twist, orbit, dite_eq_left e.isLt, beq_iff_eq]
  split
  · rfl
  · rw [flip_zero]; grind

private theorem root_coeff {c : Nat → Eis} (sound : Sound Eis.omega (twist n c) L)
    (ok : consistent (S.map fun g => table g.val) L = true) (e : Fin (2 ^ n)) :
    c e.val = lsum (List.finRange (2 ^ n)) fun r =>
      (if alive L r then twist n c r.val else 0) *
        twist n (orbit Eis.omega L r.val) e.val := by
  obtain ⟨r, hr, leader⟩ := root_of ok e
  have off (i : Fin (2 ^ n)) (_ : i ∈ List.finRange (2 ^ n)) (ne : i ≠ r) :
      (if alive L i then twist n c i.val else 0) *
        twist n (orbit Eis.omega L i.val) e.val = 0 := by
    have diff : L.lab e / 3 ≠ i.val := fun h => ne (Fin.ext (h.symm.trans hr.symm))
    simp only [twist, orbit, dite_eq_left e.isLt, ite_eq_right diff, flip_zero]
    grind
  rw [lsum_single (List.nodup_finRange _) (List.mem_finRange r) off]
  have root : (if alive L r then twist n c r.val else 0) = twist n c r.val := by
    cases kill : L.dead r
    · simp [alive, leader, kill]
    · simp [alive, leader, kill, sound.dead r kill]
  rw [root, show twist n (orbit Eis.omega L r.val) e.val =
      flip (digits n e.val) (pow3 Eis.omega (L.lab e)) from by
    rw [twist, orbit, dite_eq_left e.isLt, ite_eq_left hr.symm],
    mul_flip, hr, ← sound.seen e (label_bound ok e), twist, Quartic.Compact.flip_flip, Bool.xor_self, flip_false]

/-- Every solution of the signed symmetry and Bianchi equations has a
decomposition along the live roots, regardless of the discovery order. -/
theorem probes_span {f : Choice n → Eis} (hf : Riemann M f)
    (ok : consistent (S.map fun g => table g.val) (label (S.map fun g => table g.val)) = true) :
    let L := label (S.map fun g => table g.val)
    ∃ a : Fin (2 ^ n) → Eis, (∀ r, alive L r = false → a r = 0) ∧
      f = fun x => lsum (List.finRange (2 ^ n)) fun r => a r * probe L r x := by
  let L := label (S.map fun g => table g.val)
  have hw : Root Eis.omega := ⟨Eis.omega_spec, Eis.three_ne_zero⟩
  obtain ⟨c, hc⟩ := synth_onto hw n hf.bianchi
  have type : Riemann M (synth Eis.omega n c) := funext hc ▸ hf
  have sound := signed_sound hw S type
  refine ⟨fun r => if alive L r then twist n c r.val else 0, fun r h => by simp only [L, h, Bool.false_eq_true, ite_false],
    funext fun x => ?_⟩
  rw [hc, synth, as_fins, lsum_map]
  simp only [probe_eq, synth, as_fins, lsum_map, ← lsum_mul]
  rw [lsum_comm]
  refine lsum_congr fun e _ => ?_
  have val := root_coeff sound ok e
  rw [val]
  rw [show ∀ (u v : Eis), u * v = v * u from fun _ _ => by grind, ← lsum_mul]
  exact lsum_congr fun _ _ => by grind

/-- Testing a linear identity on the live probes is necessary and sufficient. -/
def probes (L : Labels (2 ^ n)) (test : (Choice n → Eis) → Eis) : Bool :=
  allFin (2 ^ n) fun r =>
    if alive L r then
      let z := test (evaluate L (members L r))
      z.re == 0 && z.im == 0
    else true

theorem probes_iff (gen : ∀ g : Aut M, Gen S g)
    (ok : consistent (S.map fun g => table g.val) (label (S.map fun g => table g.val)) = true)
    {test : (Choice n → Eis) → Eis} (linear : Linear test) :
    probes (label (S.map fun g => table g.val)) test = true ↔
      ∀ f, Riemann M f → test f = 0 := by
  let L := label (S.map fun g => table g.val)
  rw [probes, allFin_iff]
  constructor
  · intro pass f hf
    obtain ⟨a, dead, h⟩ := probes_span hf ok
    rw [h, linear.sum]
    refine lsum_eq_zero fun r _ => ?_
    have p := pass r
    cases live : alive L r
    · rw [dead r live]; grind
    · rw [ite_eq_left live] at p
      have z : test (probe L r) = 0 :=
        Eis.ext (beq_iff_eq.mp (Bool.and_eq_true_iff.mp p).1)
          (beq_iff_eq.mp (Bool.and_eq_true_iff.mp p).2)
      rw [z]; grind
  · intro equal r
    split
    · rename_i live
      have p := orbit_riemann ⟨Eis.omega_spec, Eis.three_ne_zero⟩ gen ok live
      rw [← probe_eq] at p
      have z := equal _ p
      change ((test (probe L r)).re == 0 && (test (probe L r)).im == 0) = true
      rw [z]
      rfl
    · rfl

end Canon.Glued
