import Canon.QuarticCheck.Linear
import Canon.QuarticCheck.Slots

/-!
# Colours that do not depend on the labelling

Iterate a hash of the neighbouring colours, after marking a vertex or a list
of slots. The proofs use only that every step commutes with relabelling. A hash
collision can make two colours equal and cannot make equal colours differ.
Thus different colours always prove inequivalence.
-/

namespace Canon.QuarticCheck

open Matching

variable {n : Nat}

/-! ## The computation -/

/-- A fixed scrambling function. No property of it enters the proofs. -/
@[inline] def mix (a b : UInt64) : UInt64 :=
  let x := (a ^^^ (b <<< 29 ||| b >>> 35)) * 0x9E3779B97F4A7C15 + b
  let x := (x ^^^ (x >>> 32)) * 0xD6E8FEB86659FD93
  x ^^^ (x >>> 29)

@[inline] def blockSum (f : Fin 4 → UInt64) : UInt64 := f 0 + f 1 + f 2 + f 3

@[inline] def sumFin (n : Nat) (f : Fin n → UInt64) : UInt64 :=
  Fin.foldl n (fun a i => a + f i) 0

/-- The vertex at the far end of each slot. -/
def ends (M : Matching n) : Vector (Fin n) (4 * n) := tab fun s => vertex (M s)

/-- The multiplicity of the edge at a slot, with loops marked separately. -/
def kind (t : Vector (Fin n) (4 * n)) : Vector UInt64 (4 * n) := tab fun s =>
  let v := vertex s
  let u := t s
  let k := blockSum fun i => if t (slot v i) = u then 1 else 0
  if t s = vertex s then k + 8 else k

/-- What a slot contributes to the next colour of its vertex. -/
@[inline] def look (t : Vector (Fin n) (4 * n)) (e : Vector UInt64 (4 * n)) (c : Vector UInt64 n)
    (s : Slot n) : UInt64 := mix (e s) (c (t s))

/-- One round of neighbourhood hashing with fixed slot colours `e`. -/
def round (t : Vector (Fin n) (4 * n)) (e : Vector UInt64 (4 * n)) (c : Vector UInt64 n) :
    Vector UInt64 n :=
  tab fun v => mix (c v) (look t e c (slot v 0) + look t e c (slot v 1) + look t e c (slot v 2) +
    look t e c (slot v 3))

/-- Enough rounds to separate the slots in practice. The proofs allow any number. -/
def rounds (n : Nat) : Nat := n / 2 + 2

def refine (t : Vector (Fin n) (4 * n)) (e : Vector UInt64 (4 * n)) :
    Nat → Vector UInt64 n → Vector UInt64 n
  | 0, c => c
  | r + 1, c => refine t e r (round t e c)

/-- Mark one vertex, refine, and record what its four slots see. -/
def view (t : Vector (Fin n) (4 * n)) (k : Vector UInt64 (4 * n)) (w : Fin n) :
    Vector UInt64 4 :=
  let c := refine t k (rounds n) (tab fun v => if v = w then 1 else 0)
  let f := mix (c w) (sumFin n fun v => mix (c v) 1)
  tab fun i => mix (mix f (k (slot w i))) (c (t (slot w i)))

/-- The view from every vertex in turn, as a colour on slots. -/
def strong (t : Vector (Fin n) (4 * n)) : Vector UInt64 (4 * n) :=
  let k := kind t
  let rows : Vector (Vector UInt64 4) n := tab (view t k)
  tab fun s => rows (vertex s) (place s)

/-- Combine the strong slot colours of a diagram. -/
def total (d : Vector UInt64 (4 * n)) : UInt64 := sumFin (4 * n) fun s => mix (d s) 1

def fingerprint (M : Matching n) : UInt64 := total (strong (ends M))

/-- Later entries of the list were marked first. -/
def mark : List (Slot n) → Slot n → UInt64
  | [], _ => 0
  | b :: p, s => if s = b then UInt64.ofNat (p.length + 1) else mark p s

/-- Combine the marks at the two ends of every edge. -/
def marked (M : Matching n) (d : Vector UInt64 (4 * n)) (p : List (Slot n)) :
    Vector UInt64 (4 * n) :=
  let c : Vector UInt64 (4 * n) := tab fun s => mix (d s) (mark p s)
  tab fun s => mix (c s) (c (M s))

/-- Slot colours after marking the slots `p` one after another. -/
def colour (M : Matching n) (t : Vector (Fin n) (4 * n)) (d : Vector UInt64 (4 * n))
    (p : List (Slot n)) : Vector UInt64 (4 * n) :=
  let e := marked M d p
  let x := refine t e (rounds n) (tab fun _ => 0)
  tab fun s => mix (mix (e s) (x (vertex s))) (x (t s))

/-! ## Relabelling -/

theorem blockSum_eq (f : Fin 4 → UInt64) : blockSum f = lsum (List.finRange 4) f := by
  simp only [blockSum, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    lsum_cons, lsum_nil]
  change f 0 + f 1 + f 2 + f 3 = f 0 + (f 1 + (f 2 + (f 3 + 0)))
  grind

theorem sumFin_eq (n : Nat) (f : Fin n → UInt64) : sumFin n f = lsum (List.finRange n) f := by
  have key (l : List (Fin n)) (a : UInt64) :
      l.foldl (fun a i => a + f i) a = a + lsum l f := by
    induction l generalizing a with
    | nil => simp only [List.foldl_nil, lsum_nil]; grind
    | cons i l ih => simp only [List.foldl_cons, lsum_cons, ih]; grind
  rw [sumFin, Fin.foldl_eq_finRange_foldl, key]
  grind

private theorem lsum_moved {m : Nat} {e : Fin m → Fin m} (inj : Function.Injective e)
    {f g : Fin m → UInt64} (h : ∀ i, g (e i) = f i) :
    lsum (List.finRange m) g = lsum (List.finRange m) f := by
  rw [← lsum_perm (finRange_perm inj), lsum_map]
  exact lsum_congr fun i _ => h i

theorem sumFin_moved {m : Nat} {e : Fin m → Fin m} (inj : Function.Injective e)
    {f g : Fin m → UInt64} (h : ∀ i, g (e i) = f i) : sumFin m g = sumFin m f := by
  rw [sumFin_eq, sumFin_eq, lsum_moved inj h]

/-- A sum over the slots of a vertex can be taken at its image. -/
theorem blockSum_moved (g : Move n) (v : Fin n) {f f' : Slot n → UInt64}
    (h : ∀ s, f' (g s) = f s) :
    (blockSum fun i => f' (slot (g.on v) i)) = blockSum fun i => f (slot v i) := by
  rw [blockSum_eq, blockSum_eq]
  exact lsum_moved (g.inside_inj v) fun i => by rw [← g.apply_slot, h]

section Moved

variable {g : Move n} {M N : Matching n} (hg : Maps g M N)
include hg

theorem ends_moved (s : Slot n) : ends N (g s) = g.on (ends M s) := by
  rw [ends, ends, tab_apply, tab_apply, hg, Move.vertex_apply]

theorem kind_moved (s : Slot n) : kind (ends N) (g s) = kind (ends M) s := by
  have on_eq (v w : Fin n) : g.on v = g.on w ↔ v = w := ⟨g.on_inj, congrArg _⟩
  simp only [kind, tab_apply, ends_moved hg, Move.vertex_apply, on_eq]
  rw [blockSum_moved g (vertex s) (f := fun u => if ends M u = ends M s then 1 else 0)
    (f' := fun u => if ends N u = g.on (ends M s) then 1 else 0)]
  intro u
  simp only [ends_moved hg, on_eq]

theorem round_moved {e e' : Vector UInt64 (4 * n)} (he : ∀ s, e' (g s) = e s)
    {c c' : Vector UInt64 n} (hc : ∀ v, c' (g.on v) = c v) (v : Fin n) :
    round (ends N) e' c' (g.on v) = round (ends M) e c v := by
  rw [round, round, tab_apply, tab_apply, hc]
  exact congrArg _ (blockSum_moved g v (f := look (ends M) e c) (f' := look (ends N) e' c')
    fun s => by rw [look, look, ends_moved hg, hc, he])

theorem refine_moved {e e' : Vector UInt64 (4 * n)} (he : ∀ s, e' (g s) = e s) (r : Nat)
    {c c' : Vector UInt64 n} (hc : ∀ v, c' (g.on v) = c v) (v : Fin n) :
    refine (ends N) e' r c' (g.on v) = refine (ends M) e r c v := by
  induction r generalizing c c' with
  | zero => exact hc v
  | succ r ih => exact ih (round_moved hg he hc)

theorem strong_moved (s : Slot n) : strong (ends N) (g s) = strong (ends M) s := by
  have on_eq (v w : Fin n) : g.on v = g.on w ↔ v = w := ⟨g.on_inj, congrArg _⟩
  have hk := kind_moved hg
  have hr (w : Fin n) := refine_moved hg hk (rounds n)
    (c := tab fun v => if v = w then 1 else 0)
    (c' := tab fun v => if v = g.on w then 1 else 0)
    fun v => by simp only [tab_apply, on_eq]
  have hsum (w : Fin n) := sumFin_moved (e := g.on) (fun _ _ => g.on_inj)
    (f := fun v => mix (refine (ends M) (kind (ends M)) (rounds n) (tab fun v => if v = w then 1 else 0) v) 1)
    (g := fun v => mix (refine (ends N) (kind (ends N)) (rounds n)
      (tab fun v => if v = g.on w then 1 else 0) v) 1)
    fun v => congrArg (mix · 1) (hr w v)
  simp only [strong, view, tab_apply, Move.vertex_apply, slot_eta, hk, ends_moved hg, hr]
  rw [hsum]

/-- Equivalent diagrams have the same fingerprint. -/
theorem fingerprint_moved : fingerprint N = fingerprint M := by
  rw [fingerprint, fingerprint, total, total]
  exact sumFin_moved (fun _ _ => g.inj) fun s => by rw [strong_moved hg]

omit hg in
theorem mark_moved (p : List (Slot n)) (s : Slot n) : mark (p.map fun s => g s) (g s) = mark p s := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    have : g s = g b ↔ s = b := ⟨g.inj, congrArg _⟩
    simp only [List.map_cons, mark, List.length_map, this, ih]

theorem marked_moved {d d' : Vector UInt64 (4 * n)} (hd : ∀ s, d' (g s) = d s)
    (p : List (Slot n)) (s : Slot n) :
    marked N d' (p.map fun s => g s) (g s) = marked M d p s := by
  simp only [marked, tab_apply, hg s, hd, mark_moved]

theorem colour_moved {d d' : Vector UInt64 (4 * n)} (hd : ∀ s, d' (g s) = d s)
    (p : List (Slot n)) (s : Slot n) :
    colour N (ends N) d' (p.map fun s => g s) (g s) = colour M (ends M) d p s := by
  have he := marked_moved hg hd p
  have hr := refine_moved hg he (rounds n) (c := tab fun _ => 0) (c' := tab fun _ => 0) fun v => by
    simp only [tab_apply]
  simp only [colour]
  rw [tab_apply, tab_apply, he, Move.vertex_apply, ends_moved hg, hr, hr]

end Moved

/-- Different fingerprints exclude every relabelling. -/
theorem not_same {M N : Matching n} (h : fingerprint M ≠ fingerprint N) : ¬ Same M N :=
  fun ⟨_, hg⟩ => h (fingerprint_moved hg).symm

/-- A symmetry fixing the marked slots preserves the colour of every slot. -/
theorem colour_fixed {M : Matching n} (g : Aut M) {p : List (Slot n)}
    (fix : ∀ b ∈ p, g.val b = b) (s : Slot n) :
    colour M (ends M) (strong (ends M)) p (g.val s) = colour M (ends M) (strong (ends M)) p s := by
  have e : p.map (fun s => g.val s) = p :=
    (List.map_congr_left fix).trans (List.map_id p)
  have := colour_moved g.property (strong_moved g.property) p s
  rwa [e] at this

end Canon.QuarticCheck
