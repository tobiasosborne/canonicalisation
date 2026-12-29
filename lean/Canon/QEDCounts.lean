import Canon.QEDCountsBridge
import Canon.QEDCountsLoops

/-!
# Exact numbers of QED diagrams

* `flow_card` counts the fermion lines and closed loops of labelled vertices,
  and `photon_card` counts the photon edges.
* `Fermion.flavours_card` relates the number of flavours to closed loops.
* `component_sum` splits a contraction into the component of one leg and the
  rest. `source_recurrence` and `photon_recurrence` are its numerical form.
* `unlabelled` divides by the names of the vertices.
* `Contraction.proper_iff`, `Net.branch_single`, `Net.branch_eq`,
  `Contraction.photon_of_legless` and `Contraction.no_tadpole` describe the
  bridges of a connected diagram.
* `solves_exact` accepts a table of connected counts if it satisfies the
  recurrences. The tables below are checked by the kernel.
-/

namespace Canon.QEDCounts

open CycleSymmetry (factorial)

variable {k : Nat} {rule : Rule}

/-! ## Checking a table -/

/-- All contractions, from the product formula. -/
def known (rule : Rule) (flavours n i o p : Nat) : Int :=
  if i = o then fermions rule flavours i n * photons n p else 0

theorem known_eq (n i o p : Nat) : allCount rule k n i o p = known rule (k + 1) n i o p := by
  rw [known]
  split
  · next h => subst h; exact allCount_eq n i p
  · next h => exact allCount_ne h n p

/-- A table with entries for `n` vertices, `f` electron lines and `p` photons. -/
abbrev Table := Nat → Nat → Nat → Int

/-- The table as a function of all legs. -/
def charged (t : Table) (n i o p : Nat) : Int := if i = o then t n i p else 0

/-- The sum over components of the first leg, for given connected counts. -/
def assembled (known connected : Nat → Nat → Nat → Nat → Int) (n : Nat) : Nat → Nat → Int
  | f + 1, p => sizes n fun a b => sizes f fun c d => sizes (f + 1) fun e g => sizes p fun h j =>
      connected a (c + 1) e h * known b d g j
  | 0, p + 1 => sizes n fun a b => sizes 0 fun c d => sizes 0 fun e g => sizes p fun h j =>
      connected a c e (h + 1) * known b d g j
  | 0, 0 => known n 0 0 0

/-- The table satisfies the recurrences within the given bounds. -/
def Solves (rule : Rule) (flavours : Nat) (t : Table) (top lines legs : Nat) : Prop :=
  ∀ n ≤ top, ∀ f ≤ lines, ∀ p ≤ legs,
    known rule flavours n f f p = assembled (known rule flavours) (charged t) n f p

instance (rule : Rule) (flavours : Nat) (t : Table) (top lines legs : Nat) :
    Decidable (Solves rule flavours t top lines legs) :=
  decidable_of_iff (∀ n < top + 1, ∀ f < lines + 1, ∀ p < legs + 1,
      known rule flavours n f f p = assembled (known rule flavours) (charged t) n f p)
    (by simp only [Solves, Nat.lt_succ_iff])

private theorem subsets_congr {n : Nat} {f g : Nat → Nat → Int}
    (h : ∀ a b, a + b = n → f a b = g a b) : subsets n f = subsets n g := by
  induction n generalizing f g with
  | zero => exact h 0 0 rfl
  | succ n ih =>
    rw [subsets, subsets, ih fun a b e => h _ _ (by omega), ih fun a b e => h _ _ (by omega)]

/-- If two functions agree on proper subsets, the sums differ by the last term. -/
private theorem subsets_top {n : Nat} {f g : Nat → Nat → Int}
    (h : ∀ a b, a + b = n → a < n → f a b = g a b) :
    subsets n f - subsets n g = f n 0 - g n 0 := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have first := ih (f := fun a b => f (a + 1) b) (g := fun a b => g (a + 1) b)
      fun a b e lt => h _ _ (by omega) (by omega)
    have second : subsets n (fun a b => f a (b + 1)) = subsets n fun a b => g a (b + 1) :=
      subsets_congr fun a b e => h _ _ (by omega) (by omega)
    rw [subsets, subsets, second, ← first]
    omega

private theorem connected_unique {c t : Nat → Nat → Nat → Nat → Int} {w : Nat → Nat → Nat → Nat → Int}
    (one : w 0 0 0 0 = 1) (n f o p shift lift : Nat)
    (agree : ∀ a ≤ n, ∀ i ≤ f, ∀ e ≤ o, ∀ h ≤ p, a + i + e + h < n + f + o + p →
      c a (i + shift) e (h + lift) = t a (i + shift) e (h + lift))
    (same : (subsets n fun a b => subsets f fun i d => subsets o fun e g => subsets p fun h j =>
        c a (i + shift) e (h + lift) * w b d g j) =
      subsets n fun a b => subsets f fun i d => subsets o fun e g => subsets p fun h j =>
        t a (i + shift) e (h + lift) * w b d g j) :
    c n (f + shift) o (p + lift) = t n (f + shift) o (p + lift) := by
  have zero := Int.sub_eq_zero.mpr same
  rw [subsets_top fun a b _ lt => subsets_congr fun i d _ => subsets_congr fun e g _ =>
      subsets_congr fun h j _ => by rw [agree a (by omega) i (by omega) e (by omega) h (by omega) (by omega)],
    subsets_top fun i d _ lt => subsets_congr fun e g _ => subsets_congr fun h j _ => by
      rw [agree n (by omega) i (by omega) e (by omega) h (by omega) (by omega)],
    subsets_top fun e g _ lt => subsets_congr fun h j _ => by
      rw [agree n (by omega) f (by omega) e (by omega) h (by omega) (by omega)],
    subsets_top fun h j _ lt => by
      rw [agree n (by omega) f (by omega) o (by omega) h (by omega) (by omega)],
    one, Int.mul_one, Int.mul_one] at zero
  omega

theorem known_zero (flavours : Nat) : known rule flavours 0 0 0 0 = 1 := rfl

/-- **Tables.** A table that satisfies the recurrences gives the numbers of
connected contractions of labelled vertices. -/
theorem solves_exact {t : Table} {top lines legs : Nat} (h : Solves rule (k + 1) t top lines legs)
    {n i o p : Nat} (hn : n ≤ top) (hi : i ≤ lines) (hp : p ≤ legs) (leg : 0 < i + p) :
    connectedCount rule k n i o p = charged t n i o p := by
  generalize size : n + i + o + p = m
  induction m using Nat.strongRecOn generalizing n i o p with
  | ind m ih =>
  subst size
  by_cases charge : i = o
  case neg => rw [connectedCount_ne charge, charged, ite_eq_right charge]
  subst charge
  have step := h n hn i hi p hp
  have actual : assembled (allCount rule k) (connectedCount rule k) n i p =
      known rule (k + 1) n i i p := by
    rw [← known_eq]
    match i, p, leg with
    | i + 1, p, _ => simp only [assembled, ← subsets_choose]; exact (source_recurrence n i (i + 1) p).symm
    | 0, p + 1, _ => simp only [assembled, ← subsets_choose]; exact (photon_recurrence n 0 0 p).symm
  have replace : (known rule (k + 1)) = allCount rule k := by
    funext n i o p
    exact (known_eq n i o p).symm
  have same := actual.trans step
  rw [replace] at same
  have one : allCount rule k 0 0 0 0 = 1 := known_eq 0 0 0 0
  match i, p, leg with
  | i + 1, p, _ =>
    simp only [assembled, ← subsets_choose] at same
    refine connected_unique one n i (i + 1) p 1 0 (fun a ha c hc e he g hg lt => ?_) same
    exact ih _ (by omega) (by omega) (by omega) (by omega) (by omega) rfl
  | 0, p + 1, _ =>
    simp only [assembled, ← subsets_choose] at same
    refine connected_unique one n 0 0 p 0 1 (fun a ha c hc e he g hg lt => ?_) same
    exact ih _ (by omega) (by omega) (by omega) (by omega) (by omega) rfl

/-- Entries of unlabelled counts, first by electron lines, then by photons. -/
def labelled (rows : List (List (List Nat))) : Table := fun n f p =>
  factorial n * (((rows[f]?.getD [])[p]?.getD [])[n]?.getD 0)

/-- The unlabelled counts in an accepted table. -/
theorem diagrams_exact {rows : List (List (List Nat))} {top lines legs : Nat}
    (h : Solves rule (k + 1) (labelled rows) top lines legs) {n f p : Nat} (hn : n ≤ top)
    (hf : f ≤ lines) (hp : p ≤ legs) (leg : 0 < f + p) :
    QuarticCounts.card (Diagram rule k n f f p) = ((rows[f]?.getD [])[p]?.getD [])[n]?.getD 0 := by
  have a := unlabelled (rule := rule) (k := k) n f f p (by omega)
  rw [solves_exact h hn hf hp leg, charged, ite_eq_left rfl, labelled] at a
  have pos : (factorial n : Int) ≠ 0 := by
    have (n : Nat) : 0 < factorial n := by
      induction n with
      | zero => exact Nat.one_pos
      | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih
    exact Int.ne_of_gt (Int.natCast_pos.mpr (this n))
  exact (Int.eq_of_mul_eq_mul_left pos a).symm

/-! ## Tables

The rows belong to `(f, p)` with `f, p ≤ 2` and the columns to zero through
seven vertices. The free electron is the entry `1` without a vertex. -/

/-- One flavour, every closed loop. -/
def allRows : List (List (List Nat)) :=
  [[[], [0, 1, 0, 2, 0, 10, 0, 74], [0, 0, 1, 0, 6, 0, 50, 0]],
   [[1, 0, 2, 0, 10, 0, 74, 0], [0, 1, 0, 6, 0, 50, 0, 518], [0, 0, 2, 0, 24, 0, 300, 0]],
   [[0, 0, 2, 0, 26, 0, 330, 0], [0, 0, 0, 8, 0, 156, 0, 2640], [0, 0, 0, 0, 40, 0, 1092, 0]]]

/-- One flavour, even closed loops. -/
def furryRows : List (List (List Nat)) :=
  [[[], [], [0, 0, 1, 0, 4, 0, 25, 0]],
   [[1, 0, 1, 0, 4, 0, 25, 0], [0, 1, 0, 4, 0, 25, 0, 208], [0, 0, 2, 0, 16, 0, 150, 0]],
   [[0, 0, 2, 0, 18, 0, 178, 0], [0, 0, 0, 8, 0, 112, 0, 1488], [0, 0, 0, 0, 40, 0, 804, 0]]]

/-- Two flavours, even closed loops. -/
def flavouredRows : List (List (List Nat)) :=
  [[[], [], [0, 0, 2, 0, 10, 0, 74, 0]],
   [[1, 0, 1, 0, 5, 0, 37, 0], [0, 1, 0, 5, 0, 37, 0, 353], [0, 0, 2, 0, 20, 0, 222, 0]],
   [[0, 0, 2, 0, 20, 0, 222, 0], [0, 0, 0, 8, 0, 128, 0, 1920], [0, 0, 0, 0, 40, 0, 936, 0]]]

set_option maxRecDepth 100000 in
theorem all_solves : Solves .all 1 (labelled allRows) 7 2 2 := by decide +kernel

set_option maxRecDepth 100000 in
theorem furry_solves : Solves .furry 1 (labelled furryRows) 7 2 2 := by decide +kernel

set_option maxRecDepth 100000 in
theorem flavoured_solves : Solves .furry 2 (labelled flavouredRows) 7 2 2 := by decide +kernel

end Canon.QEDCounts
