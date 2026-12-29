import Canon.QuarticCheck.Linear

/-!
# Bases described by the values of functionals

Take a space of dimension `d` and `d` linear functionals. If only zero has all
values zero, then the values can be prescribed freely and determine the
function. Dually, the functionals form a basis: every linear functional on the
space is a unique combination of them.
-/

namespace Canon.Quartic.Compact

open Lean.Grind Canon.QuarticCheck

variable {X F : Type} [Field F]

structure Linear (t : (X → F) → F) : Prop where
  add : ∀ f g, t (fun x => f x + g x) = t f + t g
  smul : ∀ a f, t (fun x => a * f x) = a * t f

namespace Linear

variable {t : (X → F) → F} (h : Linear t)
include h

theorem zero : t (fun _ => 0) = 0 := by
  have := h.smul 0 fun _ => 0
  rw [show (fun _ : X => (0 : F) * 0) = fun _ => 0 from funext fun _ => by grind] at this
  grind

theorem sum {ι : Type} (l : List ι) (a : ι → F) (b : ι → X → F) :
    t (fun x => lsum l fun i => a i * b i x) = lsum l fun i => a i * t (b i) := by
  induction l with
  | nil => exact h.zero
  | cons i l ih =>
    rw [lsum_cons, ← ih, ← h.smul, ← h.add]
    rfl

theorem sub (f g : X → F) : t (fun x => f x + -g x) = t f + -t g := by
  rw [h.add f fun x => -g x, show (fun x => -g x) = fun x => -1 * g x from funext fun _ => by grind,
    h.smul]
  grind

end Linear

/-- Evaluation at a point, and sums of such evaluations, are linear. -/
theorem linear_sum {ι : Type} (l : List ι) (a : ι → F) (p : ι → X) :
    Linear fun f : X → F => lsum l fun i => a i * f (p i) where
  add f g := by rw [← lsum_add]; exact lsum_congr fun i _ => by grind
  smul c f := by rw [← lsum_mul]; exact lsum_congr fun i _ => by grind

theorem linear_lsum {ι : Type} (l : List ι) (a : ι → F) {t : ι → (X → F) → F}
    (h : ∀ i, Linear (t i)) : Linear fun f => lsum l fun i => a i * t i f where
  add f g := by
    rw [← lsum_add]
    exact lsum_congr fun i _ => by rw [(h i).add]; grind
  smul c f := by
    rw [← lsum_mul]
    exact lsum_congr fun i _ => by rw [(h i).smul]; grind

/-- A linear bijection preserves the dimension. -/
theorem transfer {P Q : (X → F) → Prop} (hP : Subspace P) {to back : (X → F) → X → F}
    (lin : ∀ x, Linear fun f => to f x) (h : ∀ f, P f → Q (to f)) (h' : ∀ f, Q f → P (back f))
    (left : ∀ f, P f → back (to f) = f) (right : ∀ f, Q f → to (back f) = f) {d : Nat}
    (hd : HasDim P d) : HasDim Q d := by
  obtain ⟨b, hb, coords⟩ := hd
  have image (a : Fin d → F) : to (comb a b) = comb a fun i => to (b i) :=
    funext fun x => (lin x).sum (List.finRange d) a b
  refine ⟨fun i => to (b i), fun i => h _ (hb i), fun f hf => ?_⟩
  obtain ⟨a, ha, uniq⟩ := coords _ (h' f hf)
  refine ⟨a, fun x => ?_, fun a' ha' => uniq a' fun x => ?_⟩
  · rw [← image, ← show back f = comb a b from funext ha, right f hf]
  · have e : f = to (comb a' b) := by rw [image]; exact funext ha'
    have := left _ (hP.sum (List.finRange d) a' fun i _ => hb i)
    rw [e]
    exact congrFun this x

/-- The values of the functionals `t i` may be prescribed, and determine a
unique member of `P`. -/
def Coordinates {ι : Type} (P : (X → F) → Prop) (t : ι → (X → F) → F) : Prop :=
  ∀ q : ι → F, ∃ f, P f ∧ (∀ i, t i f = q i) ∧ ∀ g, P g → (∀ i, t i g = q i) → g = f

theorem Coordinates.zero {ι : Type} {P : (X → F) → Prop} {t : ι → (X → F) → F}
    (h : Coordinates P t) (hP : Subspace P) (lin : ∀ i, Linear (t i)) {f : X → F} (hf : P f)
    (z : ∀ i, t i f = 0) : f = fun _ => 0 := by
  obtain ⟨g, _, _, u⟩ := h fun _ => 0
  rw [u f hf z, u _ hP.zero fun i => (lin i).zero]

/-- As many functionals as dimensions, with no common zero except zero. -/
theorem coordinates {P : (X → F) → Prop} (hP : Subspace P) {d : Nat} (dim : HasDim P d)
    {t : Fin d → (X → F) → F} (lin : ∀ i, Linear (t i))
    (inj : ∀ f, P f → (∀ i, t i f = 0) → ∀ x, f x = 0) : Coordinates P t := by
  intro q
  obtain ⟨b, hb, coords⟩ := dim
  have value (a : Fin d → F) (r : Fin d) :
      t r (comb a b) = lsum (List.finRange d) fun i => a i * t r (b i) :=
    (lin r).sum (List.finRange d) a b
  have mem (a : Fin d → F) : P (comb a b) := hP.sum _ a fun i _ => hb i
  -- One more unknown than equations.
  let rows (r : Fin d) : Fin (d + 1) → F := Fin.cases (q r) fun i => t r (b i)
  obtain ⟨a, ⟨j, _, hj⟩, sol⟩ := kernel_nonzero d rows (List.finRange (d + 1))
    (List.nodup_finRange _) (by simp)
  have eqs (r : Fin d) : q r * a 0 + t r (comb (fun i => a i.succ) b) = 0 := by
    have := sol r
    rw [List.finRange_succ, lsum_cons, lsum_map] at this
    rw [value, ← this]
    simp only [rows, Fin.cases_zero, Fin.cases_succ]
    congr 1
    exact lsum_congr fun i _ => by grind
  by_cases head : a 0 = 0
  · -- Then the remaining unknowns give a nonzero function with zero values.
    have zero := inj _ (mem fun i => a i.succ) fun r => by have := eqs r; rw [head] at this; grind
    obtain ⟨c, _, uniq⟩ := coords _ hP.zero
    have e1 := uniq _ fun x => (zero x).symm
    have e2 := uniq (fun _ => 0) fun x => (comb_zero b x).symm
    exfalso
    apply hj
    cases j using Fin.cases with
    | zero => exact head
    | succ j => exact (congrFun e1 j).trans (congrFun e2 j).symm
  · have unit := Field.mul_inv_cancel head
    refine ⟨fun x => -(a 0)⁻¹ * comb (fun i => a i.succ) b x, hP.smul _ (mem _), fun r => ?_,
      fun g hg values => funext fun x => ?_⟩
    · rw [(lin r).smul]
      have := eqs r
      grind
    · have := inj (fun x => g x + -(-(a 0)⁻¹ * comb (fun i => a i.succ) b x))
        (by
          have := hP.add hg (hP.smul (-1) (hP.smul (-(a 0)⁻¹) (mem fun i => a i.succ)))
          rwa [show (fun x => g x + -1 * (-(a 0)⁻¹ * comb (fun i => a i.succ) b x)) =
            fun x => g x + -(-(a 0)⁻¹ * comb (fun i => a i.succ) b x) from
              funext fun _ => by grind] at this)
        (fun r => by
          rw [(lin r).sub, (lin r).smul, values]
          have := eqs r
          grind) x
      grind

/-- It suffices that the values separate the combinations of `d` members. -/
theorem coordinates_of_free {P : (X → F) → Prop} (hP : Subspace P) {d : Nat} (dim : HasDim P d)
    {t : Fin d → (X → F) → F} (lin : ∀ i, Linear (t i)) {u : Fin d → X → F} (hu : ∀ i, P (u i))
    (free : ∀ a : Fin d → F, (∀ i, t i (comb a u) = 0) → ∀ i, a i = 0) : Coordinates P t := by
  refine coordinates hP dim lin fun f hf zero => ?_
  obtain ⟨b, hb, coords⟩ := dim
  let member : Fin (d + 1) → X → F := Fin.cases f u
  have inside (j : Fin (d + 1)) : P (member j) := by
    cases j using Fin.cases with
    | zero => exact hf
    | succ j => exact hu j
  let A (j : Fin (d + 1)) : Fin d → F := Classical.choose (coords _ (inside j))
  have hA (j : Fin (d + 1)) (x : X) : member j x = comb (A j) b x :=
    (Classical.choose_spec (coords _ (inside j))).1 x
  -- `d + 1` members of a space of dimension `d` are dependent.
  obtain ⟨a, ⟨j, _, hj⟩, sol⟩ := kernel_nonzero d (fun r j => A j r) (List.finRange (d + 1))
    (List.nodup_finRange _) (by simp)
  have relation (x : X) : a 0 * f x + comb (fun i => a i.succ) u x = 0 := by
    have split : comb a member x = a 0 * f x + comb (fun i => a i.succ) u x := by
      rw [comb, List.finRange_succ, lsum_cons, lsum_map]
      rfl
    rw [← split]
    calc comb a member x
        = lsum (List.finRange (d + 1)) fun j => lsum (List.finRange d) fun r =>
            a j * (A j r * b r x) := lsum_congr fun j _ => by rw [hA j x, comb, lsum_mul]
      _ = lsum (List.finRange d) fun r => lsum (List.finRange (d + 1)) fun j =>
            a j * (A j r * b r x) := lsum_comm _ _ _
      _ = 0 := lsum_eq_zero fun r _ => by
          rw [show (fun j => a j * (A j r * b r x)) = fun j => b r x * (A j r * a j) by
            funext j; grind, lsum_mul, sol r]
          grind
  have rest := free (fun i => a i.succ) fun i => by
    have := (lin i).smul (-a 0) f
    rw [zero i, show (fun x => -a 0 * f x) = comb (fun i => a i.succ) u from
      funext fun x => by have := relation x; grind] at this
    grind
  have vanish (x : X) : comb (fun i => a i.succ) u x = 0 :=
    lsum_eq_zero fun i _ => by have := rest i; grind
  have head : a 0 ≠ 0 := by
    cases j using Fin.cases with
    | zero => exact hj
    | succ j => exact absurd (rest j) hj
  intro x
  have := relation x
  rw [vanish x] at this
  rcases Field.of_mul_eq_zero (show a 0 * f x = 0 by grind) with h | h
  · exact absurd h head
  · exact h

section Dual

variable {ι : Type} [DecidableEq ι] {P : (X → F) → Prop} {t : ι → (X → F) → F}

/-- The functions with one value one and the others zero. -/
theorem Coordinates.dual (h : Coordinates P t) : ∃ b : ι → X → F, (∀ i, P (b i)) ∧
    ∀ i j, t j (b i) = if j = i then 1 else 0 :=
  ⟨fun i => Classical.choose (h fun j => if j = i then 1 else 0),
    fun i => (Classical.choose_spec (h fun j => if j = i then 1 else 0)).1,
    fun i => (Classical.choose_spec (h fun j => if j = i then 1 else 0)).2.1⟩

/-- Every linear functional has unique coefficients in the functionals `t i`. -/
theorem Coordinates.expand (h : Coordinates P t) (hP : Subspace P) (lin : ∀ i, Linear (t i))
    {l : List ι} (nd : l.Nodup) (all : ∀ i, i ∈ l) {u : (X → F) → F} (hu : Linear u) :
    ∃ a : ι → F, (∀ f, P f → u f = lsum l fun i => a i * t i f) ∧
      ∀ a' : ι → F, (∀ f, P f → u f = lsum l fun i => a' i * t i f) → a' = a := by
  obtain ⟨b, hb, delta⟩ := h.dual
  have pick (a : ι → F) (i : ι) : (lsum l fun j => a j * t j (b i)) = a i := by
    rw [lsum_single nd (all i) fun j _ ne => by rw [delta, ite_eq_right ne]; grind, delta,
      ite_eq_left rfl]
    grind
  refine ⟨fun i => u (b i), fun f hf => ?_, fun a' ha' => funext fun i => ?_⟩
  · -- `f` and its expansion in the dual functions have the same values.
    obtain ⟨g, _, _, uniq⟩ := h fun i => t i f
    have e : f = fun x => lsum l fun i => t i f * b i x := by
      rw [uniq f hf fun _ => rfl]
      refine (uniq _ (hP.sum l _ fun i _ => hb i) fun j => ?_).symm
      rw [(lin j).sum l _ b, ← uniq f hf fun _ => rfl]
      rw [lsum_single nd (all j) fun i _ ne => by rw [delta, ite_eq_right (Ne.symm ne)]; grind,
        delta, ite_eq_left rfl]
      grind
    have := hu.sum l (fun i => t i f) b
    rw [← e] at this
    rw [this]
    exact lsum_congr fun i _ => by grind
  · rw [ha' _ (hb i), pick]

/-- Free coordinates in a list of functionals give the dimension. -/
theorem Coordinates.dim (h : Coordinates P t) (hP : Subspace P) (lin : ∀ i, Linear (t i))
    {l : List ι} (nd : l.Nodup) (all : ∀ i, i ∈ l) : HasDim P l.length := by
  obtain ⟨b, hb, delta⟩ := h.dual
  have value (a : ι → F) (j : ι) : t j (fun x => lsum l fun i => a i * b i x) = a j := by
    rw [(lin j).sum l a b, lsum_single nd (all j) fun i _ ne => by
      rw [delta, ite_eq_right (Ne.symm ne)]; grind, delta, ite_eq_left rfl]
    grind
  refine HasDim.of_list nd b (fun i _ => hb i) (fun f hf => ⟨fun i => t i f, fun x => ?_⟩)
    fun a zero i _ => ?_
  · obtain ⟨g, _, _, uniq⟩ := h fun i => t i f
    have e1 := uniq f hf fun _ => rfl
    have e2 := uniq _ (hP.sum l (fun i => t i f) fun i _ => hb i) (value _)
    exact congrFun (e1.trans e2.symm) x
  · rw [← value a i, show (fun x => lsum l fun i => a i * b i x) = fun _ => 0 from funext zero]
    exact (lin i).zero

end Dual

end Canon.Quartic.Compact
