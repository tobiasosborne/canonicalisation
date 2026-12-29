import Canon.Quartic.Coordinates

/-!
# Independence over the rationals from a triangular reduction

Take integral members of a space and look at their values at chosen points
modulo some `m > 1`. If the table of residues is triangular with ones on the
diagonal, then the values are independent over the rationals. A rational
relation can be cleared of denominators, and an integral relation can be
divided by `m` forever.
-/

namespace Canon.Quartic.Ordinary

open Lean.Grind Canon.QuarticCheck Canon.Quartic.Compact

theorem lsum_cast {ι : Type} (l : List ι) (f : ι → Int) :
    ((lsum l f : Int) : Rat) = lsum l fun i => (f i : Rat) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [lsum_cons, lsum_cons, Rat.intCast_add, ih]

/-- One integer clears the denominators of finitely many rationals. -/
theorem clear_denominators {ι : Type} (l : List ι) (a : ι → Rat) :
    ∃ D : Int, D ≠ 0 ∧ ∃ b : ι → Int, ∀ i ∈ l, (D : Rat) * a i = b i := by
  classical
  induction l with
  | nil => exact ⟨1, by decide, fun _ => 0, fun _ h => by cases h⟩
  | cons j l ih =>
    obtain ⟨D, hD, b, hb⟩ := ih
    refine ⟨D * (a j).den, Int.mul_ne_zero hD (Int.natCast_ne_zero.mpr (a j).den_nz),
      fun i => if i = j then D * (a j).num else b i * (a j).den, fun i hi => ?_⟩
    dsimp only
    have den : (a j) * ((a j).den : Rat) = (a j).num := by
      have h : ((a j).den : Rat) ≠ 0 := fun e => (a j).den_nz (Rat.natCast_inj.mp e)
      have e : ((a j).num : Rat) / ((a j).den : Rat) = a j := by
        rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
      rw [← Rat.div_mul_cancel (a := ((a j).num : Rat)) h, e]
    split
    · rename_i e
      subst e
      simp only [Rat.intCast_mul, Rat.intCast_natCast]
      grind
    · rename_i ne
      have := hb i ((List.mem_cons.mp hi).resolve_left ne)
      simp only [Rat.intCast_mul, Rat.intCast_natCast]
      grind

theorem dvd_lsum {ι : Type} {m : Int} {l : List ι} {f : ι → Int} (h : ∀ i ∈ l, m ∣ f i) :
    m ∣ lsum l f := by
  induction l with
  | nil => exact Int.dvd_zero m
  | cons i l ih =>
    exact Int.dvd_add (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

section Triangular

variable {d : Nat} {m : Int} {s : Fin d → Nat} {V : Fin d → Fin d → Int}

/-- Every coefficient of an integral relation is divisible by the modulus.
Start at the largest position, where only the diagonal term is left. -/
private theorem divisible (inj : ∀ i j, s i = s j → i = j) (diag : ∀ i, m ∣ V i i - 1)
    (upper : ∀ i j, s i < s j → m ∣ V i j) {b : Fin d → Int}
    (zero : ∀ j, (lsum (List.finRange d) fun i => b i * V i j) = 0) : ∀ i, m ∣ b i := by
  obtain ⟨top, bound⟩ : ∃ top, ∀ i, s i ≤ top := by
    have key (l : List (Fin d)) : ∃ top, ∀ i ∈ l, s i ≤ top := by
      induction l with
      | nil => exact ⟨0, fun _ h => by cases h⟩
      | cons j l ih =>
        obtain ⟨t, h⟩ := ih
        exact ⟨max (s j) t, fun i hi => by
          rcases List.mem_cons.mp hi with rfl | hi
          · exact Nat.le_max_left ..
          · exact Nat.le_trans (h i hi) (Nat.le_max_right ..)⟩
    obtain ⟨t, h⟩ := key (List.finRange d)
    exact ⟨t, fun i => h i (List.mem_finRange i)⟩
  have key : ∀ k i, top - s i = k → m ∣ b i := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro j hj
      have rest : m ∣ lsum (List.finRange d) fun i => b i * V i j + if i = j then -b j else 0 := by
        refine dvd_lsum fun i _ => ?_
        by_cases e : i = j
        · subst e
          rw [ite_eq_left rfl]
          have := Int.dvd_mul_of_dvd_right (b := b i) (diag i)
          rwa [show b i * (V i i - 1) = b i * V i i + -b i by grind] at this
        · rw [ite_eq_right e, Int.add_zero]
          rcases Nat.lt_or_gt_of_ne (fun h => e (inj i j h)) with lt | gt
          · exact Int.dvd_mul_of_dvd_right (upper i j lt)
          · have := bound i
            exact Int.dvd_mul_of_dvd_left (ih (top - s i) (by omega) i rfl)
      rw [lsum_add, zero j, lsum_single (List.nodup_finRange d) (List.mem_finRange j)
        fun i _ ne => ite_eq_right ne, ite_eq_left rfl] at rest
      have := Int.dvd_neg.mpr rest
      rwa [show -(0 + -b j) = b j by omega] at this
  exact fun i => key _ i rfl

/-- A table that is triangular modulo `m > 1` has no integral relation. -/
theorem triangular_integral (hm : 1 < m) (inj : ∀ i j, s i = s j → i = j)
    (diag : ∀ i, m ∣ V i i - 1) (upper : ∀ i j, s i < s j → m ∣ V i j) {b : Fin d → Int}
    (zero : ∀ j, (lsum (List.finRange d) fun i => b i * V i j) = 0) : ∀ i, b i = 0 := by
  have key : ∀ k : Nat, ∀ b : Fin d → Int, (∀ i, (b i).natAbs ≤ k) →
      (∀ j, (lsum (List.finRange d) fun i => b i * V i j) = 0) → ∀ i, b i = 0 := by
    intro k
    induction k with
    | zero => exact fun b h _ i => Int.natAbs_eq_zero.mp (Nat.le_zero.mp (h i))
    | succ k ih =>
      intro b small zero
      have dvd := divisible inj diag upper zero
      let c (i : Fin d) : Int := Classical.choose (dvd i)
      have hc (i : Fin d) : b i = m * c i := Classical.choose_spec (dvd i)
      have smaller (i : Fin d) : (c i).natAbs ≤ k := by
        have h := small i
        rw [hc, Int.natAbs_mul] at h
        have : 2 * (c i).natAbs ≤ m.natAbs * (c i).natAbs :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have := ih c smaller fun j => by
        have e := zero j
        rw [lsum_congr (g := fun i => m * (c i * V i j)) fun i _ => by rw [hc]; grind,
          lsum_mul] at e
        exact (Int.mul_eq_zero.mp e).resolve_left (by omega)
      intro i
      rw [hc, this, Int.mul_zero]
  let bound := lsum (List.finRange d) fun i => ((b i).natAbs : Int)
  refine key bound.natAbs b (fun i => ?_) zero
  have key (l : List (Fin d)) : 0 ≤ (lsum l fun i => ((b i).natAbs : Int)) ∧
      ∀ i ∈ l, ((b i).natAbs : Int) ≤ lsum l fun i => ((b i).natAbs : Int) := by
    induction l with
    | nil => exact ⟨Int.le_refl _, fun _ h => by cases h⟩
    | cons j l ih =>
      rw [lsum_cons]
      refine ⟨by have := ih.1; omega, fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · have := ih.1; omega
      · have := ih.2 i hi; omega
  have := (key (List.finRange d)).2 i (List.mem_finRange i)
  change _ ≤ (lsum (List.finRange d) fun i => ((b i).natAbs : Int)).natAbs
  omega

/-- The same table has no rational relation. -/
theorem triangular_free (hm : 1 < m) (inj : ∀ i j, s i = s j → i = j)
    (diag : ∀ i, m ∣ V i i - 1) (upper : ∀ i j, s i < s j → m ∣ V i j) {a : Fin d → Rat}
    (zero : ∀ j, (lsum (List.finRange d) fun i => a i * (V i j : Rat)) = 0) : ∀ i, a i = 0 := by
  obtain ⟨D, hD, b, hb⟩ := clear_denominators (List.finRange d) a
  have integral := triangular_integral hm inj diag upper (b := b) fun j => by
    apply Rat.intCast_inj.mp
    rw [lsum_cast, lsum_congr (g := fun i => (D : Rat) * (a i * (V i j : Rat))) fun i hi => by
      rw [Rat.intCast_mul, ← hb i hi, Rat.mul_assoc], lsum_mul, zero j, Rat.mul_zero]
    rfl
  intro i
  have h := hb i (List.mem_finRange i)
  rw [integral i] at h
  exact (Field.of_mul_eq_zero h).resolve_left fun e => hD (Rat.intCast_inj.mp e)

end Triangular

/-- Members with integral values at the points `x j`, triangular modulo `m`,
make those points coordinates of the space. -/
theorem coordinates_of_residues {X : Type} {P : (X → Rat) → Prop} (hP : Subspace P) {d : Nat}
    (dim : HasDim P d) {x : Fin d → X} {s : Fin d → Nat} (inj : ∀ i j, s i = s j → i = j)
    {u : Fin d → X → Rat} (hu : ∀ i, P (u i)) {V : Fin d → Fin d → Int}
    (value : ∀ i j, u i (x j) = V i j) {m : Int} (hm : 1 < m) (diag : ∀ i, m ∣ V i i - 1)
    (upper : ∀ i j, s i < s j → m ∣ V i j) :
    Coordinates P fun (i : Fin d) (f : X → Rat) => f (x i) := by
  refine coordinates_of_free hP dim (fun i => ⟨fun _ _ => rfl, fun _ _ => rfl⟩) hu
    fun a zero => triangular_free hm inj diag upper fun j => ?_
  rw [← zero j, comb]
  exact lsum_congr fun i _ => by rw [value]

end Canon.Quartic.Ordinary
