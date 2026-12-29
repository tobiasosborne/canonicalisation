import Std

/-!
# Dimensions of spaces cut out by linear equations

Finite sums, bases of subspaces of a function space, existence and uniqueness
of the number of basis elements, and descent along a quadratic extension.
The library has no linear algebra to import, so the few facts needed are here.
-/

namespace Canon.QuarticCheck

open Lean.Grind

/-! ## Finite sums -/

section Sums

variable {ι κ : Type} {R : Type} [CommRing R]

/-- Sum a function over a list of indices. -/
def lsum (l : List ι) (f : ι → R) : R := l.foldr (fun i s => f i + s) 0

@[simp] theorem lsum_nil (f : ι → R) : lsum [] f = 0 := rfl

@[simp] theorem lsum_cons (i : ι) (l : List ι) (f : ι → R) :
    lsum (i :: l) f = f i + lsum l f := rfl

theorem lsum_append (l m : List ι) (f : ι → R) : lsum (l ++ m) f = lsum l f + lsum m f := by
  induction l with
  | nil => simp only [List.nil_append, lsum_nil]; grind
  | cons i l ih => simp only [List.cons_append, lsum_cons, ih]; grind

theorem lsum_congr {l : List ι} {f g : ι → R} (h : ∀ i ∈ l, f i = g i) : lsum l f = lsum l g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [lsum_cons, lsum_cons, h i List.mem_cons_self,
      ih fun j hj => h j (List.mem_cons_of_mem _ hj)]

theorem lsum_map (l : List κ) (e : κ → ι) (f : ι → R) :
    lsum (l.map e) f = lsum l fun k => f (e k) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, lsum_cons, lsum_cons, ih]

theorem lsum_perm {l m : List ι} (p : l.Perm m) (f : ι → R) : lsum l f = lsum m f := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [lsum_cons, lsum_cons, ih]
  | swap => simp only [lsum_cons]; grind
  | trans _ _ ih ih' => exact ih.trans ih'

theorem lsum_zero (l : List ι) : lsum l (fun _ => (0 : R)) = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [lsum_cons, ih]; grind

theorem lsum_eq_zero {l : List ι} {f : ι → R} (h : ∀ i ∈ l, f i = 0) : lsum l f = 0 :=
  (lsum_congr h).trans (lsum_zero l)

theorem lsum_add (l : List ι) (f g : ι → R) :
    lsum l (fun i => f i + g i) = lsum l f + lsum l g := by
  induction l with
  | nil => simp only [lsum_nil]; grind
  | cons _ _ ih => simp only [lsum_cons, ih]; grind

theorem lsum_mul (l : List ι) (a : R) (f : ι → R) :
    lsum l (fun i => a * f i) = a * lsum l f := by
  induction l with
  | nil => simp only [lsum_nil]; grind
  | cons _ _ ih => simp only [lsum_cons, ih]; grind

theorem lsum_comm (l : List ι) (m : List κ) (f : ι → κ → R) :
    (lsum l fun i => lsum m (f i)) = lsum m fun k => lsum l fun i => f i k := by
  induction l with
  | nil => simp only [lsum_nil]; rw [lsum_zero]
  | cons i l ih => simp only [lsum_cons, ih]; rw [lsum_add]

/-- Only one index contributes. -/
theorem lsum_single {l : List ι} (nd : l.Nodup) {j : ι} (hj : j ∈ l) {f : ι → R}
    (h : ∀ i ∈ l, i ≠ j → f i = 0) : lsum l f = f j := by
  induction l with
  | nil => cases hj
  | cons i l ih =>
    rw [List.nodup_cons] at nd
    rw [lsum_cons]
    rcases List.mem_cons.mp hj with rfl | hj
    · rw [lsum_eq_zero fun k hk => h k (List.mem_cons_of_mem _ hk) fun e => nd.1 (e ▸ hk)]
      grind
    · rw [h i List.mem_cons_self fun e => nd.1 (e ▸ hj),
        ih nd.2 hj fun k hk => h k (List.mem_cons_of_mem _ hk)]
      grind

end Sums

/-! ## Bases -/

section Dimension

variable {X F : Type} [Field F]

/-- Closed under linear combinations. -/
structure Subspace (P : (X → F) → Prop) : Prop where
  zero : P fun _ => 0
  add : ∀ {f g}, P f → P g → P fun x => f x + g x
  smul : ∀ (a : F) {f}, P f → P fun x => a * f x

theorem Subspace.sum {P : (X → F) → Prop} (hP : Subspace P) {ι : Type} (l : List ι)
    (a : ι → F) {b : ι → X → F} (hb : ∀ i ∈ l, P (b i)) :
    P fun x => lsum l fun i => a i * b i x := by
  induction l with
  | nil => exact hP.zero
  | cons i l ih =>
    exact hP.add (hP.smul (a i) (hb i List.mem_cons_self))
      (ih fun j hj => hb j (List.mem_cons_of_mem _ hj))

/-- A combination of the listed functions. -/
def comb {d : Nat} (a : Fin d → F) (b : Fin d → X → F) (x : X) : F :=
  lsum (List.finRange d) fun i => a i * b i x

/-- `P` has a basis of `d` functions. Coordinates exist and are unique. -/
def HasDim (P : (X → F) → Prop) (d : Nat) : Prop :=
  ∃ b : Fin d → X → F, (∀ i, P (b i)) ∧
    ∀ f, P f → ∃ a : Fin d → F, (∀ x, f x = comb a b x) ∧
      ∀ a' : Fin d → F, (∀ x, f x = comb a' b x) → a' = a

theorem comb_zero {d : Nat} (b : Fin d → X → F) (x : X) : comb (fun _ => 0) b x = 0 :=
  lsum_eq_zero fun i _ => by grind

/-- A basis indexed by any duplicate-free list gives the same notion. -/
theorem HasDim.of_list {P : (X → F) → Prop} {ι : Type} {l : List ι} (nd : l.Nodup)
    (b : ι → X → F) (mem : ∀ i ∈ l, P (b i))
    (span : ∀ f, P f → ∃ a : ι → F, ∀ x, f x = lsum l fun i => a i * b i x)
    (free : ∀ a : ι → F, (∀ x, (lsum l fun i => a i * b i x) = 0) → ∀ i ∈ l, a i = 0) :
    HasDim P l.length := by
  classical
  have shape (a : ι → F) (x : X) :
      comb (fun i : Fin l.length => a l[i]) (fun i => b l[i]) x =
        lsum l fun i => a i * b i x := by
    have e : (List.finRange l.length).map (fun i : Fin l.length => l[i]) = l := by
      apply List.ext_getElem <;> simp
    rw [comb]
    conv => rhs; rw [← e]
    rw [lsum_map]
  refine ⟨fun i => b l[i], fun i => mem _ (List.getElem_mem _), fun f hf => ?_⟩
  obtain ⟨a, ha⟩ := span f hf
  refine ⟨fun i => a l[i], fun x => (ha x).trans (shape a x).symm, fun a' ha' => ?_⟩
  -- Regard the second coordinate vector as a function on the indices.
  let c : ι → F := fun i => if h : i ∈ l then
    a' ⟨l.idxOf i, List.idxOf_lt_length_iff.mpr h⟩ else 0
  have hc (i : Fin l.length) : c l[i] = a' i := by
    have hi : l[i] ∈ l := List.getElem_mem _
    have e : l.idxOf l[i] = i.val := by
      have := nd.idxOf_getElem i.val i.isLt
      simpa using this
    simp only [c, dite_eq_left hi]
    exact congrArg a' (Fin.ext e)
  have zero := free (fun i => c i + -a i) fun x => by
    have e1 : (lsum l fun i => (c i + -a i) * b i x) =
        (lsum l fun i => c i * b i x) + -(lsum l fun i => a i * b i x) := by
      rw [show -(lsum l fun i => a i * b i x) = (-1) * lsum l fun i => a i * b i x by grind,
        ← lsum_mul, ← lsum_add]
      exact lsum_congr fun i _ => by grind
    have e2 : (lsum l fun i => c i * b i x) = f x := by
      rw [← shape c x, ha' x]
      exact lsum_congr fun i _ => congrArg (· * b l[i] x) (hc i)
    rw [e1, e2, ← ha x]
    grind
  funext i
  have := zero l[i] (List.getElem_mem _)
  rw [hc] at this
  grind

/-- If all functions in `P` vanishing on `l` are zero then `P` has a finite basis. -/
theorem exists_dim (l : List X) : ∀ {P : (X → F) → Prop}, Subspace P →
    (∀ f, P f → (∀ x ∈ l, f x = 0) → ∀ x, f x = 0) → ∃ d, HasDim P d := by
  classical
  induction l with
  | nil =>
    intro P hP sep
    refine ⟨0, fun i => i.elim0, fun i => i.elim0, fun f hf => ⟨fun i => i.elim0, fun x => ?_,
      fun _ _ => funext fun i => i.elim0⟩⟩
    exact sep f hf (fun _ h => by cases h) x
  | cons y l ih =>
    intro P hP sep
    let Q : (X → F) → Prop := fun f => P f ∧ f y = 0
    have hQ : Subspace Q := by
      refine ⟨⟨hP.zero, rfl⟩, fun hf hg => ⟨hP.add hf.1 hg.1, ?_⟩, fun a _ hf => ⟨hP.smul a hf.1, ?_⟩⟩
      · simp only [hf.2, hg.2]; grind
      · simp only [hf.2]; grind
    obtain ⟨d, b, hb, coords⟩ := ih hQ fun f hf h => sep f hf.1 fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hf.2
      · exact h x hx
    by_cases all : ∀ f, P f → f y = 0
    · exact ⟨d, b, fun i => (hb i).1, fun f hf => coords f ⟨hf, all f hf⟩⟩
    · obtain ⟨g, hg, hy⟩ : ∃ g, P g ∧ g y ≠ 0 := by
        apply Classical.byContradiction
        intro none
        exact all fun f hf => Classical.byContradiction fun h => none ⟨f, hf, h⟩
      -- Put the function that is nonzero at `y` in front of a basis of the rest.
      have expand (a : Fin (d + 1) → F) (x : X) :
          comb a (Fin.cases g b) x = a 0 * g x + comb (fun i => a i.succ) b x := by
        rw [comb, List.finRange_succ, lsum_cons, lsum_map]
        rfl
      have at_y (a : Fin d → F) : comb a b y = 0 :=
        lsum_eq_zero fun i _ => by rw [(hb i).2]; grind
      refine ⟨d + 1, Fin.cases g b, fun i => ?_, fun f hf => ?_⟩
      · cases i using Fin.cases with
        | zero => exact hg
        | succ i => exact (hb i).1
      · have hr : Q fun x => f x + (-(f y * (g y)⁻¹)) * g x := by
          refine ⟨hP.add hf (hP.smul _ hg), ?_⟩
          have := Field.mul_inv_cancel hy
          grind
        obtain ⟨a, ha, uniq⟩ := coords _ hr
        refine ⟨Fin.cases (f y * (g y)⁻¹) a, fun x => ?_, fun a' ha' => ?_⟩
        · rw [expand]
          have := ha x
          simp only [Fin.cases_zero, Fin.cases_succ]
          grind
        · have head : a' 0 = f y * (g y)⁻¹ := by
            have := ha' y
            rw [expand, at_y] at this
            have := Field.mul_inv_cancel hy
            grind
          have tail := uniq (fun i => a' i.succ) fun x => by
            have := ha' x
            rw [expand, head] at this
            grind
          funext i
          cases i using Fin.cases with
          | zero => exact head
          | succ i => exact congrFun tail i

/-! ## Uniqueness of the dimension -/

/-- More unknowns than homogeneous equations leave a nonzero solution. -/
theorem kernel_nonzero {ι : Type} (k : Nat) : ∀ (rows : Fin k → ι → F) (l : List ι), l.Nodup →
    k < l.length → ∃ a : ι → F, (∃ i ∈ l, a i ≠ 0) ∧ ∀ r, (lsum l fun i => rows r i * a i) = 0 := by
  classical
  induction k with
  | zero =>
    intro rows l _ hl
    obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos hl
    exact ⟨fun _ => 1, ⟨i, hi, fun h => Field.zero_ne_one h.symm⟩, fun r => r.elim0⟩
  | succ k ih =>
    intro rows l nd hl
    by_cases zero : ∀ i ∈ l, rows 0 i = 0
    · obtain ⟨a, ha, sol⟩ := ih (fun r => rows r.succ) l nd (by omega)
      refine ⟨a, ha, fun r => ?_⟩
      cases r using Fin.cases with
      | zero => exact lsum_eq_zero fun i hi => by rw [zero i hi]; grind
      | succ r => exact sol r
    · obtain ⟨j, hj, hp⟩ : ∃ j ∈ l, rows 0 j ≠ 0 := by
        apply Classical.byContradiction
        intro none
        exact zero fun i hi => Classical.byContradiction fun h => none ⟨i, hi, h⟩
      let q := (rows 0 j)⁻¹
      have hq : rows 0 j * q = 1 := Field.mul_inv_cancel hp
      obtain ⟨a, ⟨i, hi, hne⟩, sol⟩ := ih (fun r i => rows r.succ i + -(rows r.succ j * q) * rows 0 i)
        (l.erase j) (nd.erase j) (by rw [List.length_erase_of_mem hj]; omega)
      have perm : l.Perm (j :: l.erase j) := List.perm_cons_erase hj
      have notin : j ∉ l.erase j := fun h => nd.not_mem_erase h
      let s := lsum (l.erase j) fun i => rows 0 i * a i
      let a' : ι → F := fun i => if i = j then -(q * s) else a i
      have rest (r : Fin (k + 1)) : (lsum (l.erase j) fun i => rows r i * a' i) =
          lsum (l.erase j) fun i => rows r i * a i :=
        lsum_congr fun i hi => by
          have : i ≠ j := fun e => notin (e ▸ hi)
          simp only [a', ite_eq_right this]
      have at_j : a' j = -(q * s) := by simp only [a', ite_true]
      refine ⟨a', ⟨i, List.mem_of_mem_erase hi, ?_⟩, fun r => ?_⟩
      · have : i ≠ j := fun e => notin (e ▸ hi)
        simp only [a', ite_eq_right this]
        exact hne
      · rw [lsum_perm perm, lsum_cons, rest, at_j]
        cases r using Fin.cases with
        | zero =>
          change rows 0 j * -(q * s) + s = 0
          grind
        | succ r =>
          have := sol r
          have split : (lsum (l.erase j) fun i =>
              (rows r.succ i + -(rows r.succ j * q) * rows 0 i) * a i) =
              (lsum (l.erase j) fun i => rows r.succ i * a i) + -(rows r.succ j * q) * s := by
            rw [← lsum_mul, ← lsum_add]
            exact lsum_congr fun i _ => by grind
          rw [split] at this
          grind

private theorem dim_le {P : (X → F) → Prop} (hP : Subspace P) {d e : Nat} (hd : HasDim P d)
    (he : HasDim P e) : d ≤ e := by
  obtain ⟨b, hb, coordsb⟩ := hd
  obtain ⟨c, hc, coordsc⟩ := he
  apply Nat.le_of_not_lt
  intro lt
  -- Column `i` lists the coordinates of `b i` in the other basis.
  let A (i : Fin d) : Fin e → F := Classical.choose (coordsc (b i) (hb i))
  have hA (i : Fin d) (x : X) : b i x = comb (A i) c x :=
    (Classical.choose_spec (coordsc (b i) (hb i))).1 x
  obtain ⟨a, ⟨i, _, hi⟩, sol⟩ := kernel_nonzero e (fun r i => A i r) (List.finRange d)
    (List.nodup_finRange d) (by simpa using lt)
  have vanish (x : X) : comb a b x = 0 := by
    calc comb a b x
        = lsum (List.finRange d) fun i => lsum (List.finRange e) fun r => a i * (A i r * c r x) :=
          lsum_congr fun i _ => by rw [hA i x, comb, lsum_mul]
      _ = lsum (List.finRange e) fun r => lsum (List.finRange d) fun i => a i * (A i r * c r x) :=
          lsum_comm _ _ _
      _ = 0 := lsum_eq_zero fun r _ => by
          rw [show (fun i => a i * (A i r * c r x)) = fun i => c r x * (A i r * a i) by
            funext i; grind, lsum_mul, sol r]
          grind
  obtain ⟨z, _, uniq⟩ := coordsb _ hP.zero
  have e1 := uniq a fun x => (vanish x).symm
  have e2 := uniq (fun _ => 0) fun x => (comb_zero b x).symm
  exact hi ((congrFun e1 i).trans (congrFun e2 i).symm)

/-- A subspace has at most one dimension. -/
theorem HasDim.unique {P : (X → F) → Prop} (hP : Subspace P) {d e : Nat} (hd : HasDim P d)
    (he : HasDim P e) : d = e :=
  Nat.le_antisymm (dim_le hP hd he) (dim_le hP he hd)

theorem HasDim.congr {P Q : (X → F) → Prop} (h : ∀ f, P f ↔ Q f) {d : Nat} (hd : HasDim P d) :
    HasDim Q d := by
  rwa [← show P = Q from funext fun f => propext (h f)]

end Dimension

end Canon.QuarticCheck
