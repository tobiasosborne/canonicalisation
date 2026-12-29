import Std

/-!
Integer character matrices on additive phase groups. Theorems for arbitrary
integer modules apply also to torsion coefficients. Only back substitution
needs a choice of roots, as provided by Q/Z or R/Z.
-/

namespace Canon.Torus

open Lean.Grind
variable {R C P : Type} [IntModule P]

/-- Pair an integer character with a phase vector. -/
def dot (cols : List C) (a : C → Int) (x : C → P) : P :=
  cols.foldr (fun j s => a j • x j + s) 0

@[simp] theorem dot_nil (a : C → Int) (x : C → P) : dot [] a x = 0 := rfl
@[simp] theorem dot_cons (j : C) (js : List C) (a : C → Int) (x : C → P) :
    dot (j :: js) a x = a j • x j + dot js a x := rfl

theorem dot_zero (cs : List C) (x : C → P) : dot cs (fun _ => 0) x = 0 := by
  induction cs <;> simp [*, IntModule.zero_zsmul, AddCommMonoid.add_zero]

theorem dot_add (cs : List C) (a : C → Int) (x y : C → P) :
    dot cs a (fun j => x j + y j) = dot cs a x + dot cs a y := by
  induction cs <;> simp only [dot_nil, dot_cons, IntModule.zsmul_add] <;> grind

theorem dot_sub (cs : List C) (a : C → Int) (x y : C → P) :
    dot cs a (fun j => x j - y j) = dot cs a x - dot cs a y := by
  induction cs <;> simp only [dot_nil, dot_cons, IntModule.zsmul_sub] <;> grind

theorem dot_row (cs : List C) (a b : C → Int) (q : Int) (x : C → P) :
    dot cs (fun j => a j - q * b j) x = dot cs a x - q • dot cs b x := by
  induction cs <;> simp only [dot_cons, dot_nil, IntModule.sub_zsmul,
    IntModule.mul_zsmul, IntModule.zsmul_zero, IntModule.zsmul_add] <;> grind

abbrev Matrix (R C : Type) := R → C → Int

def apply (cs : List C) (D : Matrix R C) (x : C → P) : R → P :=
  fun i => dot cs (D i) x

/-- Transpose the pairing without dividing in the phase group. -/
theorem transpose (rs : List R) (cs : List C) (D : Matrix R C) (z : R → Int) (x : C → P) :
    dot rs z (apply cs D x) = dot cs (fun j => dot rs z (fun i => D i j)) x := by
  induction rs with
  | nil => simp [dot_zero]
  | cons i is ih =>
    rw [dot_cons, ih]
    unfold apply
    clear ih
    induction cs with
    | nil => simp [IntModule.zsmul_zero, AddCommMonoid.add_zero]
    | cons j js ih =>
      simp only [dot_cons, IntModule.zsmul_add, IntModule.add_zsmul] at *
      rw [← IntModule.mul_zsmul]
      have same : z i • D i j = z i * D i j := rfl
      rw [same]
      grind

/-- A nonzero pairing with an integral cycle excludes *every* solution. -/
theorem obstruction (rs : List R) (cs : List C) (D : Matrix R C) (z : R → Int)
    (b : R → P) (cycle : ∀ j, dot rs z (fun i => D i j) = 0)
    (detect : dot rs z b ≠ 0) : ¬∃ x, apply cs D x = b := by
  rintro ⟨x, rfl⟩
  apply detect
  rw [transpose, funext cycle, dot_zero]

variable [DecidableEq R]

/-- Each row edit is invertible. Source and destination must differ. -/
inductive Edit (R : Type) where
  | swap (i j : R)
  | sub (i j : R) (ne : i ≠ j) (q : Int)

def edit (e : Edit R) (b : R → P) (r : R) : P :=
  match e with
  | .swap i j => if r = i then b j else if r = j then b i else b r
  | .sub i j _ q => if r = i then b i - q • b j else b r

def transform (es : List (Edit R)) (b : R → P) : R → P :=
  es.foldl (fun w e => edit e w) b

def reduce (es : List (Edit R)) (D : Matrix R C) : Matrix R C :=
  fun i j => transform es (fun r => D r j) i

theorem injective (es : List (Edit R)) : Function.Injective (transform (P := P) es) := by
  induction es with
  | nil => exact fun _ _ h => h
  | cons e es ih =>
    intro a b h
    have eq := ih (a₁ := edit e a) (a₂ := edit e b) h
    funext r
    cases e with
    | swap i j =>
      have h₁ := congrFun eq i
      have h₂ := congrFun eq j
      have h₃ := congrFun eq r
      unfold edit at *
      grind
    | sub i j ne q =>
      have h₁ := congrFun eq j
      have h₂ := congrFun eq r
      unfold edit at *
      grind

theorem transform_sub (es : List (Edit R)) (a b : R → P) :
    transform es (fun i => a i - b i) = fun i => transform es a i - transform es b i := by
  induction es generalizing a b with
  | nil => rfl
  | cons e es ih =>
    have step : edit e (fun i => a i - b i) = fun i => edit e a i - edit e b i := by
      funext i
      cases e <;> simp only [edit, IntModule.zsmul_sub] <;> grind
    change transform es (edit e _) = _
    rw [step, ih]
    rfl

theorem row_edits (es : List (Edit R)) (cs : List C) (D : Matrix R C) (x : C → P) :
    transform es (apply cs D x) = apply cs (reduce es D) x := by
  induction es generalizing D with
  | nil => rfl
  | cons e es ih =>
    have step : edit e (apply cs D x) = apply cs (reduce [e] D) x := by
      funext i
      unfold apply reduce transform
      cases e with
      | swap j k =>
        simp only [List.foldl_cons, List.foldl_nil, edit]
        split <;> first | rfl | split <;> rfl
      | sub j k ne q =>
        by_cases ij : i = j
        · subst i
          simp [edit]
          exact (dot_row cs (D j) (D k) q x).symm
        · simp [edit, ij]
    change transform es (edit e _) = _
    rw [step, ih]
    rfl

variable [DecidableEq C]

def addAt (x : C → P) (j : C) (v : P) (k : C) : P :=
  if k = j then x k + v else x k

theorem dot_addAt (cs : List C) (a : C → Int) (x : C → P) (j : C) (v : P)
    (nodup : cs.Nodup) :
    dot cs a (addAt x j v) = dot cs a x + if j ∈ cs then a j • v else 0 := by
  induction cs with
  | nil => simp [AddCommMonoid.add_zero]
  | cons k ks ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nodup
    rw [dot_cons, dot_cons, ih rest]
    by_cases h : k = j
    · subst k
      simp [addAt, fresh, IntModule.zsmul_add]
      grind
    · simp [addAt, h, Ne.symm h]
      grind

/-- Root selection is needed only for nonzero pivot coefficients. -/
structure Roots (P : Type) [IntModule P] where
  root : Int → P → P
  law : ∀ q, q ≠ 0 → ∀ v, q • root q v = v

def Triangular (cs : List C) (D : Matrix R C) : List (R × C) → Prop
  | [] => True
  | (i,j) :: ps => j ∈ cs ∧ D i j ≠ 0 ∧ (∀ p ∈ ps, D p.1 j = 0) ∧ Triangular cs D ps

def backsolve (roots : Roots P) (cs : List C) (D : Matrix R C) (b : R → P) :
    List (R × C) → C → P
  | [] => fun _ => 0
  | (i,j) :: ps =>
    let x := backsolve roots cs D b ps
    addAt x j (roots.root (D i j) (b i - dot cs (D i) x))

omit [DecidableEq R] in
theorem backsolve_exact (roots : Roots P) (cs : List C) (D : Matrix R C) (b : R → P)
    (ps : List (R × C)) (nd : cs.Nodup) (tri : Triangular cs D ps) :
    ∀ p ∈ ps, apply cs D (backsolve roots cs D b ps) p.1 = b p.1 := by
  induction ps with
  | nil => simp
  | cons head ps ih =>
    obtain ⟨i,j⟩ := head
    obtain ⟨mem, nz, zeros, tail⟩ := tri
    intro p hp
    simp only [apply, backsolve, dot_addAt _ _ _ _ _ nd, mem, ↓reduceIte]
    rcases List.mem_cons.mp hp with rfl | h
    · simp only [roots.law _ nz]
      grind
    · rw [zeros p h, IntModule.zero_zsmul, AddCommMonoid.add_zero]
      exact ih tail p h

/-- Non-pivot rows must vanish. All the data here concern D alone. -/
structure Echelon (cs : List C) (D : Matrix R C) where
  edits : List (Edit R)
  pivots : List (R × C)
  nd : cs.Nodup
  tri : Triangular cs (reduce edits D) pivots
  cover : ∀ i, (∃ j, (i,j) ∈ pivots) ∨ reduce edits D i = fun _ => 0

variable {cs : List C} {D : Matrix R C}

def Echelon.solve (e : Echelon cs D) (roots : Roots P) (b : R → P) : C → P :=
  backsolve roots cs (reduce e.edits D) (transform e.edits b) e.pivots

theorem Echelon.solves (e : Echelon cs D) (roots : Roots P) (b : R → P) :
    apply cs D (e.solve roots b) = b ↔
      ∀ i, reduce e.edits D i = (fun _ => 0) → transform e.edits b i = 0 := by
  constructor
  · intro h i hz
    rw [← h, row_edits, apply, hz, dot_zero]
  · intro h
    apply injective e.edits
    rw [row_edits]
    funext i
    rcases e.cover i with ⟨j,hj⟩ | hz
    · exact backsolve_exact roots cs _ _ _ e.nd e.tri (i,j) hj
    · rw [apply, hz, dot_zero, h i hz]

theorem Echelon.complete (e : Echelon cs D) (roots : Roots P) (b : R → P) :
    (∃ x, apply cs D x = b) ↔ apply cs D (e.solve roots b) = b := by
  refine ⟨?_, fun h => ⟨_,h⟩⟩
  rintro ⟨x, rfl⟩
  rw [e.solves]
  intro i hz
  rw [row_edits, apply, hz, dot_zero]

/-- Subtract the projection onto the image. -/
def Echelon.normal (e : Echelon cs D) (roots : Roots P) (b : R → P) (i : R) : P :=
  b i - apply cs D (e.solve roots b) i

theorem Echelon.classifies (e : Echelon cs D) (roots : Roots P) (a b : R → P) :
    e.normal roots a = e.normal roots b ↔ ∃ x, apply cs D x = fun i => b i - a i := by
  constructor
  · intro h
    refine ⟨fun j => e.solve roots b j - e.solve roots a j, ?_⟩
    funext i
    have hi := congrFun h i
    unfold normal apply at hi
    rw [apply, dot_sub]
    grind
  · rintro ⟨x, hx⟩
    apply injective e.edits
    unfold normal
    rw [transform_sub, transform_sub, row_edits, row_edits]
    funext i
    rcases e.cover i with ⟨j,hj⟩ | hz
    · have h (c : R → P) :
          apply cs (reduce e.edits D) (e.solve roots c) i = transform e.edits c i :=
        backsolve_exact roots cs _ _ _ e.nd e.tri (i,j) hj
      rw [h a, h b]
      grind
    · have he := congrFun (congrArg (transform e.edits) hx) i
      rw [row_edits, transform_sub, apply, hz, dot_zero] at he
      simp only [apply, hz, dot_zero]
      grind

/-- A row of the accumulated unimodular matrix, computed by replay on
coordinate columns. Rust computes the same functional by reverse edits. -/
def witness (es : List (Edit R)) (i j : R) : Int :=
  transform es (fun r => if r = j then 1 else 0) i

omit [DecidableEq C] in
theorem witness_exact (rs : List R) (nd : rs.Nodup) (full : ∀ i, i ∈ rs)
    (es : List (Edit R)) (i : R) (b : R → P) :
    dot rs (witness es i) b = transform es b i := by
  let I : Matrix R R := fun r j => if r = j then 1 else 0
  have id : apply rs I b = b := by
    funext r
    have aux (s : List R) (hs : s.Nodup) :
        dot s (I r) b = if r ∈ s then b r else 0 := by
      induction s with
      | nil => simp
      | cons j js ih =>
        obtain ⟨fresh, tail⟩ := List.nodup_cons.mp hs
        rw [dot_cons, ih tail]
        by_cases h : r = j
        · subst j
          simp [I, fresh, IntModule.one_zsmul, AddCommMonoid.add_zero]
        · simp [I, h, IntModule.zero_zsmul, AddCommMonoid.zero_add]
    simpa [apply, full] using aux rs nd
  exact (congrFun (row_edits es rs I b) i).symm.trans (congrFun (congrArg (transform es) id) i)

omit [DecidableEq C] in
theorem failed_row (rs : List R) (nd : rs.Nodup) (full : ∀ i, i ∈ rs)
    (es : List (Edit R)) (i : R) (b : R → P) (zero : reduce es D i = (fun _ => 0))
    (nz : transform es b i ≠ 0) :
    (∀ j, dot rs (witness es i) (fun r => D r j) = 0) ∧ dot rs (witness es i) b ≠ 0 := by
  constructor
  · intro j
    rw [witness_exact rs nd full]
    exact congrFun zero j
  · rw [witness_exact rs nd full]
    exact nz

theorem Echelon.alternative (e : Echelon cs D) (roots : Roots P)
    (rs : List R) (nd : rs.Nodup) (full : ∀ i, i ∈ rs) (b : R → P) :
    (¬∃ x, apply cs D x = b) ↔
      ∃ z, (∀ j, dot rs z (fun i => D i j) = 0) ∧ dot rs z b ≠ 0 := by
  constructor
  · rw [e.complete roots, e.solves]
    intro h
    obtain ⟨i,hi⟩ := Classical.not_forall.mp h
    have hz : reduce e.edits D i = (fun _ => 0) := Classical.byContradiction fun ne =>
      hi fun eq => False.elim (ne eq)
    exact ⟨_, failed_row rs nd full e.edits i b hz (fun eq => hi fun _ => eq)⟩
  · rintro ⟨z, cycle, detect⟩
    exact obstruction rs cs D z b cycle detect

end Canon.Torus
