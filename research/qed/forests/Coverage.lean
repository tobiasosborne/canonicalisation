import Std

/-! Arithmetic reduction and complete path templates, independent of the ambient circle. -/
namespace Forests

/-- A proper full circle omits some chord. With no closed fermion cycle
the selected fermion edges form paths (count isolated vertices too).
Each path contributes two external fermion legs. -/
theorem one_path {N paths photons : Nat}
    (many : 4 ≤ N)
    (proper : paths = 0 → N + 2 ≤ photons)
    (uv : 3 * paths + photons ≤ 4) :
    paths = 1 ∧ photons ≤ 1 := by omega

/-- The selected graph consists of a line on [0,width) and chords.
Every chord edge is redundant. A line edge after i is redundant iff
a chord crosses that cut. -/
structure Pair where
  l : Nat
  r : Nat
  deriving DecidableEq, Repr

def Pair.spans (p : Pair) (i : Nat) : Prop := p.l ≤ i ∧ i < p.r

def Covered (w : Nat) (pairs : List Pair) : Prop :=
  ∀ i, i+1 < w → ∃ p ∈ pairs, p.spans i

theorem single_template (w : Nat) (a : Pair) (ends : a.l < a.r ∧ a.r < w)
    (uv : w ≤ 3) :
    Covered w [a] ↔ a.l = 0 ∧ a.r+1 = w ∧ (w = 2 ∨ w = 3) := by
  simp only [Covered, List.mem_singleton, exists_eq_left, Pair.spans]
  constructor
  · intro h
    have := h 0 (by omega)
    have := h (w-2) (by omega)
    omega
  · intros
    omega

/-- Name chords by increasing first endpoint. The eight possible rows in
the order abba, abab, axbba, abxba, abbxa, axbab, abxab, abaxb. -/
def parents : List (Nat × Pair × Pair) :=
  [(4, ⟨0,3⟩, ⟨1,2⟩), (4, ⟨0,2⟩, ⟨1,3⟩),
   (5, ⟨0,4⟩, ⟨2,3⟩), (5, ⟨0,4⟩, ⟨1,3⟩), (5, ⟨0,4⟩, ⟨1,2⟩),
   (5, ⟨0,3⟩, ⟨2,4⟩), (5, ⟨0,3⟩, ⟨1,4⟩), (5, ⟨0,2⟩, ⟨1,4⟩)]

def line (w : Nat) (a b : Pair) : Prop :=
  a.l = 0 ∧ b.l < a.r ∧ (a.r+1 = w ∨ b.r+1 = w)

instance (w : Nat) (a b : Pair) : Decidable (line w a b) := by
  unfold line
  infer_instance

theorem two_cuts (w : Nat) (a b : Pair)
    (ends : a.l < a.r ∧ b.l < b.r ∧ a.r < w ∧ b.r < w)
    (distinct : a.l < b.l ∧ b.l ≠ a.r ∧ b.r ≠ a.r) :
    Covered w [a,b] ↔ line w a b := by
  simp only [Covered, List.mem_cons, List.not_mem_nil, or_false,
    or_and_right, exists_or, exists_eq_left, Pair.spans, line]
  constructor
  · intro h
    have fst := h 0 (by omega)
    have lst := h (w-2) (by omega)
    have mid := h (b.l-1) (by omega)
    omega
  · intro h i hi
    omega

private theorem positions (w i j : Nat) (h : 0 < i ∧ i < j ∧ j+1 < w ∧ w ≤ 5) :
    (w = 4 ∧ i = 1 ∧ j = 2) ∨ (w = 5 ∧ i = 2 ∧ j = 3) ∨
    (w = 5 ∧ i = 1 ∧ j = 3) ∨ (w = 5 ∧ i = 1 ∧ j = 2) := by
  have hw : w = 4 ∨ w = 5 := by omega
  have hi : i = 1 ∨ i = 2 := by omega
  have hj : j = 2 ∨ j = 3 := by omega
  rcases hw with rfl|rfl <;> rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    first | decide | omega

theorem pair_template (w : Nat) (a b : Pair)
    (ends : a.l < a.r ∧ b.l < b.r ∧ a.r < w ∧ b.r < w)
    (distinct : a.l < b.l ∧ b.l ≠ a.r ∧ b.r ≠ a.r) (uv : w ≤ 5) :
    Covered w [a,b] ↔ (w,a,b) ∈ parents := by
  rw [two_cuts w a b ends distinct]
  constructor
  · rcases a with ⟨al,ar⟩
    rcases b with ⟨bl,br⟩
    simp only [line] at *
    rintro ⟨rfl, mid, last⟩
    by_cases h : br < ar
    · have ha : ar = w-1 := by omega
      subst ar
      rcases positions w bl br (by omega) with
        ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide
    · have hb : br = w-1 := by omega
      subst br
      rcases positions w bl ar (by omega) with
        ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide
  · have all : ∀ row ∈ parents, line row.1 row.2.1 row.2.2 := by decide
    exact all (w,a,b)

def children (a b : Pair) : List Pair :=
  [a,b].filter (fun p => p.r ≤ p.l + 2)

theorem child_iff (a b p : Pair) :
    p ∈ children a b ↔ (p = a ∨ p = b) ∧ p.r ≤ p.l + 2 := by
  simp [children]

/-- Endpoints determine each child. Both children can occur only in
the alternating self-energy, and then share the middle fermion line. -/
theorem nested_table :
    parents.map (fun (_,a,b) => children a b) =
      [[⟨1,2⟩], [⟨0,2⟩,⟨1,3⟩], [⟨2,3⟩], [⟨1,3⟩], [⟨1,2⟩],
        [⟨2,4⟩], [], [⟨0,2⟩]] := by decide

/-- If all successive colours agree on an interval, the endpoints agree. -/
private theorem chain (c : Nat → Bool) (x y : Nat) (h : x ≤ y)
    (same : ∀ j, x ≤ j → j < y → c j = c (j+1)) : c x = c y := by
  induction y with
  | zero => have : x = 0 := by omega
            rw [this]
  | succ y ih =>
    by_cases e : x = y+1
    · rw [e]
    · exact (ih (by omega) (fun j hj h' => same j hj (by omega))).trans
        (same y (by omega) (by omega))

/-- After removing line i, no binary colouring constant on surviving
edges separates its endpoints. This is the cut test for non-bridges. -/
def Redundant (w i : Nat) (pairs : List Pair) : Prop :=
  ∀ c : Nat → Bool, (∀ j, j+1 < w → j ≠ i → c j = c (j+1)) →
    (∀ p ∈ pairs, c p.l = c p.r) → c i = c (i+1)

theorem no_bridge_iff (w : Nat) (pairs : List Pair)
    (ends : ∀ p ∈ pairs, p.l < p.r ∧ p.r < w) :
    (∀ i, i+1 < w → Redundant w i pairs) ↔ Covered w pairs := by
  constructor
  · intro test i hi
    apply Classical.byContradiction
    intro miss
    have e := test i hi (fun j => decide (j ≤ i))
      (by intro j _ hj
          simp only [decide_eq_decide]
          omega)
      (by intro p hp
          have h := ends p hp
          have cut : ¬ p.spans i := fun s => miss ⟨p,hp,s⟩
          unfold Pair.spans at cut
          simp only [decide_eq_decide]
          omega)
    simp at e
    omega
  · intro cover i hi c along jump
    obtain ⟨p,hp,l,r⟩ := cover i hi
    have h := ends p hp
    have left := chain c p.l i l (fun j _ hj => along j (by omega) (by omega))
    have right := chain c (i+1) p.r r (fun j hj _ => along j (by omega) (by omega))
    exact left.symm.trans ((jump p hp).trans right.symm)

theorem overlap (a b : Pair) (distinct : a.l < b.l ∧ b.l ≠ a.r ∧ b.r ≠ a.r)
    (short : a.r ≤ a.l+2 ∧ b.r ≤ b.l+2) (ends : b.l < b.r)
    (touch : b.l ≤ a.r) :
    b.l = a.l+1 ∧ a.r = a.l+2 ∧ b.r = a.l+3 := by omega

end Forests
