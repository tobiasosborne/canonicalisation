import Canon.ArrayParity

/-!
# Insertion of a labelled photon into a fermion gap

Identify the input and output copies of each external label only for
addressing a permutation. A fermionic wiring is then a bijection on
vertices plus boundary names. `none` denotes the new externally marked
vertex and `some x` an old port. No vertex labels are quotiented here.
-/
namespace Canon.QEDInsertion

open CycleSymmetry (Bij)
variable {α : Type} [DecidableEq α]

/-- Replace i → p i by i → fresh → p i. -/
def split (p : α → α) (i : α) : Option α → Option α
  | none => some (p i)
  | some x => if x = i then none else some (p x)

private theorem unsplit {p q : α → α} (left : ∀ x, q (p x) = x) (i : α) (v : Option α) :
    split q (p i) (split p i v) = v := by
  cases v with
  | none => simp [split]
  | some x =>
    by_cases h : x = i
    · simp [split, h, left]
    · have h' : p x ≠ p i := fun e => h (by simpa [left] using congrArg q e)
      simp [split, h, h', left]

/-- The excluded fixed point would be an isolated one-vertex circle
bearing only the new external photon. -/
abbrev Extension (α : Type) := {q : Bij (Option α) (Option α) // q none ≠ none}

def insert (p : Bij α α) (i : α) : Extension α :=
  ⟨⟨split p.toFun i, split p.inv (p i), unsplit p.left i, by
    intro x
    have h := unsplit p.right (p i) x
    rw [p.left] at h
    exact h⟩, by simp [split]⟩

/-- Suppress the marked vertex. The default is unreachable for a
bijection that moves the marked vertex. -/
def close (q : Option α → Option α) (x : α) : α :=
  match q (some x) with
  | some y => y
  | none => (q none).getD x

omit [DecidableEq α] in
private theorem close_left {p q : Option α → Option α} (left : ∀ x, q (p x) = x)
    (moves : p none ≠ none) (x : α) : close q (close p x) = x := by
  cases h : p (some x) with
  | some y =>
    have : q (some y) = some x := h ▸ left (some x)
    simp [close, h, this]
  | none =>
    have hx : q none = some x := h ▸ left (some x)
    cases e : p none with
    | none => exact (moves e).elim
    | some y =>
      have hy : q (some y) = none := e ▸ left none
      simp [close, h, e, hx, hy]

omit [DecidableEq α] in
private theorem inv_moves (q : Extension α) : q.val.inv none ≠ none := by
  intro eq
  exact q.property ((congrArg q.val.toFun eq).symm.trans (q.val.right none))

def erase (q : Extension α) : Bij α α :=
  ⟨close q.val.toFun, close q.val.inv, close_left q.val.left q.property,
   close_left q.val.right (inv_moves q)⟩

/-- The unique incoming gap of the newly marked point. -/
def gap (q : Extension α) : α :=
  (q.val.inv none).get (Option.isSome_iff_ne_none.mpr (inv_moves q))

omit [DecidableEq α] in
theorem gap_eq (q : Extension α) : some (gap q) = q.val.inv none :=
  Option.some_get _

theorem erase_insert (p : Bij α α) (i : α) : erase (insert p i) = p := by
  apply Bij.ext
  intro x
  change close (split p.toFun i) x = p x
  by_cases h : x = i <;> simp [split, close, h]

theorem gap_insert (p : Bij α α) (i : α) : gap (insert p i) = i := by
  apply Option.some.inj
  rw [gap_eq]
  change some (p.inv (p i)) = some i
  rw [p.left]

theorem insert_erase (q : Extension α) : insert (erase q) (gap q) = q := by
  apply Subtype.ext
  apply Bij.ext
  intro v
  change split (close q.val.toFun) (gap q) v = q.val v
  have hit : q.val (some (gap q)) = none := by rw [gap_eq, q.val.right]
  cases v with
  | none =>
    cases h : q.val none with
    | none => exact (q.property h).elim
    | some y => simp [split, close, hit, h]
  | some x =>
    by_cases eq : x = gap q
    · simp [eq, split, hit]
    · cases h : q.val (some x) with
      | none => exact (eq (Option.some.inj (q.val.inj (h.trans hit.symm)))).elim
      | some y => simp [split, close, eq, h]

/-- Exact fibre: an old wiring and one choice from all old ports. -/
def insertBij (α : Type) [DecidableEq α] : Bij (Bij α α × α) (Extension α) where
  toFun p := insert p.1 p.2
  inv q := (erase q, gap q)
  left p := by simp [erase_insert, gap_insert]
  right := insert_erase

/-- Transporting a marked insertion is equivalent to transporting the old
wiring and its gap. The external photon distinguishes the new point. -/
theorem insertion_iso (p q : Bij α α) (i j : α) (e : Bij α α) :
    (∀ v, (split p.toFun i v).map e.toFun = split q.toFun j (v.map e.toFun)) ↔
      e i = j ∧ ∀ x, e (p x) = q (e x) := by
  constructor
  · intro h
    have hit := h (some i)
    simp [split] at hit
    refine ⟨hit, fun x => ?_⟩
    by_cases eq : x = i
    · simpa [split, eq, hit] using h none
    · have ne : e x ≠ j := fun b => eq (e.inj (b.trans hit.symm))
      simpa [split, eq, ne] using h (some x)
  · rintro ⟨rfl, f⟩ v
    cases v with
    | none => simp [split, f]
    | some x =>
      by_cases eq : x = i
      · simp [split, eq]
      · simp [split, eq, show e x ≠ e i from fun h => eq (e.inj h), f]

/-- Swapping two named sinks pairs opposite physical signs, for any
fixed number of closed fermion loops. -/
theorem exchange {f : Nat} {i j : Fin f} (ne : i ≠ j) (p : ArrayParity.Sym f)
    (loops : Nat) :
    (Wreath.parity (p.trans (ArrayParity.switch i j)) ^^ decide (loops % 2 = 1)) =
      !(Wreath.parity p ^^ decide (loops % 2 = 1)) := by
  rw [ArrayParity.parity_mul, ArrayParity.parity_switch ne]
  cases Wreath.parity p <;> cases decide (loops % 2 = 1) <;> rfl

end Canon.QEDInsertion
