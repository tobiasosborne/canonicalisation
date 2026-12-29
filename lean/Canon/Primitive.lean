import Std

/-!
Completed quartic scalar graphs, as raw lists of edge occurrences.
Cuts are tested on one side only. No a priori simplicity, connectivity,
isomorphism representative or promise about a producer is used.
-/

namespace Canon.Primitive

abbrev Edge := Nat × Nat
abbrev Edges := List Edge
abbrev Side := Nat → Bool

def card (n : Nat) (s : Side) := (List.range n).countP s

def degree (es : Edges) (v : Nat) :=
  es.countP (·.1 == v) + es.countP (·.2 == v)

def inside (s : Side) (e : Edge) := s e.1 && s e.2

def width (es : Edges) (s : Side) := es.countP fun e => s e.1 != s e.2

def Good (n : Nat) (es : Edges) : Prop :=
  3 ≤ n ∧ es.length = 2 * n ∧
  (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) ∧
  ∀ v < n, degree es v = 4

def Primitive (n : Nat) (es : Edges) : Prop :=
  ∀ s, 2 ≤ card n s → card n s + 2 ≤ n → 4 < width es s

variable {n k : Nat} {es : Edges}

private def volume (es : Edges) (s : Side) :=
  es.countP (fun e => s e.1) + es.countP (fun e => s e.2)

private def restrict (n : Nat) (s : Side) : Side := fun v => decide (v < n) && s v

private theorem next (s : Side) (v : Nat) :
    (if restrict (n + 1) s v then 1 else 0) =
    (if restrict n s v then 1 else 0) + (if s n then if v == n then 1 else 0 else 0) := by
  by_cases h : v = n
  · subst v; simp [restrict]
  · have eq : v < n + 1 ↔ v < n := by omega
    simp [restrict, eq, h]

private theorem volume_succ (s : Side) :
    volume es (restrict (n + 1) s) =
      volume es (restrict n s) + (if s n then degree es n else 0) := by
  induction es with
  | nil => simp [volume, degree]
  | cons e es ih =>
    simp only [volume, degree, List.countP_cons, next] at *
    by_cases hs : s n <;> simp only [hs, Bool.false_eq_true, ite_false, ite_true] at * <;> omega

private theorem regular (s : Side) (h : ∀ v < n, degree es v = 4) :
    volume es (restrict n s) = 4 * card n s := by
  induction n with
  | zero => simp [volume, restrict, card]
  | succ n ih =>
    rw [volume_succ, ih (fun v hv => h v (by omega)), h n (by omega)]
    simp only [card, List.range_succ, List.countP_append, List.countP_cons,
      List.countP_nil]
    split <;> omega

private theorem ends (s : Side) :
    volume es s = 2 * es.countP (inside s) + width es s := by
  induction es with
  | nil => simp [volume, width]
  | cons e es ih =>
    simp only [volume, width, List.countP_cons] at *
    cases h : s e.1 <;> cases g : s e.2 <;> simp [inside, h, g] <;> omega

/-- Cut identity, counting parallel edge copies separately. -/
theorem handshake (h : Good n es) (s : Side) :
    4 * card n s = 2 * es.countP (inside s) + width es s := by
  rw [← regular s h.2.2.2, ← ends]
  unfold volume
  congr 1
  · exact List.countP_congr fun e he => by simp [restrict, (h.2.2.1 e he).1]
  · exact List.countP_congr fun e he => by simp [restrict, (h.2.2.1 e he).2.1]

def other (k : Nat) : Side := fun v => v != k
def delete (es : Edges) (k : Nat) := es.filter (inside (other k))

private theorem erase_degree (k : Nat) (h : ∀ e ∈ es, e.1 ≠ e.2) :
    (delete es k).length + degree es k = es.length := by
  induction es with
  | nil => simp [delete, degree]
  | cons e es ih =>
    obtain ⟨hne, ht⟩ := List.forall_mem_cons.mp h
    specialize ih ht
    simp only [delete, ← List.countP_eq_length_filter, degree, List.countP_cons,
      List.length_cons] at *
    by_cases a : e.1 = k <;> by_cases b : e.2 = k <;>
      simp [inside, other, a, b] <;> omega

/-- Every deletion gives exactly twice its expected loop order in internal edges. -/
theorem delete_length (h : Good n es) (hk : k < n) :
    (delete es k).length = 2 * (n - 2) := by
  have eq := erase_degree (es := es) k fun e he => (h.2.2.1 e he).2.2
  rw [h.2.2.2 k hk, h.2.1] at eq
  omega

private theorem count_delete {s : Side} (hk : s k = false) :
    (delete es k).countP (inside s) = es.countP (inside s) := by
  rw [delete, List.countP_filter]
  apply List.countP_congr
  intro e _
  by_cases a : e.1 = k <;> by_cases b : e.2 = k <;> simp [inside, other, a, b, hk]

private theorem opposite (s : Side) : card n (fun v => !s v) + card n s = n := by
  induction n with
  | zero => simp [card]
  | succ n ih =>
    simp only [card, List.range_succ, List.countP_append, List.countP_cons,
      List.countP_nil] at *
    cases s n <;> simp <;> omega

private theorem symmetric (s : Side) : width es (fun v => !s v) = width es s := by
  apply List.countP_congr
  intro e _
  simp

/-- Strict induced-subgraph density on the remaining vertices. -/
def SparseAfter (n : Nat) (es : Edges) (k : Nat) : Prop :=
  ∀ s : Side, s k = false → 2 ≤ card n s → card n s + 2 ≤ n →
    (delete es k).countP (inside s) + 2 < 2 * card n s

/-- A single chosen deletion detects *every* forbidden cut. -/
theorem primitive_iff_sparse (h : Good n es) (k : Nat) :
    Primitive n es ↔ SparseAfter n es k := by
  have one (s : Side) (hk : s k = false) :
      4 < width es s ↔ (delete es k).countP (inside s) + 2 < 2 * card n s := by
    rw [count_delete hk]
    have := handshake h s
    omega
  constructor
  · intro p s hk lo hi
    exact (one s hk).mp (p s lo hi)
  · intro d s lo hi
    cases hk : s k with
    | false => exact (one s hk).mpr (d s hk lo hi)
    | true =>
      have := opposite (n := n) s
      rw [← symmetric s]
      apply (one _ (by simp [hk])).mpr
      exact d _ (by simp [hk]) (by omega) (by omega)

/-- Strict power counting on arbitrary proper subgraphs. Vertices may
include isolated ones. The edge list is a sublist of the deletion,
so that even parallel copies have separate identities. -/
def Subgraphs (n : Nat) (es : Edges) (k : Nat) : Prop :=
  (delete es k).length = 2 * (n - 2) ∧
  ∀ (s : Side) (fs : Edges), s k = false → 2 ≤ card n s →
    fs.Sublist (delete es k) → (∀ e ∈ fs, inside s e = true) →
    (card n s < n - 1 ∨ fs.length < (delete es k).length) →
    fs.length + 2 < 2 * card n s

theorem primitive_iff_subgraphs (h : Good n es) (hk : k < n) :
    Primitive n es ↔ Subgraphs n es k := by
  rw [primitive_iff_sparse h k]
  have len := delete_length h hk
  constructor
  · refine fun d => ⟨len, ?_⟩
    intro s fs sk lo sub ins proper
    have le := sub.length_le
    by_cases small : card n s + 2 ≤ n
    · have bound := d s sk lo small
      have count := sub.countP_le (p := inside s)
      rw [List.countP_eq_length.mpr ins] at count
      omega
    · omega
  · intro p s sk lo hi
    rw [List.countP_eq_length_filter]
    exact p.2 s _ sk lo List.filter_sublist (fun _ he => (List.mem_filter.mp he).2)
      (.inl (by omega))

/-! ## The executable checker -/

def valid (n : Nat) (es : Edges) : Bool :=
  decide (3 ≤ n) && es.length == 2 * n &&
    es.all (fun e => decide (e.1 < n) && decide (e.2 < n) && e.1 != e.2) &&
    (List.range n).all fun v => degree es v == 4

theorem valid_iff : valid n es = true ↔ Good n es := by
  simp [valid, Good, List.all_eq_true, and_assoc]

private theorem mask_exists (n : Nat) (s : Side) :
    ∃ m < 2 ^ n, ∀ i < n, m.testBit i = s i := by
  induction n with
  | zero => exact ⟨0, by decide, fun i h => by omega⟩
  | succ n ih =>
    obtain ⟨m, hm, eq⟩ := ih
    rw [Nat.pow_succ]
    cases hs : s n with
    | false =>
      refine ⟨m, by omega, ?_⟩
      intro i hi
      by_cases h : i = n
      · subst i; exact (Nat.testBit_lt_two_pow hm).trans hs.symm
      · exact eq i (by omega)
    | true =>
      refine ⟨2 ^ n + m, by omega, ?_⟩
      intro i hi
      by_cases h : i = n
      · subst i
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hm, hs]
        rfl
      · have lt : i < n := by omega
        rw [Nat.testBit_two_pow_add_gt lt, eq i lt]

/-- Every deletion side omitting the final vertex fits in the lower n-1 bits. -/
private theorem mask_last (h : Good n es) (s : Side) (last : s (n - 1) = false) :
    ∃ m < 2 ^ (n - 1), card n m.testBit = card n s ∧ width es m.testBit = width es s := by
  obtain ⟨m, hm, eq⟩ := mask_exists (n - 1) s
  have same (i : Nat) (hi : i < n) : m.testBit i = s i := by
    by_cases small : i < n - 1
    · exact eq i small
    · rw [show i = n - 1 by omega, Nat.testBit_lt_two_pow hm, last]
  refine ⟨m, hm, List.countP_congr (fun i hi => by rw [same i (List.mem_range.mp hi)]), ?_⟩
  exact List.countP_congr fun e he => by
    obtain ⟨a, b, _⟩ := h.2.2.1 e he
    rw [same _ a, same _ b]

/-- A tail-recursive universal test, without allocating an exponential list. -/
private def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | m + 1 => p m && every p m

private theorem every_iff (p : Nat → Bool) :
    every p n = true ↔ ∀ m < n, p m = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨top, prev⟩ m hm
      by_cases h : m = n
      · exact h.symm ▸ top
      · exact prev m (by omega)
    · exact fun f => ⟨f n (by omega), fun m hm => f m (by omega)⟩

def passes (n : Nat) (es : Edges) (m : Nat) : Bool :=
  let c := card n m.testBit
  decide (2 ≤ c → c + 2 ≤ n → 4 < width es m.testBit)

def check (n : Nat) (es : Edges) : Bool :=
  valid n es && every (passes n es) (2 ^ (n - 1))

theorem check_iff : check n es = true ↔ Good n es ∧ Primitive n es := by
  rw [check, Bool.and_eq_true, valid_iff, every_iff]
  apply and_congr_right
  intro h
  simp only [passes, decide_eq_true_eq]
  constructor
  · intro test
    have side (s : Side) (last : s (n - 1) = false)
        (lo : 2 ≤ card n s) (hi : card n s + 2 ≤ n) : 4 < width es s := by
      obtain ⟨m, hm, c, w⟩ := mask_last h s last
      rw [← w]
      exact test m hm (by omega) (by omega)
    intro s lo hi
    cases hs : s (n - 1) with
    | false => exact side s hs lo hi
    | true =>
      have := opposite (n := n) s
      rw [← symmetric s]
      exact side _ (by simp [hs]) (by omega) (by omega)
  · intro p m _
    exact p m.testBit

/-- Acceptance is equivalent to strict subgraph power counting at *any*
chosen root, including the correct total number of edges. -/
theorem check_iff_deletion (hk : k < n) :
    check n es = true ↔ Good n es ∧ Subgraphs n es k := by
  rw [check_iff]
  exact and_congr_right fun h => primitive_iff_subgraphs h hk

def reject (n : Nat) (es : Edges) (mask size : Nat) : Bool :=
  valid n es && decide (mask < 2 ^ n) && !passes n es mask && width es mask.testBit == size

theorem reject_sound {mask size : Nat} (hr : reject n es mask size = true) :
    Good n es ∧ width es mask.testBit = size ∧ size ≤ 4 ∧
      ∀ k < n, ¬Subgraphs n es k := by
  simp [reject, valid_iff, passes] at hr
  obtain ⟨⟨⟨g, _⟩, lo, hi, small⟩, eq⟩ := hr
  refine ⟨g, eq, by omega, ?_⟩
  intro k hk p
  have := (primitive_iff_subgraphs g hk).mpr p mask.testBit lo hi
  omega

theorem reject_complete (h : Good n es) (hp : ¬ Primitive n es) :
    ∃ mask size, reject n es mask size = true := by
  have fail : ¬ check n es = true := fun c => hp (check_iff.mp c).2
  rw [check, Bool.and_eq_true, valid_iff, every_iff] at fail
  have no : ¬ ∀ m < 2 ^ (n - 1), passes n es m = true := fun t => fail ⟨h, t⟩
  obtain ⟨m, hm, bad⟩ := Classical.not_forall.mp no |>.imp fun _ h' => not_imp.mp h'
  have bound : 2 ^ (n - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨m, width es m.testBit, by simp [reject, valid_iff, h, show m < 2 ^ n by omega, bad]⟩

/-! ## Connectivity after deletion -/

private theorem singleton (h : Good n es) {s : Side} (hc : card n s = 1) :
    width es s = 4 := by
  have none : es.countP (inside s) = 0 := by
    rw [List.countP_eq_zero]
    intro e he both
    obtain ⟨hu, hv, ne⟩ := h.2.2.1 e he
    simp only [inside, Bool.and_eq_true] at both
    obtain ⟨su, sv⟩ := both
    rw [card, List.countP_eq_length_filter] at hc
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hc
    have only (i : Nat) (hi : i < n) (si : s i = true) : i = x := by
      have m := List.mem_filter.mpr ⟨List.mem_range.mpr hi, si⟩
      simpa [hx] using m
    exact ne ((only _ hu su).trans (only _ hv sv).symm)
  have := handshake h s
  omega

theorem boundary (h : Good n es) (p : Primitive n es) {s : Side}
    (lo : 0 < card n s) (hi : card n s < n) : 4 ≤ width es s := by
  by_cases small : card n s = 1
  · rw [singleton h small]; omega
  by_cases large : card n s + 1 = n
  · have := opposite (n := n) s
    rw [← symmetric s]
    rw [singleton h (s := fun v => !s v) (by omega)]; omega
  exact Nat.le_of_lt (p _ (by omega) (by omega))

def away (k : Nat) (s : Side) : Side := fun v => other k v && s v

private theorem parts (s : Side) (hk : k < n) :
    card n (away k s) + card n (away k (fun v => !s v)) + 1 = n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : k = n
    · subst k
      have same (t : Side) : card (n + 1) (away n t) = card n t := by
        simp only [card, List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
        have eq : (List.range n).countP (away n t) = (List.range n).countP t := by
          apply List.countP_congr
          intro v hv
          simp [away, other, Nat.ne_of_lt (List.mem_range.mp hv)]
        simp [eq, away, other]
      rw [same, same]
      have := opposite (n := n) s
      omega
    · specialize ih (by omega)
      simp only [card, List.range_succ, List.countP_append, List.countP_cons,
        List.countP_nil, away, other] at *
      by_cases hh : s n = true <;> simp [Ne.symm h, hh] <;> omega

private theorem boundaries (s : Side) (h : ∀ e ∈ es, e.1 ≠ e.2) :
    width es (away k s) + width es (away k (fun v => !s v)) =
      2 * width (delete es k) s + degree es k := by
  induction es with
  | nil => simp [width, delete, degree]
  | cons e es ih =>
    obtain ⟨hne, ht⟩ := List.forall_mem_cons.mp h
    specialize ih ht
    simp only [width, delete, List.countP_filter, degree, List.countP_cons] at *
    cases a : (e.1 == k) <;> cases b : (e.2 == k)
    case true.true => exact False.elim (hne ((beq_iff_eq.mp a).trans (beq_iff_eq.mp b).symm))
    all_goals
      cases x : s e.1 <;> cases y : s e.2 <;>
        simp [away, other, inside, bne, a, b, x, y] at * <;> omega

/-- No disconnection or bridge survives as a possibility in *any*
decompletion. The two sides need only contain a remaining vertex each. -/
theorem deletion_connected (ok : check n es = true) (hk : k < n) (s : Side)
    (left : 0 < card n (away k s)) (right : 0 < card n (away k (fun v => !s v))) :
    2 ≤ width (delete es k) s := by
  obtain ⟨h, p⟩ := check_iff.mp ok
  have := parts s hk
  have a := boundary h p left (by omega)
  have b := boundary h p right (by omega)
  have c := boundaries (k := k) (es := es) s (fun e he => (h.2.2.1 e he).2.2)
  rw [h.2.2.2 k hk] at c
  omega

end Canon.Primitive
