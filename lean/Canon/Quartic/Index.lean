import Std

/-! Compact quartic keys, rank intervals and unbiased sampling. -/
namespace Canon.Quartic.Index

/-- Prefix offset plus the local basis number, with bounds checked. -/
def rank : List Nat → Nat → Nat → Option Nat
  | [], _, _ => none
  | d :: _, 0, j => if j < d then some j else none
  | d :: ds, i+1, j => (rank ds i j).map (d + ·)

/-- Select the first strictly larger cumulative end. Empty blocks are
permitted, including repeated ends and an empty final block. -/
def select : List Nat → Nat → Option (Nat × Nat)
  | [], _ => none
  | d :: ds, k =>
    if k < d then some (0,k) else
      (select ds (k-d)).map fun p => (p.1+1,p.2)

theorem at_offset (ds : List Nat) (i j k : Nat) :
    rank ds i j = some k ↔ j < ds[i]?.getD 0 ∧ k = (ds.take i).sum + j := by
  induction ds generalizing i k with
  | nil => simp [rank]
  | cons d ds ih =>
    cases i with
    | zero => simp [rank]; grind
    | succ i =>
      simp only [rank, Option.map_eq_some_iff, ih, List.getElem?_cons_succ,
        List.take_succ_cons, List.sum_cons]
      grind

theorem inverse (ds : List Nat) (i j k : Nat) :
    select ds k = some (i,j) ↔ rank ds i j = some k := by
  induction ds generalizing i k with
  | nil => simp [rank, select]
  | cons d ds ih =>
    cases i with
    | zero =>
      rw [select, rank]
      split <;> split <;> simp [Option.map_eq_some_iff] <;> grind
    | succ i =>
      rw [select, rank]
      by_cases h : k < d
      · simp [h, Option.map_eq_some_iff]; omega
      · simp only [h, ↓reduceIte, Option.map_eq_some_iff]
        constructor
        · rintro ⟨⟨a,b⟩, ha, e⟩
          simp only [Prod.mk.injEq, Nat.succ.injEq] at e
          exact ⟨k-d, by rw [← ih, ha, e.1, e.2], by omega⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨(i,j), by simpa using (ih i t).mpr ht, rfl⟩

theorem domain (ds : List Nat) (k : Nat) :
    (select ds k).isSome ↔ k < ds.sum := by
  induction ds generalizing k with
  | nil => simp [select]
  | cons d ds ih =>
    rw [select]
    split <;> simp [ih] <;> omega

theorem order {ds : List Nat} {i j a b k l : Nat}
    (hk : rank ds i j = some k) (hl : rank ds a b = some l) :
    k < l ↔ i < a ∨ i = a ∧ j < b := by
  induction ds generalizing i a k l with
  | nil => simp [rank] at hk
  | cons d ds ih =>
    cases i <;> cases a <;> simp [rank, Option.map_eq_some_iff] at hk hl
    · grind
    · grind
    · grind
    · obtain ⟨x,hx,rfl⟩ := hk
      obtain ⟨y,hy,rfl⟩ := hl
      have := ih hx hy
      omega

/-- High nibble first gives the lexicographic ordering on endpoint pairs. -/
theorem nibbles (a b c d : Nat) (ha : a < 12) (hb : b < 12)
    (_hc : c < 12) (hd : d < 12) :
    16*a+b < 256 ∧ (16*a+b)/16 = a ∧ (16*a+b)%16 = b ∧
    (16*a+b < 16*c+d ↔ a < c ∨ a = c ∧ b < d) := by omega


abbrev Edge := Nat × Nat

def used (u v x : Nat) : Nat := (if u = x then 1 else 0) + (if v = x then 1 else 0)

def incidence (x : Nat) : List Edge → Nat
  | [] => 0
  | (u,v)::es => used u v x + incidence x es

def Upper (n : Nat) (es : List Edge) : Prop :=
  ∀ e ∈ es, e.1 ≤ e.2 ∧ e.2 < n

def Sorted (es : List Edge) : Prop := es.Pairwise fun e f => e.1 ≤ f.1

def decode (n : Nat) (r : Nat → Nat) : List Nat → Option (List Edge)
  | [] => some []
  | v :: vs => do
    let u ← (List.range n).find? fun x => decide (0 < r x)
    let es ← decode n (fun x => r x - used u v x) vs
    return (u,v)::es

private theorem absent {es : List Edge} {x n : Nat} (h : Upper n es)
    (lt : ∀ e ∈ es, x < e.1) : incidence x es = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨le, _⟩ := h e (by simp)
    have h₁ := lt e (by simp)
    have h₂ := ih (fun a ha => h a (by simp [ha])) (fun a ha => lt a (by simp [ha]))
    simp [incidence, used, h₂, show e.1 ≠ x by omega, show e.2 ≠ x by omega]

/-- Every residual first endpoint is forced. A loop consumes two places. -/
theorem decode_exact {es : List Edge} {n : Nat} {r : Nat → Nat} (h : Upper n es)
    (s : Sorted es) (hr : ∀ x < n, r x = incidence x es) :
    decode n r (es.map Prod.snd) = some es := by
  induction es generalizing r with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    obtain ⟨le, lt⟩ := h (u,v) (by simp)
    have hu : u < n := Nat.lt_of_le_of_lt le lt
    have hu' : Upper n es := fun a ha => h a (by simp [ha])
    obtain ⟨small, later⟩ := List.pairwise_cons.mp s
    have first : (List.range n).find? (fun x => decide (0 < r x)) = some u := by
      refine List.find?_range_eq_some.mpr ⟨?_, List.mem_range.mpr hu, ?_⟩
      · simp [hr u hu, incidence, used]; omega
      · intro x hx
        have remaining := absent (x := x) hu' (fun a ha => Nat.lt_of_lt_of_le hx (small a ha))
        have hx' : v ≠ x := Nat.ne_of_gt (Nat.lt_of_lt_of_le hx le)
        simp [hr x (by omega), incidence, used, Nat.ne_of_gt hx, hx', remaining]
    have rest : ∀ x < n, r x - used u v x = incidence x es := by
      intro x hx
      simp [hr x hx, incidence]
    simp [decode, first, ih hu' later rest]

theorem quartic_round_trip {es : List Edge} {n : Nat} (h : Upper n es)
    (s : Sorted es) (d : ∀ x < n, incidence x es = 4) :
    decode n (fun _ => 4) (es.map Prod.snd) = some es :=
  decode_exact h s (fun x hx => (d x hx).symm)

/-- Discard the incomplete initial block and split the rest into equal
fibres over the requested ranks. The source has size `u = 2^64` in Rust. -/
def draw (u m word : Nat) : Option Nat :=
  if 0 < m ∧ u % m ≤ word ∧ word < u then some ((word - u % m) % m) else none

def source (u m j i : Nat) : Nat := u % m + (m*i + j)

theorem sample_fibre {u m j : Nat} (hj : j < m) (i : Nat) (hi : i < u/m) :
    draw u m (source u m j i) = some j ∧ (source u m j i - u % m) / m = i := by
  have hm : 0 < m := by omega
  have hdiv : (m*i+j)/m = i := by rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hlt : m*i+j < m*(u/m) := by
    rw [Nat.mul_comm m (u/m)]
    exact (Nat.div_lt_iff_lt_mul hm).mp (by rwa [hdiv])
  have := Nat.mod_add_div u m
  have hw : u % m + (m*i+j) < u := by omega
  simp [draw, source, hm, hw, hdiv, Nat.mod_eq_of_lt hj]

theorem sample_inverse {u m w j : Nat} (h : draw u m w = some j) :
    j < m ∧ (w - u % m) / m < u/m ∧ source u m j ((w - u % m) / m) = w := by
  unfold draw at h
  split at h
  · rename_i hbounds
    obtain ⟨hm, _, _⟩ := hbounds
    cases h
    refine ⟨Nat.mod_lt _ hm, (Nat.div_lt_iff_lt_mul hm).mpr ?_, ?_⟩
    · rw [Nat.mul_comm]
      have := Nat.mod_add_div u m
      omega
    · rw [source, Nat.div_add_mod]
      omega
  · contradiction


/-- Binary search on the half-open interval, including the end sentinel. -/
def lower (before : Nat → Bool) (lo hi : Nat) : Nat :=
  if lo < hi then
    let mid := lo + (hi-lo)/2
    if before mid then lower before (mid+1) hi else lower before lo mid
  else lo
termination_by hi-lo
decreasing_by all_goals omega

theorem lower_exact {p : Nat → Bool} {lo hi answer : Nat} (h : lo ≤ answer)
    (e : answer ≤ hi) (cut : ∀ i, lo ≤ i → i < hi → (p i ↔ i < answer)) :
    lower p lo hi = answer := by
  induction lo, hi using lower.induct p with
  | case1 lo hi lt mid yes ih =>
    rw [lower, ite_eq_left lt]
    dsimp only
    rw [ite_eq_left yes]
    have b := (cut mid (by unfold mid; omega) (by unfold mid; omega)).mp yes
    exact ih b e (fun i a => cut i (by unfold mid at a; omega))
  | case2 lo hi lt mid no ih =>
    rw [lower, ite_eq_left lt]
    dsimp only
    rw [ite_eq_right no]
    have b := mt (cut mid (by unfold mid; omega) (by unfold mid; omega)).mpr no
    exact ih h (by omega) (fun i a c => cut i a (by unfold mid at c; omega))
  | case3 lo hi ge => rw [lower, ite_eq_right ge]; omega

/-- At fixed degree, each scalar rank selects the unique sorted key.
The ordering may be any strict order on keys. -/
theorem scalar_inverse {α : Type} {lt : α → α → Prop} [DecidableRel lt]
    (asym : ∀ a b, lt a b → ¬lt b a) (ks : List α) (s : ks.Pairwise lt)
    (i : Nat) (hi : i < ks.length) :
    lower (fun j => decide (lt (ks[j]?.getD ks[i]) ks[i])) 0 ks.length = i := by
  apply lower_exact (Nat.zero_le _) (Nat.le_of_lt hi)
  intro j _ hj
  simp only [List.getElem?_eq_getElem hj, Option.getD_some, decide_eq_true_eq]
  have ord := List.pairwise_iff_getElem.mp s
  constructor
  · intro l
    by_cases h : i = j
    · subst j; exact False.elim (asym _ _ l l)
    · apply Classical.byContradiction
      intro ge
      exact asym _ _ l (ord i j hi hj (by omega))
  · exact ord j i hj hi

end Canon.Quartic.Index
