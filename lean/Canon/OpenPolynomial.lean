import Canon.OpenCount
import Canon.Combinatorics

/-!
# The gluing polynomial

Multiply one small polynomial per colour. A single requested coefficient
only needs a moving interval of partial products. The result is the order
of the very same predicate on partial bijections as in `Canon.OpenCount`.
-/

namespace Canon.Open.PairCount

/-- Assign distinct names from a pool of size `b` to `k` slots. -/
def falling (b : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => falling b k * (b-k)

theorem falling_cons (b k : Nat) : falling b (k+1) = b * falling (b-1) k := by
  induction k with
  | zero => simp [falling]
  | succ k ih =>
    rw [falling, ih, falling.eq_2 (b-1) k, Nat.mul_assoc]
    congr 2
    omega

private theorem falling_zero {b k : Nat} (h : b < k) : falling b k = 0 := by
  cases k with
  | zero => omega
  | succ k => rw [falling, Nat.sub_eq_zero_of_le (by omega), Nat.mul_zero]

/-- `u a b r` is the one-colour coefficient at degree `r`. -/
def u (a b r : Nat) : Nat := binomial a r * falling b r

@[simp] theorem u_zero (a b : Nat) : u a b 0 = 1 := by simp [u, falling, binomial]

theorem u_support {a b k : Nat} (h : min a b < k) : u a b k = 0 := by
  by_cases ha : a < k
  · rw [u, binomial_zero ha, Nat.zero_mul]
  · rw [u, falling_zero (by omega : b < k), Nat.mul_zero]

/-- The extra slot can stay free or choose any one of `b` partners. -/
theorem u_slot (a b k : Nat) : u (a+1) b (k+1) = u a b (k+1) + b * u a (b-1) k := by
  unfold u
  rw [binomial, Nat.add_mul, falling_cons]
  ac_rfl

/-- The multiplicative update uses an exact division, even at the edge
of the support or when one of the two populations is zero. -/
theorem u_step (a b k : Nat) :
    u a b (k+1) * (k+1) = u a b k * (a-k) * (b-k) := by
  unfold u
  rw [Nat.mul_right_comm, binomial_next, falling]
  ac_rfl

theorem u_quotient (a b k : Nat) :
    u a b (k+1) = u a b k * (a-k) * (b-k) / (k+1) := by
  rw [← u_step, Nat.mul_div_cancel _ (by omega : 0 < k+1)]

/-- Ordinary polynomial multiplication, expressed coefficient by coefficient. -/
def conv (f g : Nat → Nat) (k : Nat) : Nat :=
  ((List.range (k+1)).map fun i => f i * g (k-i)).sum

private theorem sum_scale (f g : Nat → Nat) (m : Nat) (l : List Nat) :
    (l.map fun i => f i + m * g i).sum = (l.map f).sum + m * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
    omega

private theorem sum_front (f : Nat → Nat) (n : Nat) :
    ((List.range (n+1)).map f).sum =
        f 0 + ((List.range n).map fun i => f (i+1)).sum := by
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  rfl

private theorem sum_last (f : Nat → Nat) (n : Nat) :
    ((List.range (n+1)).map f).sum = ((List.range n).map f).sum + f n := by
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

@[simp] theorem conv_zero (f g : Nat → Nat) : conv f g 0 = f 0 * g 0 := by simp [conv]

theorem conv_left (a b k : Nat) (g : Nat → Nat) :
    conv (u (a+1) b) g (k+1) =
      conv (u a b) g (k+1) + b * conv (u a (b-1)) g k := by
  unfold conv
  rw [sum_front _ (k+1), sum_front (fun i => u a b i * g (k+1-i)) (k+1)]
  simp only [u_zero, u_slot, Nat.succ_sub_succ_eq_sub, Nat.add_mul, Nat.mul_assoc b]
  rw [sum_scale (fun i => u a b (i+1) * g (k-i)) (fun i => u a (b-1) i * g (k-i))]
  omega

theorem conv_right (f g h v : Nat → Nat) (b k : Nat)
    (start : h 0 = g 0) (step : ∀ j, h (j+1) = g (j+1) + b * v j) :
    conv f h (k+1) = conv f g (k+1) + b * conv f v k := by
  unfold conv
  rw [sum_last _ (k+1), sum_last (fun i => f i * g (k+1-i)) (k+1)]
  simp only [Nat.sub_self, start]
  have sums : ((List.range (k+1)).map fun i => f i * h (k+1-i)) =
      (List.range (k+1)).map fun i => f i * g (k+1-i) + b * (f i * v (k-i)) := by
    refine List.map_congr_left fun i hi => ?_
    have := List.mem_range.mp hi
    rw [show k+1-i = (k-i)+1 by omega, step, Nat.mul_add, Nat.mul_left_comm (f i) b]
  rw [sums, sum_scale (fun i => f i * g (k+1-i)) (fun i => f i * v (k-i))]
  omega

def unitRow (k : Nat) := if k = 0 then 1 else 0

@[simp] theorem conv_empty (g : Nat → Nat) (b k : Nat) :
    conv (u 0 b) g k = g k := by
  unfold conv
  rw [sum_front]
  simp [u, binomial, falling, List.map_const']

variable {T : Type} [DecidableEq T]

/-- `types` lists every left colour once. Extra colours are harmless. -/
def grouped (xs : List T) (q : T → Nat) : List T → Nat → Nat
  | [] => unitRow
  | t::ts => conv (u (xs.count t) (q t)) (grouped xs q ts)

@[simp] theorem grouped_zero (xs : List T) (q : T → Nat) (ts : List T) :
    grouped xs q ts 0 = 1 := by
  induction ts <;> simp_all [grouped, unitRow]

@[simp] theorem grouped_nil (ts : List T) (q : T → Nat) (k : Nat) :
    grouped [] q ts k = unitRow k := by
  induction ts <;> simp_all [grouped]

private theorem ignored (c : T) (xs ts : List T) (q : T → Nat) (hn : c ∉ ts) :
    grouped (c::xs) q ts = grouped xs q ts ∧ grouped xs (use q c) ts = grouped xs q ts := by
  induction ts with
  | nil => simp [grouped]
  | cons t ts ih =>
    simp only [List.mem_cons, not_or] at hn
    obtain ⟨ne, absent⟩ := hn
    obtain ⟨i, j⟩ := ih absent
    simp [grouped, i, j, ne, show use q c t = q t by simp [use, Ne.symm ne]]

theorem grouped_slot (c : T) (xs ts : List T) (q : T → Nat)
    (nd : ts.Nodup) (hc : c ∈ ts) (k : Nat) :
    grouped (c::xs) q ts (k+1) =
      grouped xs q ts (k+1) + q c * grouped xs (use q c) ts k := by
  induction ts generalizing k with
  | nil => simp at hc
  | cons t ts ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hc with rfl | hc
    · obtain ⟨i, j⟩ := ignored c xs ts q absent
      simp only [grouped, List.count_cons_self, i, j, show use q c c = q c - 1 by simp [use]]
      exact conv_left _ _ _ _
    · have ne : c ≠ t := fun e => absent (e ▸ hc)
      simp only [grouped, List.count_cons_of_ne ne, show use q c t = q t by simp [use, Ne.symm ne]]
      exact conv_right _ _ _ _ _ _ (by simp) (ih tail hc)

/-- Each row of the convolution implements the one-leg branching law,
for any order of the colours and any order of the legs. -/
theorem grouped_count (xs ts : List T) (q : T → Nat)
    (nd : ts.Nodup) (cover : ∀ t ∈ xs, t ∈ ts) (k : Nat) :
    grouped xs q ts k = count xs q k := by
  induction xs generalizing k q with
  | nil => rw [grouped_nil, unitRow, count]
  | cons c xs ih =>
    have tail : ∀ t ∈ xs, t ∈ ts := fun t h => cover t (List.mem_cons_of_mem _ h)
    cases k with
    | zero => rw [grouped_zero, count]
    | succ k =>
      rw [grouped_slot c xs ts q nd (cover c List.mem_cons_self), ih _ tail, ih _ tail, count]

/-- At stage `p`, with `rem` further pairs possible, only the degrees
`goal - rem ... min goal p` have to be kept. -/
def window (p goal rem : Nat) (f : Nat → Nat) (i : Nat) :=
  if i ≤ p ∧ i ≤ goal ∧ goal ≤ i + rem then f i else 0

def degree (xs : List T) (q : T → Nat) : List T → Nat
  | [] => 0
  | t::ts => min (xs.count t) (q t) + degree xs q ts

theorem grouped_support (xs : List T) (q : T → Nat) (ts : List T) (k : Nat)
    (h : degree xs q ts < k) : grouped xs q ts k = 0 := by
  induction ts generalizing k with
  | nil => simp [degree] at h; simp [grouped, unitRow, Nat.ne_of_gt h]
  | cons t ts ih =>
    rw [degree] at h
    rw [grouped, conv]
    have eq : ((List.range (k+1)).map fun i =>
        u (xs.count t) (q t) i * grouped xs q ts (k-i)) =
          (List.range (k+1)).map (fun _ => 0) := by
      refine List.map_congr_left fun i _ => ?_
      by_cases over : min (xs.count t) (q t) < i
      · rw [u_support over, Nat.zero_mul]
      · rw [ih _ (by omega), Nat.mul_zero]
    rw [eq]
    simp [List.map_const']

/-- The scan starts with coefficient one, then uses two multiplies
and one exact division per new coefficient. -/
def step (a b prior k : Nat) : Nat := prior * (a-k) * (b-k) / (k+1)

def factor (a b : Nat) : Array Nat :=
  ((List.range' 0 (min a b)).scanl (step a b) 1).toArray

private theorem scan (a b n i : Nat) :
    (List.range' i n).scanl (step a b) (u a b i) =
      (List.range' i (n+1)).map (u a b) := by
  induction n generalizing i with
  | zero => simp [List.range'_succ]
  | succ n ih =>
    rw [List.range'_succ, List.scanl_cons, List.range'_succ, List.map_cons]
    rw [show step a b (u a b i) i = u a b (i+1) from (u_quotient a b i).symm, ih]

/-- A packed table starts at `lo` and has zeroes outside the stored interval. -/
def read (lo : Nat) (row : Array Nat) (i : Nat) : Nat :=
  if lo ≤ i then row[i-lo]?.getD 0 else 0

def pack (lo hi : Nat) (f : Nat → Nat) : Array Nat :=
  ((List.range' lo (hi+1-lo)).map f).toArray

theorem read_pack (lo hi : Nat) (f : Nat → Nat) (i : Nat) :
    read lo (pack lo hi f) i = if lo ≤ i ∧ i ≤ hi then f i else 0 := by
  by_cases ll : lo ≤ i
  · by_cases rr : i ≤ hi
    · simp [read, pack, ll, rr, List.getElem?_range' (by omega : i-lo < hi+1-lo),
        Nat.add_sub_of_le ll]
    · have h : (List.range' lo (hi+1-lo)).length ≤ i-lo := by simp; omega
      simp [read, pack, ll, rr, List.getElem?_eq_none h]
  · simp [read, ll]

theorem read_factor (a b : Nat) : read 0 (factor a b) = u a b := by
  have eq : factor a b = pack 0 (min a b) (u a b) := by
    simpa [factor, pack] using congrArg List.toArray (scan a b (min a b) 0)
  funext k
  rw [eq, read_pack]
  split
  · rfl
  · exact (u_support (by omega)).symm

private theorem range_bound (f : Nat → Nat) (c n : Nat)
    (tail : ∀ i, c < i → f i = 0) :
    ((List.range (min c n + 1)).map f).sum = ((List.range (n+1)).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases large : c < n+1
    · rw [Nat.min_eq_left (by omega : c ≤ n)] at ih
      rw [Nat.min_eq_left (by omega), sum_last f (n+1), tail _ large, ih]
      omega
    · rw [Nat.min_eq_right (by omega)]

def limited (c : Nat) (f g : Nat → Nat) (k : Nat) : Nat :=
  ((List.range (min c k + 1)).map fun i => f i * g (k-i)).sum

theorem limited_eq (a b : Nat) (g : Nat → Nat) :
    limited (min a b) (u a b) g = conv (u a b) g := by
  funext k
  exact range_bound _ _ _ (by intro i h; rw [u_support h, Nat.zero_mul])

/-- Compute one coefficient by a sequence of table multiplications. The
recursion first visits the last type. The largest partial row has at most
`min goal (degree xs q ts - goal) + 1` entries for a feasible demand. -/
def roll (xs : List T) (q : T → Nat) (goal : Nat) : List T → Nat → Nat × Array Nat
  | [], rem => (0, pack (goal-rem) 0 unitRow)
  | t::ts, rem =>
    let c := min (xs.count t) (q t)
    let rest := roll xs q goal ts (rem+c)
    let row := factor (xs.count t) (q t)
    (c + rest.1, pack (goal-rem) (min (c + rest.1) goal)
      (limited c (read 0 row) (read (goal-(rem+c)) rest.2)))

theorem roll_degree (xs : List T) (q : T → Nat) (goal : Nat) (ts : List T)
    (rem : Nat) : (roll xs q goal ts rem).1 = degree xs q ts := by
  induction ts generalizing rem with
  | nil => rfl
  | cons _ _ ih => simp only [roll, degree, ih]

theorem width (xs : List T) (q : T → Nat) (goal : Nat) (ts : List T)
    (rem : Nat) : (roll xs q goal ts rem).2.size ≤
      min goal (degree xs q ts + rem - goal) + 1 := by
  cases ts <;> simp only [roll, roll_degree, degree, pack, List.size_toArray,
    List.length_map, List.length_range'] <;> omega

theorem roll_correct (xs : List T) (q : T → Nat) (goal : Nat) (ts : List T)
    (rem i : Nat) :
    read (goal-rem) (roll xs q goal ts rem).2 i =
      window (degree xs q ts) goal rem (grouped xs q ts) i := by
  induction ts generalizing rem i with
  | nil =>
    simp only [roll]
    rw [read_pack, degree, grouped, window]
    split <;> split <;> first | rfl | omega
  | cons t ts ih =>
    simp only [roll, roll_degree]
    rw [read_pack, degree, window]
    split
    · rename_i valid
      rw [ite_eq_left (by omega), grouped, read_factor, limited_eq]
      unfold conv
      apply congrArg List.sum
      refine List.map_congr_left fun j hj => ?_
      have := List.mem_range.mp hj
      rw [ih, window]
      by_cases over : min (xs.count t) (q t) < j
      · rw [u_support over, Nat.zero_mul, Nat.zero_mul]
      by_cases past : degree xs q ts < i-j
      · rw [grouped_support _ _ _ _ past]
        simp
      rw [ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega)]

def coefficient (xs : List T) (q : T → Nat) (ts : List T) (k : Nat) : Nat :=
  read k (roll xs q k ts 0).2 k

theorem coefficient_eq (xs ts : List T) (q : T → Nat)
    (nd : ts.Nodup) (cover : ∀ t ∈ xs, t ∈ ts) (k : Nat) :
    coefficient xs q ts k = count xs q k := by
  unfold coefficient
  have eq := roll_correct xs q k ts 0 k
  rw [Nat.sub_zero, window] at eq
  rw [eq, ← grouped_count xs ts q nd cover k]
  split
  · rfl
  · exact (grouped_support _ _ _ _ (by omega)).symm

end Canon.Open.PairCount

namespace Canon.Open

open Chain
variable {T : Type} [DecidableEq T] {l r : Nat}

/-- The executable count used when replaying a gluing certificate. -/
def typedFast (a : Fin l → T) (b : Fin r → T) (k : Nat) : Nat :=
  let xs := List.ofFn a
  PairCount.coefficient xs (PairCount.capacity b (List.finRange r)) xs.eraseDups k

theorem typedFast_eq (a : Fin l → T) (b : Fin r → T) (k : Nat) :
    typedFast a b k = typedCount a b k :=
  PairCount.coefficient_eq _ _ _ (nodup_eraseDups _) (fun _ h => List.mem_eraseDups.mpr h) _

theorem typedFast_order (a : Fin l → T) (b : Fin r → T) (k : Nat) :
    HasOrder (Matching.Typed a b k) (typedFast a b k) := by
  rw [typedFast_eq]
  exact typed_order _ _ _

theorem fast_example : typedFast (fun _ : Fin 3 => 0) (fun _ : Fin 4 => 0) 2 = 36 := by
  decide +kernel

end Canon.Open
