import Std

/-! Positive dimension characters and fusion-space powering. -/
namespace Canon.FusionSpace

variable {A : Type}

/-- Finite comparison of ratios without dividing by the dimensions. -/
private theorem max_ratio (d m : A → Nat) (one : A) (pos : ∀ a, 0 < m a)
    (xs : List A) : ∃ b, ∀ c ∈ xs, d c * m b ≤ m c * d b := by
  induction xs with
  | nil => exact ⟨one, by simp⟩
  | cons a xs ih =>
    obtain ⟨b,hb⟩ := ih
    rcases Nat.le_total (d a * m b) (m a * d b) with h | h
    · exact ⟨b,List.forall_mem_cons.mpr ⟨h,hb⟩⟩
    refine ⟨a,List.forall_mem_cons.mpr ⟨by rw [Nat.mul_comm]; exact Nat.le_refl _, ?_⟩⟩
    intro c hc
    apply Nat.le_of_mul_le_mul_right _ (pos b)
    calc
      _ = (d c * m b) * m a := by ac_rfl
      _ ≤ (m c * d b) * m a := Nat.mul_le_mul_right _ (hb c hc)
      _ = m c * (m a * d b) := by ac_rfl
      _ ≤ m c * (d a * m b) := Nat.mul_le_mul_left _ h
      _ = _ := by ac_rfl

private theorem sum_bound (d m : A → Nat) (u v : Nat) (h : ∀ c, d c * u ≤ m c * v)
    (xs : List A) : (xs.map d).sum * u ≤ (xs.map m).sum * v := by
  induction xs with
  | nil => simp
  | cons c xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    exact Nat.add_le_add (h c) ih

/-- The dimension equations required by any fibre functor. -/
structure Character (fuse : A → A → List A) (d : A → Nat) : Prop where
  pos : ∀ a, 0 < d a
  mul : ∀ a b, d a * d b = ((fuse a b).map d).sum

variable {fuse : A → A → List A} {d m : A → Nat}

theorem Character.le (hd : Character fuse d) (hm : Character fuse m) (one : A)
    (xs : List A) (full : ∀ a, a ∈ xs) (a : A) : d a ≤ m a := by
  obtain ⟨b,hb⟩ := max_ratio d m one hm.pos xs
  have bound := sum_bound d m (m b) (d b) (fun c => hb c (full c)) (fuse a b)
  rw [← hd.mul, ← hm.mul, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm (m b) (d b)] at bound
  exact Nat.le_of_mul_le_mul_right bound (Nat.mul_pos (hd.pos b) (hm.pos b))

theorem Character.unique (hd : Character fuse d) (hm : Character fuse m) (one : A)
    (xs : List A) (full : ∀ a, a ∈ xs) : d = m := by
  funext a
  exact Nat.le_antisymm (hd.le hm one xs full a) (hm.le hd one xs full a)

theorem Character.bound (hd : Character fuse d) (one : A)
    (xs : List A) (full : ∀ a, a ∈ xs) (a : A) :
    ∃ b, d a ≤ (fuse a b).length := by
  obtain ⟨b,hb⟩ := max_ratio d (fun _ => 1) one (fun _ => by decide) xs
  have h := sum_bound d (fun _ => 1) 1 (d b) (fun c => hb c (full c)) (fuse a b)
  have ones (s : List A) : (s.map (fun _ => 1 : A → Nat)).sum = s.length := by
    induction s <;> simp [*, Nat.add_comm]
  rw [← hd.mul, Nat.mul_one, ones] at h
  exact ⟨b,Nat.le_of_mul_le_mul_right h (hd.pos b)⟩

theorem Character.square (hd : Character fuse d) (a dual : A) (same : d a = d dual)
    (invertible : ∀ c ∈ fuse a dual, d c = 1) : d a * d a = (fuse a dual).length := by
  have h := hd.mul a dual
  rw [← same] at h
  rw [h]
  clear h
  generalize fuse a dual = xs at *
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,rest⟩ := List.forall_mem_cons.mp invertible
    simp [hx, ih rest, Nat.add_comm]

/-- Every unfinished equation must leave room for every missing positive term. -/
theorem prune (known rest : List Nat) (pos : ∀ n ∈ rest, 0 < n)
    (total : Nat) (h : total = (known ++ rest).sum) :
    if rest.isEmpty then total = known.sum else known.sum < total := by
  cases rest with
  | nil => simpa using h
  | cons x xs =>
    have := pos x (by simp)
    simp at h ⊢
    omega

/- The accumulator is acted on by a matrix on the right. The proof
requires only that squaring the matrix acts by two successive transfers. -/
variable {M V : Type} (act : V → M → V) (square : M → M)

def steps (v : V) (m : M) : Nat → V
  | 0 => v
  | n+1 => act (steps v m n) m

def power (v : V) (m : M) (n : Nat) : V :=
  if h : n = 0 then v
  else power (if n % 2 = 1 then act v m else v) (square m) (n / 2)
termination_by n
decreasing_by omega

variable (twice : ∀ v m, act v (square m) = act (act v m) m)

include twice in
theorem double (v : V) (m : M) (n : Nat) :
    steps act v (square m) n = steps act v m (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [steps, ih, twice, show 2*(n+1) = 2*n+1+1 by omega, steps, steps]

theorem first (v : V) (m : M) (n : Nat) :
    steps act (act v m) m n = steps act v m (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [steps, ih]; rfl

include twice in
theorem power_exact (v : V) (m : M) (n : Nat) :
    power act square v m n = steps act v m n := by
  rw [power]
  split
  · subst n; rfl
  · rw [power_exact _ _ (n/2), double act square twice]
    split
    · rw [first, show 2*(n/2)+1 = n by omega]
    · rw [show 2*(n/2) = n by omega]
termination_by n
decreasing_by omega

theorem strip (w shift k : Nat) (h : 2^shift ∣ w) :
    (w / 2^shift) * 2^(shift+k) = w * 2^k := by
  rw [Nat.pow_add, ← Nat.mul_assoc, Nat.div_mul_cancel h]

def total (xs : List A) (f : A → Nat) : Nat := (xs.map f).sum

private theorem total_add (xs : List A) (f g : A → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold total at *
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem total_mul (xs : List A) (f : A → Nat) (k : Nat) :
    total xs (fun x => f x * k) = total xs f * k := by
  induction xs <;> simp [total, Nat.add_mul] at * <;> assumption

private theorem exchange (xs ys : List A) (f : A → A → Nat) :
    total xs (fun i => total ys (f i)) = total ys (fun j => total xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    change 0 = total ys (fun _ => 0)
    induction ys <;> simp [total] at * <;> assumption
  | cons x xs ih =>
    have cons (g : A → Nat) : total (x::xs) g = g x + total xs g := by simp [total]
    simp only [cons, total_add, ih]

def transfer (xs : List A) (v : A → Nat) (m : A → A → Nat) (j : A) :=
  total xs (fun i => v i * m i j)

def sq (xs : List A) (m : A → A → Nat) (i j : A) :=
  total xs (fun k => m i k * m k j)

theorem sq_exact (xs : List A) (v : A → Nat) (m : A → A → Nat) :
    transfer xs v (sq xs m) = transfer xs (transfer xs v m) m := by
  funext j
  unfold transfer sq
  have left (f : A → Nat) (k : Nat) : k * total xs f = total xs (fun x => k * f x) := by
    rw [Nat.mul_comm, ← total_mul]
    simp only [Nat.mul_comm k]
  simp only [left, ← total_mul, Nat.mul_assoc]
  exact exchange xs xs (fun i k => v i * (m i k * m k j))

variable [DecidableEq A]

def matrix (f : A → A → List A) (x i j : A) := if j ∈ f i x then 1 else 0

/-- Literal path lists form a finite, independent specification of multiplicity. -/
def paths (xs : List A) (f : A → A → List A) (one x : A) : Nat → A → List (List A)
  | 0, j => if j = one then [[]] else []
  | n+1, j => xs.flatMap fun i =>
    if j ∈ f i x then (paths xs f one x n i).map (j :: ·) else []

private theorem extend (xs : List A) (f : A → A → List A) (x j : A)
    (p : A → List (List A)) :
    (xs.flatMap fun i => if j ∈ f i x then (p i).map (j :: ·) else []).length =
      total xs (fun i => (p i).length * matrix f x i j) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    unfold total at *
    by_cases h : j ∈ f i x <;> simp [matrix, h, ih] at *

theorem count_exact (xs : List A) (f : A → A → List A) (one x : A) (n : Nat) :
    power (transfer xs) (sq xs) (fun i => if i = one then 1 else 0) (matrix f x) n =
      fun j => (paths xs f one x n j).length := by
  rw [power_exact _ _ (sq_exact xs)]
  induction n with
  | zero =>
    funext j
    by_cases h : j = one <;> simp [steps, paths, h]
  | succ n ih =>
    rw [steps, ih]
    funext j
    rw [paths, extend]
    rfl

end Canon.FusionSpace
