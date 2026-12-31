import Std

/-! Labelled extractions. A list is a sequence of positions. Even equal values are
    distinct occurrences. Picking an occurrence preserves the order of the rest. -/
set_option autoImplicit false
namespace SelfDual
variable {α : Type}

def pick : List α → (α → List α → Rat) → Rat
  | [], _ => 0
  | a::xs, f => f a xs + pick xs (fun b ys => f b (a::ys))

theorem pick_ext (xs : List α) (f g : α → List α → Rat)
    (h : ∀ a ys, ys.length + 1 = xs.length → f a ys = g a ys) :
    pick xs f = pick xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons a xs ih =>
    rw [pick, pick, h a xs rfl]
    exact congrArg _ (ih _ _ (by intro b ys hy; apply h; simp [hy]))

theorem pick_const (xs : List α) (c : Rat) :
    pick xs (fun _ _ => c) = xs.length * c := by
  induction xs with
  | nil => simp [pick, Rat.zero_mul]
  | cons a xs ih => rw [pick, ih, List.length_cons]; grind

theorem pick_add (xs : List α) (f g : α → List α → Rat) :
    pick xs (fun a ys => f a ys + g a ys) = pick xs f + pick xs g := by
  induction xs generalizing f g with
  | nil => simp [pick, Rat.zero_add]
  | cons a xs ih =>
    rw [pick, pick, pick, ih (fun b ys => f b (a::ys)) (fun b ys => g b (a::ys))]
    grind

theorem pick_scale (xs : List α) (c : Rat) (f : α → List α → Rat) :
    pick xs (fun a ys => c * f a ys) = c * pick xs f := by
  induction xs generalizing f with
  | nil => simp [pick, Rat.mul_zero]
  | cons a xs ih =>
    rw [pick, pick, ih (fun b ys => f b (a::ys))]
    grind

/-- Swap successive deletions, with the same residual list on either side. -/
theorem pick_swap (xs : List α) (f : α → α → List α → Rat) :
    pick xs (fun a ys => pick ys (fun b zs => f a b zs)) =
    pick xs (fun b ys => pick ys (fun a zs => f a b zs)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons a xs ih =>
    simp only [pick]
    rw [pick_add xs (fun b ys => f b a ys) (fun b ys => pick ys (fun c zs => f b c (a::zs))),
        pick_add xs (fun b ys => f a b ys) (fun b ys => pick ys (fun c zs => f c b (a::zs))),
        ih (fun b c zs => f b c (a::zs))]
    grind

/-- Fill two fresh slots from the remaining labels at each step. -/
def slots (g : α → α → Rat) : Nat → List α → Rat
  | 0, xs => if xs.isEmpty then 1 else 0
  | n+1, xs => pick xs fun a ys => pick ys fun b zs => g a b * slots g n zs

/-- Always pair the first remaining occurrence. -/
def haf (g : α → α → Rat) : Nat → List α → Rat
  | 0, xs => if xs.isEmpty then 1 else 0
  | _+1, [] => 0
  | n+1, a::xs => pick xs fun b ys => g a b * haf g n ys

/-- Count where the first label can occur without expanding a permutation sum.
    Its pair is either the first pair or one of the remaining n pairs. -/
theorem anchor_slots (g : α → α → Rat) (sym : ∀ a b, g a b = g b a)
    (n : Nat) (a : α) (xs : List α) :
    slots g (n+1) (a::xs) =
      2*(n+1 : Rat) * pick xs (fun b ys => g a b * slots g n ys) := by
  induction n generalizing xs with
  | zero =>
    simp only [slots, pick, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Rat.mul_zero]
    simp only [pick_const, Rat.mul_zero, Rat.add_zero, ← sym a]
    grind
  | succ n ih =>
    let f := fun b ys => g a b * slots g (n+1) ys
    let h := fun b ys => pick ys fun c zs => g b c * slots g (n+1) (a::zs)
    have first : slots g (n+1+1) (a::xs) = pick xs f + (pick xs f + pick xs h) := by
      rw [slots, pick, ← pick_add xs f h]
      simp only [f, h, pick, ← sym a]
    let r : Rat := 2*(n+1 : Rat)
    have later : pick xs h = r * pick xs f := by
      unfold h
      simp only [ih, ← pick_scale]
      have flip (b : α) (ys : List α) := pick_swap ys (fun c d zs => g b c * (r * (g a d * slots g n zs)))
      simp only [show 2*(n+1 : Rat) = r from rfl, flip]
      rw [pick_swap xs (fun b d ys => pick ys
        (fun c zs => g b c * (r * (g a d * slots g n zs))))] -- after moving d past c
      simp only [f, slots, ← pick_scale]
      apply pick_ext
      intro b ys _
      apply pick_ext
      intro c zs _
      apply pick_ext
      intro d ws _
      grind
    rw [first, later]
    unfold r f
    grind

def factorial : Nat → Rat
  | 0 => 1
  | n+1 => (n+1 : Rat) * factorial n

theorem labelled_factor (g : α → α → Rat) (sym : ∀ a b, g a b = g b a)
    (n : Nat) (xs : List α) :
    slots g n xs = 2^n * factorial n * haf g n xs := by
  induction n generalizing xs with
  | zero => simp [slots, factorial, haf, Rat.one_mul]
  | succ n ih =>
    cases xs with
    | nil => simp [slots, haf, pick, Rat.mul_zero]
    | cons a xs =>
      rw [anchor_slots g sym, haf, factorial, Rat.pow_succ]
      simp only [ih, ← pick_scale]
      apply pick_ext
      intro b ys _
      grind

def count : Nat → Rat
  | 0 => 1
  | n+1 => (2*n+1 : Rat) * count n

theorem matching_count (n : Nat) (xs : List α) (hl : xs.length = 2*n) :
    haf (fun _ _ => 1) n xs = count n := by
  induction n generalizing xs with
  | zero =>
    simp at hl
    simp [hl, haf, count]
  | succ n ih =>
    cases xs with
    | nil => simp at hl
    | cons a xs =>
      rw [haf, count]
      have ht : xs.length = 2*n+1 := by simp at hl; omega
      refine (pick_ext xs _ (fun _ _ => count n) ?_).trans ?_
      · intro b ys hy
        rw [Rat.one_mul, ih ys (by omega)]
      · rw [pick_const, ht]; grind

theorem pick_zero_of_member (t : α) (xs : List α) (f : α → List α → Rat)
    (ht : t ∈ xs) (hz : ∀ a ys, t = a ∨ t ∈ ys → f a ys = 0) : pick xs f = 0 := by
  induction xs generalizing f with
  | nil => rfl
  | cons a xs ih =>
    rw [pick, hz a xs (List.mem_cons.mp ht), Rat.zero_add]
    rcases List.mem_cons.mp ht with h | h
    · rw [pick_ext xs _ (fun _ _ => 0) (by
        intro b ys _
        exact hz b _ (.inr (List.mem_cons.mpr (.inl h)))), pick_const, Rat.mul_zero]
    · apply ih _ h
      intro b ys hb
      exact hz b _ (hb.imp_right (List.mem_cons_of_mem a))

theorem ward (g : α → α → Rat) (t : α)
    (zero : ∀ b, g t b = 0 ∧ g b t = 0) (n : Nat) (xs : List α) (ht : t ∈ xs) :
    haf g n xs = 0 := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at ht
    | cons a xs => simp [haf]
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons a xs =>
      rw [haf]
      rcases List.mem_cons.mp ht with h | h
      · subst a
        simp only [fun b => (zero b).1, Rat.zero_mul, pick_const, Rat.mul_zero]
      · apply pick_zero_of_member t xs _ h
        intro b ys hb
        rcases hb with e | e
        · subst b; rw [(zero a).2, Rat.zero_mul]
        · rw [ih ys e, Rat.mul_zero]

abbrev Spinor := Rat × Rat

def det (x y : Spinor) : Rat := x.1*y.2 - x.2*y.1

def weight (x y : Spinor) : Rat := (det x y)^2

theorem weight_sym (x y : Spinor) : weight x y = weight y x := by
  unfold weight det
  grind

/-- After dotting rank-one matrices, the two terms in (k∧ε)·(l∧η).
    i,j are undotted momentum spinors and r,s are their reference spinors. -/
theorem reference_independent (i j r s x y : Spinor)
    (hr : det r i ≠ 0) (hs : det s j ≠ 0) :
    ((det i j * det x y) * (det r s * det x y) -
     (det i s * det x y) * (det r j * det x y)) / (det r i * det s j) = weight x y := by
  have schouten : det i j * det r s - det i s * det r j = det r i * det s j := by
    unfold det
    grind
  have nz : det r i * det s j ≠ 0 := by grind
  have inv := Rat.inv_mul_cancel _ nz
  rw [weight, Rat.div_def]
  grind

theorem pure_gauge (k l : Spinor) (c : Rat) :
    det k (c*k.1, c*k.2) = 0 ∧ det (c*k.1, c*k.2) k = 0 ∧
    det k (l.1 + c*k.1, l.2 + c*k.2) = det k l := by
  simp only [det]
  grind

/-! Polynomial compression. A kernel is a linear functional on monomials X^i Y^j Z^k.
    Raising an exponent multiplies the input by the corresponding variable.
    No measure or positivity assumption enters the argument. -/

abbrev Kernel := Nat → Nat → Nat → Rat

def gauss : Nat → Rat
  | 0 => 1
  | 1 => 0
  | j+2 => -2*(j+1 : Rat)*gauss j

def moment (i j k : Nat) : Rat := if i = k then factorial i * gauss j else 0

def act (s : Spinor) (F : Kernel) (i j k : Nat) : Rat :=
  s.1^2 * F (i+1) j k + s.1*s.2 * F i (j+1) k + s.2^2 * F i j (k+1)

def lower (s : Spinor) (F : Kernel) (i j k : Nat) : Rat :=
  s.2^2 * i * F (i-1) j k - 2*s.1*s.2 * j * F i (j-1) k + s.1^2 * k * F i j (k-1)

theorem moment_x (i j k : Nat) : moment (i+1) j k = k * moment i j (k-1) := by
  cases k with
  | zero => simp [moment, Rat.zero_mul]
  | succ k =>
    by_cases h : i = k
    · subst k
      simp only [moment, ↓reduceIte, Nat.add_sub_cancel, factorial]
      grind
    · simp [moment, h, Rat.mul_zero]

theorem moment_y (i j k : Nat) : moment i (j+1) k = -2*j * moment i (j-1) k := by
  cases j with
  | zero => simp [moment, gauss, Rat.mul_zero, Rat.zero_mul]
  | succ j =>
    by_cases h : i = k
    · subst k
      simp only [moment, ↓reduceIte, Nat.add_sub_cancel, gauss]
      grind
    · simp [moment, h, Rat.mul_zero]

theorem moment_z (i j k : Nat) : moment i j (k+1) = i * moment (i-1) j k := by
  cases i with
  | zero => simp [moment, Rat.zero_mul]
  | succ i =>
    by_cases h : i = k
    · subst k
      simp only [moment, ↓reduceIte, Nat.add_sub_cancel, factorial]
      grind
    · simp [moment, h, Rat.mul_zero]

theorem moment_rule (s : Spinor) : act s moment = lower s moment := by
  funext i j k
  rw [act, lower, moment_x, moment_y, moment_z]
  grind

theorem act_comm (s t : Spinor) (F : Kernel) : act s (act t F) = act t (act s F) := by
  funext i j k
  simp only [act]
  grind

theorem lower_comm (s t : Spinor) (F : Kernel) (i j k : Nat) :
    act t (lower s F) i j k = lower s (act t F) i j k + weight s t * F i j k := by
  have shift (n : Nat) (f : Nat → Rat) : (n : Rat) * f (n-1+1) = n * f n := by
    cases n <;> simp [Rat.zero_mul]
  have hi := shift i (fun v => F v j k)
  have hj := shift j (fun v => F i v k)
  have hk := shift k (F i j)
  simp only [act, lower, weight, det, Nat.add_sub_cancel, Rat.natCast_add]
  grind

/-- Dual of multiplying the homogeneous polynomial by one linear form per leg. -/
def evaluate : List Spinor → Kernel
  | [] => moment
  | s::xs => act s (evaluate xs)

theorem wick (s : Spinor) (xs : List Spinor) (i j k : Nat) :
    act s (evaluate xs) i j k = lower s (evaluate xs) i j k +
      pick xs (fun t ys => weight s t * evaluate ys i j k) := by
  induction xs generalizing i j k with
  | nil => rw [evaluate, moment_rule, pick, Rat.add_zero]
  | cons t xs ih =>
    rw [evaluate, act_comm, pick]
    let F := evaluate xs
    have hc := lower_comm s t F i j k
    rw [act] at hc
    rw [act, ih, ih, ih, ← Rat.add_assoc, ← hc]
    simp only [evaluate, act, Rat.mul_add, pick_add, ← pick_scale]
    have swap (a : Spinor) (c d : Rat) : weight s a * (c*d) = c * (weight s a * d) := by grind
    simp only [F, swap]
    grind

theorem compact_correct (n : Nat) (xs : List Spinor) (hl : xs.length = 2*n) :
    evaluate xs 0 0 0 = haf weight n xs := by
  induction n generalizing xs with
  | zero =>
    simp at hl
    simp [hl, evaluate, moment, factorial, gauss, haf]
  | succ n ih =>
    cases xs with
    | nil => simp at hl
    | cons s xs =>
      rw [evaluate, wick, haf]
      rw [show lower s (evaluate xs) 0 0 0 = 0 by unfold lower; grind, Rat.zero_add]
      apply pick_ext
      intro t ys hy
      simp at hl
      rw [ih ys (by omega)]

theorem compressed_slots (n : Nat) (xs : List Spinor) (hl : xs.length = 2*n) :
    slots weight n xs = 2^n * factorial n * evaluate xs 0 0 0 := by
  rw [compact_correct n xs hl, labelled_factor weight weight_sym]

/-- A homogeneous polynomial represented by its action on a monomial functional.
    The forward update sends each coefficient to the three adjacent cells.
    It can combine equal cells by linearity. -/
abbrev Polynomial := Kernel → Rat

def cell (c : Rat) (i j k : Nat) : Polynomial := fun F => c * F i j k

def advance (s : Spinor) (p : Polynomial) : Polynomial := fun F => p (act s F)

theorem advance_cell (s : Spinor) (c : Rat) (i j k : Nat) (F : Kernel) :
    advance s (cell c i j k) F =
      cell (c*s.1^2) (i+1) j k F + cell (c*s.1*s.2) i (j+1) k F +
      cell (c*s.2^2) i j (k+1) F := by
  simp only [advance, cell, act]
  grind

theorem merge_cell (c d : Rat) (i j k : Nat) (F : Kernel) :
    cell (c+d) i j k F = cell c i j k F + cell d i j k F := Rat.add_mul ..

theorem advance_fold (xs : List Spinor) (p : Polynomial) :
    (xs.foldl (fun q s => advance s q) p) moment = p (evaluate xs) := by
  induction xs generalizing p with
  | nil => rfl
  | cons s xs ih => rw [List.foldl_cons, ih]; rfl

theorem phased_vertex (n : Nat) (xs : List Spinor) (hl : xs.length = 2*n) (c : Rat) :
    (-1)^n * c * slots weight n xs = (-2)^n * factorial n *
      (xs.foldl (fun p s => advance s p) (cell 1 0 0 0)) moment * c := by
  have h : ((-2) : Rat)^n = (-1)^n * 2^n := by
    clear hl
    induction n with
    | zero => simp
    | succ n ih => simp only [Rat.pow_succ, ih]; grind
  rw [compressed_slots n xs hl, advance_fold, cell, Rat.one_mul, h]
  grind

/-! Faster diagonal contraction. Substitute X=t·s, Y=t+s, Z=1 in P.
    The two factors of each transformed leg now depend on separate variables. -/
namespace Binary

abbrev Form := Nat → Nat → Rat

def diagonal (n a b : Nat) : Rat :=
  if a+b = 2*n then (-1 : Rat)^(n+a)*factorial a*factorial b else 0

/-- Apply the bivariate functional F to t^a s^b (t+s)^j. -/
def mixed (F : Form) (a b : Nat) : Nat → Rat
  | 0 => F a b
  | j+1 => mixed F (a+1) b j + mixed F a (b+1) j

def alt (a b : Nat) : Nat → Rat
  | 0 => factorial a * factorial b
  | j+1 => alt (a+1) b j - alt a (b+1) j

theorem mixed_sign (n a b j : Nat) :
    mixed (diagonal n) a b j =
      if a+b+j = 2*n then (-1 : Rat)^(n+a+j)*alt a b j else 0 := by
  induction j generalizing a b with
  | zero =>
    simp only [mixed, diagonal, alt, Nat.add_zero, Rat.mul_assoc]
  | succ j ih =>
    rw [mixed, ih, ih, alt, show a+1+b+j = a+b+(j+1) by omega,
      show a+(b+1)+j = a+b+(j+1) by omega, show n+(a+1)+j = n+a+(j+1) by omega]
    split
    · rw [show n+a+(j+1) = n+a+j+1 by omega, Rat.pow_succ]
      grind
    · rw [Rat.add_zero]

theorem alt_sum (a b j : Nat) :
    alt (a+1) b j + alt a (b+1) j = (a+b+j+2 : Rat)*alt a b j := by
  induction j generalizing a b with
  | zero => simp only [alt, factorial]; grind
  | succ j ih =>
    have h := ih (a+1) b
    have g := ih a (b+1)
    simp only [alt]
    grind

theorem alt_step (a b j : Nat) :
    alt a b (j+2) = ((a : Rat)-b)*alt a b (j+1) +
      (j+1 : Rat)*(a+b+j+2 : Rat)*alt a b j := by
  induction j generalizing a b with
  | zero => simp only [alt, factorial]; grind
  | succ j ih =>
    rw [alt, ih (a+1) b, ih a (b+1)]
    have h := alt_sum a b (j+1)
    rw [alt.eq_2 a b (j+1), alt.eq_2 a b j]
    rw [alt.eq_2 a b j] at h
    grind

theorem alt_even (i l : Nat) :
    (-1 : Rat)^l * alt i i (2*l) = factorial (i+l) * factorial i * gauss (2*l) := by
  induction l with
  | zero => simp [alt, gauss, Rat.mul_one, Rat.one_mul]
  | succ l ih =>
    rw [show 2*(l+1) = 2*l+2 by omega, alt_step, Rat.pow_succ, gauss,
      show i+(l+1) = i+l+1 by omega, factorial.eq_2 (i+l)]
    grind

theorem sign_even (i l : Nat) :
    (-1 : Rat)^(i+l+i+2*l) = (-1 : Rat)^l := by
  induction i generalizing l with
  | zero =>
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [show 0+(l+1)+0+2*(l+1) = 0+l+0+2*l+1+1+1 by omega]
      simp only [Rat.pow_succ, ih]
      grind
  | succ i ih =>
    rw [show i+1+l+(i+1)+2*l = i+l+i+2*l+1+1 by omega, Rat.pow_succ, Rat.pow_succ, ih]
    grind

theorem diagonal_moment (n i j k : Nat) (hd : i+j+k = 2*n) :
    mixed (diagonal n) i i j = factorial n * moment i j k := by
  rw [mixed_sign, moment]
  by_cases h : i = k
  · subst k
    let l := j/2
    have hj : j = 2*l := by unfold l; omega
    have hn : n = i+l := by omega
    rw [ite_eq_left (by omega), ite_eq_left rfl, hn, hj, sign_even, alt_even, Rat.mul_assoc]
  · rw [ite_eq_right (by omega), ite_eq_right h, Rat.mul_zero]

/-- Multiply by (u t + v)(u s + v) before applying the functional F. -/
def step (x : Spinor) (F : Form) (a b : Nat) : Rat :=
  x.1*(x.1*F (a+1) (b+1) + x.2*F (a+1) b) +
  x.2*(x.1*F a (b+1) + x.2*F a b)

theorem mixed_step (x : Spinor) (F : Form) (a b j : Nat) :
    mixed (step x F) a b j = x.1^2 * mixed F (a+1) (b+1) j +
      x.1*x.2 * mixed F a b (j+1) + x.2^2 * mixed F a b j := by
  induction j generalizing a b with
  | zero => simp only [mixed, step]; grind
  | succ j ih =>
    rw [mixed, ih, ih, mixed.eq_2 F a b (j+1), mixed.eq_2 F (a+1) (b+1) j,
      mixed.eq_2 F a b j]
    grind

def product (n : Nat) : List Spinor → Form
  | [] => diagonal n
  | x::xs => step x (product n xs)

theorem product_correct (n : Nat) (xs : List Spinor) (i j k : Nat)
    (hd : i+j+k+xs.length = 2*n) :
    mixed (product n xs) i i j = factorial n * evaluate xs i j k := by
  induction xs generalizing i j k with
  | nil => exact diagonal_moment n i j k (by simpa using hd)
  | cons x xs ih =>
    rw [List.length_cons] at hd
    rw [product, mixed_step, evaluate, act, ih (i+1) j k (by omega),
      ih i (j+1) k (by omega), ih i j (k+1) (by omega)]
    grind

theorem binary_haf (n : Nat) (xs : List Spinor) (h : xs.length = 2*n) :
    product n xs 0 0 = factorial n * haf weight n xs := by
  rw [← compact_correct n xs h]
  exact product_correct n xs 0 0 0 (by omega)

end Binary
end SelfDual

open SelfDual in
def main : IO Unit := do
  let xs : List Spinor := [(1,0), (0,1), (1,1), (1,-1)]
  unless slots weight 2 xs == 48 && haf weight 2 xs == 6 &&
      Binary.product 2 xs 0 0 == 12 &&
      (xs.foldl (fun p s => advance s p) (cell 1 0 0 0)) moment == 6 do
    throw <| IO.userError "inconsistent four-photon extraction"
  IO.println "Four labelled photons: 48 from slots, 6 from all pairing evaluators."
