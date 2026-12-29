import Canon.DefectBraid

/-!
Large braid powers from signed cycles. The direct action here transports
operators forward through a word. The same power theorem applies to the
inverse action used in an origin table.
-/
universe u

namespace Canon.Defect.Motion
open Crossed

@[ext] structure End where
  pos : Nat
  neg : Bool
  deriving BEq, DecidableEq, Repr

abbrev Map := Nat → End

def stay : Map := fun i => ⟨i,false⟩

def step (r : Bool) (i : Nat) : Map := fun k => ⟨swap i k,negative r i k⟩

def thenDo (f g : Map) : Map := fun k =>
  let a := f k
  let b := g a.pos
  ⟨b.pos, a.neg ^^ b.neg⟩

theorem then_assoc (f g h : Map) : thenDo (thenDo f g) h = thenDo f (thenDo g h) := by
  funext k
  simp [thenDo]

theorem undo (r : Bool) (i : Nat) : thenDo (step r i) (step (!r) i) = stay := by
  funext k
  simp [thenDo, step, stay, swap_swap, swap_inverse]

def walk (f : Map) : Nat → Map
  | 0 => stay
  | n+1 => thenDo (walk f n) f

theorem walk_add (f : Map) (m n : Nat) :
    walk f (m+n) = thenDo (walk f m) (walk f n) := by
  induction n with
  | zero => funext k; simp [walk, thenDo, stay]
  | succ n ih => rw [Nat.add_succ, walk, ih, then_assoc]; rfl

def oddTurns (b : Bool) (n : Nat) := b && decide (n%2 = 1)

theorem odd_add (s : Bool) (n m : Nat) :
    oddTurns s (n+m) = (oddTurns s n ^^ oddTurns s m) := by
  cases s <;> simp [oddTurns]
  have h : n%2 = 0 ∨ n%2 = 1 := by omega
  have g : m%2 = 0 ∨ m%2 = 1 := by omega
  rw [Nat.add_mod]
  rcases h with h | h <;> rcases g with g | g <;> rw [h,g] <;> decide

theorem circuits {f : Map} {i p : Nat} {s : Bool} (periodic : walk f p i = ⟨i,s⟩)
    (n : Nat) : walk f (p*n) i = ⟨i,oddTurns s n⟩ := by
  induction n with
  | zero => simp [walk, stay, oddTurns]
  | succ n ih =>
    rw [Nat.mul_succ, walk_add, odd_add]
    simp [thenDo, ih, periodic, oddTurns]

/-- Every cycle, including a negative one, admits a closed form using
only prefix signs, a remainder and the parity of the number of turns. -/
theorem jump {f : Map} {i p : Nat} {s : Bool} (periodic : walk f p i = ⟨i,s⟩)
    (k n : Nat) :
    let a := walk f k i
    let b := walk f ((k+n)%p) i
    walk f n a.pos = ⟨b.pos, a.neg ^^ b.neg ^^ oddTurns s ((k+n)/p)⟩ := by
  have path : thenDo (walk f k) (walk f n) i =
      thenDo (walk f (p*((k+n)/p))) (walk f ((k+n)%p)) i := by
    rw [← walk_add, ← walk_add, Nat.div_add_mod]
  simp only [thenDo, circuits periodic, End.mk.injEq] at path
  dsimp only
  apply End.ext
  · exact path.1
  · have := path.2
    grind

/-- Descending positive exchanges (last strand moves to the front) on m+1 strands. -/
def sweep (r : Bool) : Nat → Map
  | 0 => stay
  | m+1 => thenDo (step r m) (sweep r m)

theorem sweep_last (r : Bool) (m : Nat) :
    sweep r m m = ⟨0,oddTurns r m⟩ := by
  induction m with
  | zero => simp [sweep,stay,oddTurns]
  | succ m ih =>
    rw [sweep, odd_add]
    simp [thenDo,step,swap,negative,ih,oddTurns,Bool.xor_comm]

theorem sweep_out (r : Bool) {m i : Nat} (h : m < i) : sweep r m i = ⟨i,false⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [sweep, thenDo, step, negative, swap, show i ≠ m by omega, show i ≠ m+1 by omega,
      ih (by omega)]

theorem sweep_next (r : Bool) {m i : Nat} (h : i < m) :
    sweep r m i = ⟨i+1,!r⟩ := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases b : i = m
    · subst i
      simp [sweep,thenDo,step,swap,negative,sweep_out r (Nat.lt_succ_self m)]
    · simp [sweep,thenDo,step,swap,negative,b,show i ≠ m+1 by omega, ih (by omega)]

theorem sweep_segment (r : Bool) {m i n : Nat} (h : i+n ≤ m) :
    walk (sweep r m) n i = ⟨i+n,oddTurns (!r) n⟩ := by
  induction n with
  | zero => simp [walk,stay,oddTurns]
  | succ n ih =>
    rw [walk, odd_add]
    simp [thenDo,ih (by omega),sweep_next r (show i+n < m by omega),oddTurns,Nat.add_assoc]

/-- After one full twist each Majorana returns with sign − on even registers. -/
theorem full_twist (r : Bool) {m i : Nat} (even : m%2 = 1) (h : i ≤ m) :
    walk (sweep r m) (m+1) i = ⟨i,true⟩ := by
  rw [show m+1 = (m-i+1)+i by omega, walk_add, walk]
  have last : walk (sweep r m) (m-i) i = ⟨m,oddTurns (!r) (m-i)⟩ := by
    rw [sweep_segment r (by omega), Nat.add_sub_of_le h]
  have endAt : walk (sweep r m) i 0 = ⟨i,oddTurns (!r) i⟩ := by
    rw [sweep_segment r (by omega), Nat.zero_add]
  simp only [thenDo, last, sweep_last, endAt, End.mk.injEq, true_and]
  have eq := odd_add (!r) (m-i) i
  rw [Nat.sub_add_cancel h] at eq
  have he : oddTurns (!r) m = !r := by simp [oddTurns,even]
  have ho : oddTurns r m = r := by simp [oddTurns,even]
  grind

/-- A symbolic kernel computation for each of the million possible
starting positions. Even 10^30 twists restore the signed action. -/
theorem million (r : Bool) (i : Nat) (h : i < 1000000) :
    walk (sweep r 999999) 1000000 i = ⟨i,true⟩ ∧
    walk (sweep r 999999) (1000000 * 10^30) i = ⟨i,false⟩ := by
  have once := full_twist r (m := 999999) (i := i) (by decide) (by omega)
  exact ⟨once, circuits once (10^30)⟩

section Semantics
variable {A : Type u} [Lean.Grind.CommRing A] (w : Root A)

/-- Intertwining relation before dropping any scalar. -/
structure Tracks (U : Wave A → Wave A) (f : Map) : Prop where
  linear : ∀ a v, U (scale a v) = scale a (U v)
  action : ∀ i v, U (gamma w i v) = scale (sign (f i).neg) (gamma w (f i).pos (U v))

theorem tracked_id : Tracks w id stay := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro i v
  funext b
  simp only [stay, scale, id_eq, show sign (A := A) false = 1 from rfl]
  grind

theorem tracked_exchange (s : Signs) (d : Bool) (i : Nat) :
    Tracks w (exchange w s d i) (step (d ^^ s.fermion) i) := by
  constructor
  · intro a v
    unfold exchange
    rw [rotate_scale, scale_scale, scale_scale]
    congr 1; grind
  · intro j v
    simp only [exchange, transport, step, gamma_scale, scale_scale]
    congr 1; grind

theorem Tracks.comp {U V : Wave A → Wave A} {f g : Map} (u : Tracks w U f)
    (v : Tracks w V g) : Tracks w (V ∘ U) (thenDo f g) := by
  constructor
  · intro a x
    simp [Function.comp, u.linear, v.linear]
  · intro i x
    simp only [Function.comp, thenDo, u.action, v.linear, v.action, scale_scale, sign_mul]

def times (U : Wave A → Wave A) : Nat → Wave A → Wave A
  | 0 => id
  | n+1 => U ∘ times U n

theorem Tracks.iterate {U : Wave A → Wave A} {f : Map} (u : Tracks w U f) (n : Nat) :
    Tracks w (times U n) (walk f n) := by
  induction n with
  | zero => exact tracked_id w
  | succ n ih => exact Tracks.comp w ih u

def sweepOp (s : Signs) (d : Bool) : Nat → Wave A → Wave A
  | 0 => id
  | m+1 => sweepOp s d m ∘ exchange w s d m

theorem tracks_sweep (s : Signs) (d : Bool) (m : Nat) :
    Tracks w (sweepOp w s d m) (sweep (d ^^ s.fermion) m) := by
  induction m with
  | zero => exact tracked_id w
  | succ m ih => exact Tracks.comp w (tracked_exchange w s d m) ih

theorem million_channel (s : Signs) (d : Bool) (i j : Nat)
    (hi : i < 1000000) (hj : j < 1000000) (v : Wave A) :
    let T := times (sweepOp w s d 999999) 1000000
    T (probe w i j v) = probe w i j (T v) := by
  have h := Tracks.iterate w (tracks_sweep w s d 999999) 1000000
  dsimp only
  unfold probe
  rw [h.linear,h.action,h.action,(million _ _ hi).1,(million _ _ hj).1]
  simp only [gamma_scale,scale_scale,show sign (A := A) true = -1 from rfl]
  rw [show -imaginary w * (-1 * -1) = -imaginary w by grind]

end Semantics
end Canon.Defect.Motion
