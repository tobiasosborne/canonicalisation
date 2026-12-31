import Std

/-! Disjoint one-loop marks on a rooted core. The alphabet α can carry
all the surviving incidence, routing and port information. -/
namespace Forests

structure Slot (α : Type) where
  site : α
  vertex : Bool
  selves : Nat
  deriving DecidableEq, Repr

variable {α : Type}

/-- Cut immediately before the root block. A tile is a marked adjacent
pair (none), a bare token, or a token wrapped by one marked chord. -/
abbrev Tile (α : Type) := Option (α × Bool)

def expand : List (Slot α) → List (Tile α)
  | [] => []
  | s::ss => some (s.site,s.vertex) :: (List.replicate s.selves none ++ expand ss)

/-- Count initial self-energies separately. A correctly cut word has zero. -/
def contract : List (Tile α) → Nat × List (Slot α)
  | [] => (0,[])
  | none::ts => let (n,ss) := contract ts
                (n+1,ss)
  | some (x,v)::ts => let (n,ss) := contract ts
                      (0,⟨x,v,n⟩::ss)

theorem expand_contract (ts : List (Tile α)) :
    List.replicate (contract ts).1 none ++ expand (contract ts).2 = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | none => simp [contract, List.replicate_succ, ih]
    | some p => cases p; simp [contract, expand, ih]

private theorem initial (ts : List (Tile α)) (n : Nat) :
    contract (List.replicate n none ++ ts) =
      ((contract ts).1+n, (contract ts).2) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, contract, ih, Nat.add_assoc]

theorem contract_expand (ss : List (Slot α)) : contract (expand ss) = (0,ss) := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [expand, contract, initial, ih]

def degree (s : Slot α) := s.selves + s.vertex.toNat

def order : List (Slot α) → Nat
  | [] => 0
  | s::ss => degree s + order ss

def width : List (Tile α) → Nat
  | [] => 0
  | none::ts => 2 + width ts
  | some (_,v)::ts => 1 + 2*v.toNat + width ts

private theorem initial_width (ts : List (Tile α)) (n : Nat) :
    width (List.replicate n none ++ ts) = 2*n + width ts := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, width, ih]; omega

theorem width_expand (ss : List (Slot α)) :
    width (expand ss) = ss.length + 2 * order ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [expand, width, initial_width, order, degree, ih]; omega

def options (x : α) : Nat → List (Slot α)
  | 0 => [⟨x,false,0⟩]
  | d+1 => [⟨x,false,d+1⟩, ⟨x,true,d⟩]

theorem option_iff (x : α) (s : Slot α) (d : Nat) :
    s ∈ options x d ↔ s.site = x ∧ degree s = d := by
  rcases s with ⟨y,v,n⟩
  cases v <;> cases d <;> simp [options, degree]

def arrange : List α → Nat → List (List (Slot α))
  | [],0 => [[]]
  | [],_+1 => []
  | x::xs,r => (List.range (r+1)).flatMap fun d =>
      (options x d).flatMap fun s => (arrange xs (r-d)).map (s :: ·)

theorem arrange_iff (core : List α) (r : Nat) (ss : List (Slot α)) :
    ss ∈ arrange core r ↔ ss.map Slot.site = core ∧ order ss = r := by
  induction core generalizing r ss with
  | nil => cases r <;> cases ss <;> simp [arrange, order]
  | cons x xs ih =>
    simp only [arrange, List.mem_flatMap, List.mem_range, option_iff, List.mem_map, ih]
    constructor
    · rintro ⟨d,hd,s,⟨rfl,rfl⟩,rest,⟨rfl,h⟩,rfl⟩
      simp only [List.map_cons, order]
      exact ⟨trivial, by omega⟩
    · cases ss with
      | nil => simp
      | cons s ss =>
        simp only [List.map_cons, List.cons.injEq, order]
        rintro ⟨⟨hx,hxs⟩,h⟩
        exact ⟨degree s, by omega, s, ⟨hx,rfl⟩, ss, ⟨hxs,by omega⟩, ⟨rfl,rfl⟩⟩

private theorem unique_flat {β γ : Type} (l : List β) (f : β → List γ)
    (u : l.Nodup) (v : ∀ b, (f b).Nodup)
    (key : ∀ a b t, t ∈ f a → t ∈ f b → a = b) : (l.flatMap f).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun b _ => v b, ?_⟩
  apply List.Pairwise.imp _ u
  intro a b h t ht z hz eq
  subst z
  exact h (key a b t ht hz)

theorem arrange_nodup (core : List α) (r : Nat) : (arrange core r).Nodup := by
  induction core generalizing r with
  | nil => cases r <;> simp [arrange]
  | cons x xs ih =>
    rw [arrange]
    apply unique_flat _ _ List.nodup_range
    · intro d
      apply unique_flat
      · cases d <;> simp [options]
      · intro s
        apply List.pairwise_map.mpr
        exact List.Pairwise.imp (fun h eq => h (List.cons.inj eq).2) (ih (r-d))
      · simp only [List.mem_map]
        rintro a b t ⟨_,_,rfl⟩ ⟨_,_,eq⟩
        exact (List.cons.inj eq).1.symm
    · simp only [List.mem_flatMap, List.mem_map, option_iff]
      rintro a b t ⟨s,⟨_,rfl⟩,_,_,rfl⟩ ⟨z,⟨_,rfl⟩,_,_,eq⟩
      rw [(List.cons.inj eq).1]

/-- Toggle the first occupied slot. This sends a vertex to the first
self in its outgoing gap and conversely. -/
def flip : List (Slot α) → List (Slot α)
  | [] => []
  | ⟨x,false,0⟩ :: ss => ⟨x,false,0⟩ :: flip ss
  | ⟨x,false,n+1⟩ :: ss => ⟨x,true,n⟩ :: ss
  | ⟨x,true,n⟩ :: ss => ⟨x,false,n+1⟩ :: ss

def sign : List (Slot α) → Int
  | [] => 1
  | s::ss => (-1)^s.selves * sign ss

theorem flip_invariant (ss : List (Slot α)) :
    flip (flip ss) = ss ∧ (flip ss).map Slot.site = ss.map Slot.site ∧
    order (flip ss) = order ss := by
  induction ss with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons s ss ih =>
    rcases s with ⟨x,v,n⟩
    cases v <;> cases n <;> simp [flip, order, degree, ih.1, ih.2.1, ih.2.2]

theorem flip_sign (ss : List (Slot α)) (pos : order ss > 0) :
    sign (flip ss) = -sign ss := by
  induction ss with
  | nil => simp [order] at pos
  | cons s ss ih =>
    rcases s with ⟨x,v,n⟩
    cases v with
    | false =>
      cases n with
      | zero => simp [order, degree] at pos
                simp [flip, sign, ih pos]
      | succ n => simp [flip, sign, Int.pow_succ, Int.neg_mul]
    | true => simp [flip, sign, Int.pow_succ, Int.neg_mul]

theorem flip_fixed_iff (ss : List (Slot α)) : flip ss = ss ↔ order ss = 0 := by
  induction ss with
  | nil => simp [flip, order]
  | cons s ss ih =>
    rcases s with ⟨x,v,n⟩
    cases v <;> cases n <;> simp [flip, order, degree, ih] <;> omega

variable {R : Type} [Lean.Grind.Ring R]

/-- A finite sum in an arbitrary associative ring. -/
def total {β : Type} (l : List β) (f : β → R) : R :=
  match l with
  | [] => 0
  | a::as => f a + total as f

private theorem total_append {β : Type} (l t : List β) (f : β → R) :
    total (l ++ t) f = total l f + total t f := by
  induction l with
  | nil => simp [total]; grind
  | cons b bs ih => simp only [List.cons_append, total, ih]; grind

private theorem total_flat {β γ : Type} (l : List β) (f : β → List γ) (g : γ → R) :
    total (l.flatMap f) g = total l (fun x => total (f x) g) := by
  induction l with
  | nil => rfl
  | cons b bs ih => simp only [List.flatMap_cons, total_append, total, ih]

variable (base self vertex : α → R)

/-- Normalise a local insertion relative to the original site+propagator.
The vertex correction on the right is physically a central scalar. -/
def factor (s : Slot α) : R :=
  base s.site * (self s.site ^ s.selves) * (if s.vertex then vertex s.site else 1)

def value : List (Slot α) → R
  | [] => 1
  | s::ss => factor base self vertex s * value ss

private theorem total_cons (s : Slot α) (l : List (List (Slot α))) :
    total (l.map (s :: ·)) (value base self vertex) =
      factor base self vertex s * total l (value base self vertex) := by
  induction l with
  | nil => simp [total]; grind
  | cons a as ih => simp only [List.map_cons, total, value, ih]; grind

/-- Slot coefficient of degree d. At positive degree it is the sum
of two local alternatives, with the original factor first. -/
def localCoeff (x : α) : Nat → R
  | 0 => base x
  | d+1 => base x * (self x ^ d) * (self x + vertex x)

theorem local_transfer (x : α) (d : Nat) (tail : R) :
    total (options x d) (fun s => factor base self vertex s * tail) =
      localCoeff base self vertex x d * tail := by
  cases d <;> simp only [options, total, factor, localCoeff, Bool.false_eq_true,
    ite_false, ite_true, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero] <;> grind

/-- Cauchy product of site series, keeping the core order. -/
def coeff (term : α → Nat → R) : List α → Nat → R
  | [],0 => 1
  | [],_+1 => 0
  | x::xs,r => total (List.range (r+1)) fun d => term x d * coeff term xs (r-d)

theorem transfer (core : List α) (r : Nat) :
    total (arrange core r) (value base self vertex) =
      coeff (localCoeff base self vertex) core r := by
  induction core generalizing r with
  | nil => cases r <;> simp only [arrange, total, value, coeff] <;> grind
  | cons x xs ih =>
    rw [arrange, total_flat, coeff]
    congr 1
    funext d
    rw [total_flat]
    simp only [total_cons, ih, local_transfer]

private theorem total_zero {β : Type} (l : List β) (f : β → R) (h : ∀ b, f b = 0) :
    total l f = 0 := by
  induction l with
  | nil => rfl
  | cons b bs ih => rw [total, ih, h]; grind

theorem wave_cancels (core : List α) (r : Nat) (pos : r > 0)
    (ward : ∀ x, self x + vertex x = 0) :
    total (arrange core r) (value base self vertex) = 0 := by
  rw [transfer]
  induction core generalizing r with
  | nil => cases r with
    | zero => omega
    | succ r => rfl
  | cons x xs ih =>
    rw [coeff]
    apply total_zero
    intro d
    cases d with
    | zero => simp only [Nat.sub_zero, ih r pos, Lean.Grind.Semiring.mul_zero]
    | succ d => simp only [localCoeff, ward, Lean.Grind.Semiring.mul_zero,
                            Lean.Grind.Semiring.zero_mul]

end Forests
