import Canon.CycleSymmetry
import Canon.OpenBoundary

/-!
# Independent component moves and exchanges

Index local moves by the input occurrence. Components stay distinguishable
in the group even if they have no slots or if their signs cancel each other.
-/

namespace Canon.Wreath

open Composition Chain CycleSymmetry

variable {G X : Type} {K : Group G} {n a : Nat} {H : G → Prop}

structure Move (G : Type) (n : Nat) where
  parts : Fin n → G
  perm : Bij (Fin n) (Fin n)

@[ext] theorem Move.ext {g h : Move G n} (parts : ∀ i, g.parts i = h.parts i)
    (perm : ∀ i, g.perm i = h.perm i) : g = h := by
  cases g
  cases h
  congr
  · exact funext parts
  · exact Bij.ext perm

def group (K : Group G) (n : Nat) : Group (Move G n) where
  one := ⟨fun _ => K.one, Bij.refl _⟩
  mul g h := ⟨fun i => K.mul (g.parts i) (h.parts (g.perm i)), g.perm.trans h.perm⟩
  inv g := ⟨fun i => K.inv (g.parts (g.perm.inv i)), g.perm.symm⟩
  mul_assoc _ _ _ := Move.ext (fun _ => K.mul_assoc _ _ _) (fun _ => rfl)
  one_mul _ := Move.ext (fun _ => K.one_mul _) (fun _ => rfl)
  mul_one _ := Move.ext (fun _ => K.mul_one _) (fun _ => rfl)
  inv_mul g := Move.ext (fun _ => K.inv_mul _) g.perm.right
  mul_inv g := Move.ext (fun i => by
    change K.mul _ (K.inv (g.parts (g.perm.inv (g.perm i)))) = K.one
    rw [g.perm.left, K.mul_inv]) g.perm.left

def action (A : RightAction K X) (n : Nat) : RightAction (group K n) (Fin n → X) where
  act x g i := A.act (x (g.perm.inv i)) (g.parts (g.perm.inv i))
  act_one x := funext fun _ => A.act_one _
  act_mul x g h := by
    funext i
    simp only [group, Bij.trans, A.act_mul, g.perm.right]

def Copies (H : G → Prop) (n : Nat) (g : Move G n) : Prop := ∀ i, H (g.parts i)

theorem subgroup (s : IsSubgroup K H) (n : Nat) : IsSubgroup (group K n) (Copies H n) :=
  ⟨fun _ => s.one, fun hg hh i => s.mul (hg i) (hh _), fun hg _ => s.inv (hg _)⟩

private theorem to_size (card : HasOrder H a) : Size (Subtype H) a := by
  classical
  obtain ⟨xs, nd, mem, rfl⟩ := card
  let index (x : Subtype H) : Fin xs.length :=
    ⟨xs.idxOf x.val, List.idxOf_lt_length_of_mem ((mem _).mpr x.property)⟩
  let read (i : Fin xs.length) : Subtype H := ⟨xs[i], (mem _).mp (List.getElem_mem _)⟩
  exact ⟨⟨index, read, fun _ => Subtype.ext (List.getElem_idxOf _),
    fun i => Fin.ext (nd.idxOf_getElem i.val _)⟩⟩

private theorem of_size (card : Size (Subtype H) a) : HasOrder H a := by
  obtain ⟨e⟩ := card
  refine ⟨List.ofFn fun i => (e.inv i).val, ?_, ?_, List.length_ofFn⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    simp only [List.getElem_ofFn] at eq
    have := congrArg e.toFun (Subtype.ext eq)
    rw [e.right, e.right] at this
    exact (Nat.ne_of_lt lt) (congrArg Fin.val this)
  · intro x
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.inv i).property
    · intro hx
      exact ⟨e ⟨x, hx⟩, congrArg Subtype.val (e.left _)⟩

theorem order (card : HasOrder H a) (n : Nat) :
    HasOrder (Copies H n) (a^n * factorial n) := by
  let unpack : Bij (Subtype (Copies H n))
      ((Fin n → Subtype H) × Bij (Fin n) (Fin n)) :=
    ⟨fun g => (fun i => ⟨g.val.parts i, g.property i⟩, g.val.perm),
     fun m => ⟨⟨fun i => (m.1 i).val, m.2⟩, fun i => (m.1 i).property⟩,
     fun _ => rfl, fun _ => rfl⟩
  exact of_size (Size.via unpack ((to_size card).power n |>.prod (permutation_order n)))

variable {A : RightAction K X} {x c : X} {t : G}

def diagonal (t : G) (n : Nat) : Move G n := ⟨fun _ => t, Bij.refl _⟩

theorem constant_iff (g : Move G n) :
    (action A n).act (fun _ => x) g = (fun _ => c) ↔ ∀ i, A.act x (g.parts i) = c := by
  constructor
  · intro h i
    have := congrFun h (g.perm i)
    simpa only [action, g.perm.left] using this
  · exact fun h => funext fun _ => h _

theorem stabiliser_eq (A : RightAction K X) (H : G → Prop) (x : X) (n : Nat) :
    stabiliser (action A n) (Copies H n) (fun _ => x) = Copies (stabiliser A H x) n := by
  funext g
  apply propext
  rw [stabiliser, RightAction.Fixes, constant_iff]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

theorem minimum [LE X] (base : Minimum A (· ≤ ·) x c t H) (n : Nat) :
    Minimum (action A n) (fun xs ys => ∀ i, xs i ≤ ys i)
      (fun _ => x) (fun _ => c) (diagonal t n) (Copies H n) :=
  ⟨fun _ => base.permitted, (constant_iff _).mpr (fun _ => base.reaches),
    fun _ m _ => base.least _ (m _)⟩

def parity (p : Bij (Fin n) (Fin n)) : Bool :=
  edgeParity Fin.val (List.finRange n) p

def sign (neg : G → Bool) (exchange : Bool) (g : Move G n) : Bool :=
  xorFin (fun i => neg (g.parts i)) ^^ (exchange && parity g.perm)

theorem character {neg : G → Bool} (mul : ∀ g h, neg (K.mul g h) = (neg g ^^ neg h))
    (exchange : Bool) (g h : Move G n) :
    sign neg exchange ((group K n).mul g h) = (sign neg exchange g ^^ sign neg exchange h) := by
  simp only [sign, group, mul, xorFin_xor, parity,
    edgeParity_mul (fun _ _ => Fin.ext) (List.nodup_finRange _) List.mem_finRange]
  rw [xorFin_perm g.perm (fun i => neg (h.parts i))]
  cases exchange <;> simp [Bool.xor_left_comm, Bool.xor_comm]

theorem parity_one (n : Nat) : parity (Bij.refl (Fin n)) = false := by
  simp [parity, edgeParity, Bij.refl]

theorem repeat_sign (neg : G → Bool) (exchange : Bool) (t : G) (n : Nat) :
    sign neg exchange (diagonal t n) = (neg t && decide (n % 2 = 1)) := by
  simp [sign, diagonal, parity_one, xorFin_const]

theorem parity_small (p : Bij (Fin n) (Fin n)) (small : n ≤ 1) : parity p = false := by
  have eq : p = Bij.refl _ := Bij.ext fun i => Fin.ext (by
    change (p i).val = i.val
    omega)
  rw [eq, parity_one]

private def switch (i : Fin (n+2)) : Fin (n+2) :=
  if i = 0 then 1 else if i = 1 then 0 else i

private theorem switch_twice (i : Fin (n+2)) : switch (switch i) = i := by
  have ne : (1 : Fin (n+2)) ≠ 0 := fun h => Nat.one_ne_zero (congrArg Fin.val h)
  by_cases a : i = 0
  · simp [a, switch, ne]
  by_cases b : i = 1
  · simp [b, switch, ne]
  simp [switch, a, b]

def swap (n : Nat) : Bij (Fin (n+2)) (Fin (n+2)) :=
  ⟨switch, switch, switch_twice, switch_twice⟩

theorem swap_parity (n : Nat) : parity (swap n) = true := by
  let tail := (List.finRange n).map fun i => i.succ.succ
  have layout : List.finRange (n+2) = 0 :: 1 :: tail := by
    rw [List.finRange_succ, List.finRange_succ, List.map_cons, List.map_map]
    rfl
  have fixed : tail.map (swap n).toFun = tail := by
    change (List.map _ _).map _ = _
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    show switch i.succ.succ = _
    have ne : i.succ.succ ≠ 1 := fun h => by
      have q := congrArg Fin.val h
      change i.val + 2 = 1 at q
      omega
    simp [switch, ne, Fin.succ_ne_zero]
  have first : (swap n) 0 = 1 := by simp [swap, switch]
  have second : (swap n) 1 = 0 := by simp [swap, switch, show (1 : Fin (n+2)) ≠ 0 by exact fun h => Nat.one_ne_zero (congrArg Fin.val h)]
  rw [parity, edgeParity, layout, List.map_cons, List.map_cons, fixed, first, second]
  simp only [inversions, List.map_cons, xorList, Fin.val_zero, Fin.val_one,
    Nat.zero_lt_succ, decide_true, Nat.not_lt_zero, decide_false]
  simp [Bool.xor_comm]

end Canon.Wreath
