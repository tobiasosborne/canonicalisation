import Canon.Covariant.Jets
import Canon.Antisymmetriser

/-!
# From marked sources to ordinary contractions

A source supplies the surrounding factors and the slots of one marked
identity, or a word with two marked sets for alternation. Neither
canonical labels nor sparse equations are part of this description.
-/
namespace Canon.Covariant
open QuarticCheck CycleSymmetry

abbrev Expression := List (Word × Rat)
def value (f : Word → Rat) (x : Expression) := lsum x fun t => t.2 * f t.1

def plug (rest : Word) (e : Nat) : Jet → Word
  | .one a => a :: rest
  | .pair a b => a.map (·.getD e) :: b.map (·.getD e) :: rest

def fresh (w : Word) := (0 :: w.flatten).max (by simp) + 1

theorem unused (w : Word) : fresh w ∉ w.flatten := by
  intro mem
  have le := List.le_max_of_mem (List.mem_cons_of_mem 0 mem)
  exact Nat.not_succ_le_self _ le

def close (rest : Word) (e : Nat) (x y : List Jet) : Expression :=
  x.map (fun t => (plug rest e t, 1)) ++ y.map (fun t => (plug rest e t, -1))

/-- The final contraction can be taken after the tensor law. It only
has to act additively on the actual jets in the two lists. -/
def Closing (f : Word → Rat) (rest : Word) (e : Nat) (x y : List Jet) : Prop :=
  ∃ (V : Type) (_ : Lean.Grind.CommRing V) (C : Calculus V) (readout : V → Rat),
    readout 0 = 0 ∧ (∀ a b, readout (a + b) = readout a + readout b) ∧
    ∀ t ∈ x ++ y, f (plug rest e t) = readout (C.value t)

variable {f : Word → Rat} {x y : List Jet} {rest : Word} {e : Nat}

theorem close_ok (law : Law x y) (model : Closing f rest e x y) :
    value f (close rest e x y) = 0 := by
  obtain ⟨V, inst, C, g, zero, add, actual⟩ := model
  have comm (z : List Jet) (hz : z ⊆ x ++ y) (q : Rat) :
      lsum z (fun t => q * f (plug rest e t)) = q * g (lsum z C.value) := by
    induction z with
    | nil => rw [lsum_nil, lsum_nil, zero, Rat.mul_zero]
    | cons t z ih =>
      rw [lsum_cons, lsum_cons, actual _ (hz List.mem_cons_self), add, Rat.mul_add, ih]
      exact fun _ ht => hz (List.mem_cons_of_mem _ ht)
  rw [value, close, lsum_append, lsum_map, lsum_map]
  dsimp only
  rw [comm x (fun _ hx => List.mem_append_left _ hx), comm y (fun _ hy => List.mem_append_right _ hy),
    law.sound C]
  grind

inductive Mark where
  | cyclic
  | bianchi (firstPair : Bool)
  | commute (position : Nat)

def jets : Mark → Factor → Option (List Jet × List Jet)
  | .cyclic, a::b::c::d::ds =>
    some ([.one (a::b::c::d::ds), .one (a::c::d::b::ds), .one (a::d::b::c::ds)],[])
  | .bianchi false, a::b::c::d::e::ds =>
    some ([.one (a::b::c::d::e::ds), .one (a::b::d::e::c::ds), .one (a::b::e::c::d::ds)],[])
  | .bianchi true, a::b::c::d::e::ds =>
    some ([.one (a::b::c::d::e::ds), .one (b::e::c::d::a::ds), .one (e::a::c::d::b::ds)],[])
  | .commute j, t => do
    let w := t.take (4+j)
    let c :: d :: ds := t.drop (4+j) | none
    if 4 ≤ w.length then
      some (.one (w ++ c :: d :: ds) :: tail w c d ds, [.one (w ++ d :: c :: ds)])
    else none
  | _, _ => none

theorem jets_ok {m : Mark} {t : Factor} (h : jets m t = some (x,y)) : Law x y := by
  unfold jets at h
  split at h
  · rename_i a b c d ds
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simpa [outer_one] using (Law.cyclic a b c d).iterate ds
  · rename_i a b c d e ds
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simpa [outer_one] using (Law.second a b c d e).iterate ds
  · rename_i a b c d e ds
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simpa [outer_one] using (Law.first a b c d e).iterate ds
  · dsimp only at h
    split at h
    · split at h
      · rename_i hw
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact commutator _ hw _ _ _
      · contradiction
    · contradiction
  · contradiction

/-- All permutations, each once, by the image of zero and the
permutation of the remaining entries. -/
def permutations : (n : Nat) → List (Antisymmetriser.Perm n)
  | 0 => [Bij.refl _]
  | n+1 =>
    (List.finRange (n+1)).flatMap fun i =>
      (permutations n).map fun p => (Bij.permStep n).inv (i,p)

theorem permutations_nodup (n : Nat) : (permutations n).Nodup := by
  induction n with
  | zero => simp [permutations]
  | succ n ih =>
    rw [permutations, List.Nodup, List.pairwise_flatMap]
    constructor
    · intro i _
      exact List.pairwise_map.mpr (ih.imp fun {a b} h e =>
        h (congrArg Prod.snd ((Bij.permStep n).symm.inj e)))
    · refine (List.nodup_finRange _).imp fun {i j} h a ha b hb eq => ?_
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hb
      exact h (congrArg Prod.fst ((Bij.permStep n).symm.inj eq))

theorem permutations_length (n : Nat) : (permutations n).length = factorial n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have count (xs : List (Fin (n+1))) :
        (xs.flatMap fun i => (permutations n).map fun p =>
          (Bij.permStep n).inv (i,p)).length = xs.length * factorial n := by
      induction xs with
      | nil => simp
      | cons i xs step =>
        rw [List.flatMap_cons, List.length_append, List.length_map, ih, step, List.length_cons,
          Nat.succ_mul, Nat.add_comm]
    rw [permutations, count, List.length_finRange, factorial]

/-- At the kth occurrence of the first mark put the kth new name. At the
kth occurrence of the second put the name specified by p(k). -/
def wire (w : Word) (p : Antisymmetriser.Perm 5) : Word :=
  let step (x : Nat) : StateM (Nat × Nat) Nat := do
    let (a,b) ← get
    if x == 14 then
      set (a+1,b)
      return 16+a
    if x == 15 then
      set (a,b+1)
      return 16+(p (Fin.ofNat 5 b)).val
    return x
  (w.mapM (List.mapM step)).run' (0,0)

def alternate (w : Word) : Expression :=
  (permutations 5).map fun p => (wire w p, sign (Wreath.parity p))

/-- Realise the marked word by assigning four-dimensional index
values. Other slots, multiplicities and metric weights belong to g. -/
def Four (f : Word → Rat) (w : Word) :=
  ∃ (I : Type) (args : List I) (a : I → Fin 5 → Fin 4) (g : I → (Fin 5 → Fin 4) → Rat),
    ∀ p : Antisymmetriser.Perm 5, f (wire w p) =
      Coefficients.read (fun z => g z (a z ∘ p.toFun)) args

private theorem read_sum {I : Type} (l : List I) (g : I → Rat) :
    lsum l g = Coefficients.read g l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [lsum_cons, Coefficients.read, ih]

theorem alternate_ok {w : Word} (h : Four f w) : value f (alternate w) = 0 := by
  obtain ⟨I, args, a, g, actual⟩ := h
  have zero := Antisymmetriser.four_dimensions (permutations 5) (permutations_nodup 5)
    (permutations_length 5) args a g
  rw [value, alternate, lsum_map, ← zero, ← read_sum]
  refine lsum_congr fun p _ => ?_
  dsimp only
  rw [actual, ← Coefficients.read_scale]
  refine congrArg (fun h => Coefficients.read h args) (funext fun z => ?_)
  cases e : Wreath.parity p <;> simp [Antisymmetriser.summand, sign, e] <;> grind

end Canon.Covariant
