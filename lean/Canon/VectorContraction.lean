import Canon.ArrayParity
import Canon.Answer
import Canon.Wiring

/-!
# Full symmetric occurrence action on contracted vectors

A single commuting vector occurs twice per dummy. Any assignment
of the distinct dummy ends is allowed, so a word is a bijection.
Every label move forces one occurrence move between any two words.
-/

namespace Canon.VectorContraction
open CycleSymmetry ArrayParity
open Wiring (Boundary relabel negative)

variable {n : Nat} {metric : Option Bool}

def pack (n : Nat) : Bij (Port n) (Fin (2*n)) where
  toFun x := ⟨2 * x.1.val + x.2.toNat, by cases x.2 <;> simp <;> omega⟩
  inv i := (⟨i.val / 2, by omega⟩, decide (i.val % 2 = 1))
  left x := by
    rcases x with ⟨i,b⟩
    cases b <;> simp [Fin.ext_iff] <;> omega
  right i := by
    apply Fin.ext
    by_cases h : i.val % 2 = 1 <;> simp [h] <;> omega

/-- Absent metric means no individual end may flip. -/
abbrev Labels (n : Nat) (m : Option Bool) :=
  {u : Boundary n // m.isSome = true ∨ Wiring.flips u = fun _ => false}

def identity (n : Nat) (metric : Option Bool) : Labels n metric :=
  ⟨Auto.one left left, .inr rfl⟩

def onEnds (u : Boundary n) : Sym (2*n) :=
  ((pack n).symm.trans u.toBij).trans (pack n)

theorem parity_ends (u : Boundary n) : Wreath.parity (onEnds u) = negative u.toBij := by
  let e := pack n
  let xs := (List.finRange (2*n)).map e.inv
  have nd : xs.Nodup := (List.nodup_finRange _).map _ (fun _ _ h eq => h (e.symm.inj eq))
  have all (x) : x ∈ xs := List.mem_map.mpr ⟨e x,List.mem_finRange _,e.left x⟩
  have inj : Function.Injective (Fin.val ∘ e.toFun) := fun _ _ h => e.inj (Fin.ext h)
  have eq : xs.map e.toFun = List.finRange (2*n) := by
    simp [xs,List.map_map,Function.comp_def,e.right]
  rw [← Wiring.boundary_parity u inj nd all, Wreath.parity, ← eq, edgeParity, edgeParity]
  have commute : (xs.map e.toFun).map (onEnds u).toFun = (xs.map u.toBij.toFun).map e.toFun := by
    conv => lhs; rw [List.map_map]
    conv => rhs; rw [List.map_map]
    apply List.map_congr_left
    intro x _
    change e (u (e.inv (e x))) = e (u x)
    rw [e.left]
  rw [commute, inversions_map, inversions_map Fin.val e.toFun xs]

def labelOrder (n : Nat) (m : Option Bool) : Nat :=
  if m.isSome then Partitions.boundaryOrder n else factorial n

theorem label_order (n : Nat) (m : Option Bool) : Size (Labels n m) (labelOrder n m) := by
  cases m with
  | none =>
    let e : Bij (Labels n none) (Sym n) :=
      ⟨fun u => Wiring.pairPerm u.val,
        fun p => ⟨relabel (fun _ => false) p,.inr (funext fun _ => rfl)⟩,
        fun u => by
          apply Subtype.ext
          have h := u.property.resolve_left (by decide)
          exact (congrArg (fun s => relabel s (Wiring.pairPerm u.val)) h.symm).trans
            ((Wiring.boundaryBij n).left u.val),
        fun _ => Bij.ext (fun _ => rfl)⟩
    exact Size.via e (permutation_order n)
  | some b =>
    let e : Bij (Labels n (some b)) (Boundary n) :=
      ⟨Subtype.val, fun u => ⟨u,.inl rfl⟩,fun _ => rfl,fun _ => rfl⟩
    exact Size.via e (Wiring.boundary_order n)

abbrev Moves (n : Nat) (m : Option Bool) := Sym (2*n) × Labels n m

def act (w : Sym (2*n)) (g : Moves n metric) : Sym (2*n) :=
  (g.1.symm.trans w).trans (onEnds g.2.val)

/-- Forward occurrence transport, indexed by input occurrence. -/
def lift (w v : Sym (2*n)) (u : Labels n metric) : Sym (2*n) :=
  (w.trans (onEnds u.val)).trans v.symm

theorem act_iff (w v : Sym (2*n)) (g : Moves n metric) :
    act w g = v ↔ g.1 = lift w v g.2 := by
  constructor
  · intro h
    apply Bij.ext
    intro i
    have e := congrArg (fun p : Sym (2*n) => p (g.1 i)) h
    change onEnds _ (w (g.1.inv (g.1 i))) = v (g.1 i) at e
    rw [g.1.left] at e
    change g.1 i = v.inv (onEnds _ (w i))
    rw [e,v.left]
  · intro h
    apply Bij.ext
    intro i
    change onEnds _ (w (g.1.inv i)) = v i
    rw [h]
    change onEnds _ (w (w.inv ((onEnds g.2.val).inv (v i)))) = v i
    rw [w.right, Bij.right]

def transports (w v : Sym (2*n)) (metric : Option Bool) :
    Bij {g : Moves n metric // act w g = v} (Labels n metric) where
  toFun g := g.val.2
  inv u := ⟨(lift w v u,u),(act_iff ..).mpr rfl⟩
  left g := Subtype.ext (Prod.ext ((act_iff ..).mp g.property).symm rfl)
  right _ := rfl

theorem orders (w v : Sym (2*n)) (m : Option Bool) :
    Size (Moves n m) (factorial (2*n) * labelOrder n m) ∧
    Size {g : Moves n m // act w g = v} (labelOrder n m) :=
  ⟨Size.prod (permutation_order _) (label_order ..),
    Size.via (transports w v m) (label_order ..)⟩

def word (w : Sym n) : Word := (List.finRange n).map fun i => (w i).val

theorem identity_word (n : Nat) : word (Bij.refl (Fin n)) = List.range n := by
  apply List.ext_getElem <;> simp [word, Bij.refl]

private theorem sorted_le {xs ys : Word} (h : xs.Pairwise (· < ·)) (p : xs.Perm ys) : xs ≤ ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp at p
    | cons y ys =>
      rw [List.cons_le_cons_iff]
      obtain ⟨small,tail⟩ := List.pairwise_cons.mp h
      rcases List.mem_cons.mp (p.symm.subset (List.mem_cons_self (a := y) (l := ys))) with e | mem
      · subst y
        exact .inr ⟨rfl,ih tail p.cons_inv⟩
      · exact .inl (small _ mem)

theorem minimum (w : Sym n) : List.range n ≤ word w := by
  have perm : (List.finRange n).Perm ((List.finRange n).map w.toFun) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_finRange _)
      ((List.nodup_finRange _).map _ (fun _ _ h eq => h (w.inj eq)))).mpr ?_
    intro i
    exact iff_of_true (List.mem_finRange _) (List.mem_map.mpr ⟨w.inv i,List.mem_finRange _,w.right _⟩)
  apply sorted_le List.pairwise_lt_range
  rw [← identity_word n]
  simpa [word, Bij.refl, List.map_map, Function.comp_def] using perm.map Fin.val

end Canon.VectorContraction
