import Canon.PrimitiveQuotient

/-! Exact commutative quotient for the supplied identities. Products are
equations and can be used in either direction inside a larger product.
Different derivations of the same factorisation must agree. -/

namespace Canon.Primitive.Products

abbrev Rule := Nat × Nat × Nat
abbrev Word := List Nat

inductive Equal (links : Array Edge) (rules : Array Rule) : Word → Word → Prop
  | commute {x y : Word} : x.Perm y → Equal links rules x y
  | move {i j : Nat} : (i,j) ∈ links → Equal links rules [i] [j]
  | factor {i j k : Nat} : (i,j,k) ∈ rules → Equal links rules [i] [j,k]
  | multiply {w x y z : Word} : Equal links rules w x → Equal links rules y z →
      Equal links rules (w ++ y) (x ++ z)
  | symm {x y : Word} : Equal links rules x y → Equal links rules y x
  | trans {x y z : Word} : Equal links rules x y → Equal links rules y z → Equal links rules x z

structure Term where
  rank : Nat
  pointer : Nat
  factors : Word
deriving Inhabited

abbrev Terms := Array Term

def term (ts : Terms) (i : Nat) : Term := ts[i]?.getD default
def word (ts : Terms) (i : Nat) : Word := (term ts i).factors

def reduction (rs : Forest) (ts : Terms) (rules : Array Rule) (i : Nat) : Bool :=
  match (term ts i).pointer with
  | 0 => word ts i == [(row rs i).rep]
  | p+1 =>
    match rules[p]? with
    | none => false
    | some (a,b,c) => a == i && decide (b < rs.size) && decide (c < rs.size) &&
        decide ((term ts b).rank < (term ts i).rank) &&
        decide ((term ts c).rank < (term ts i).rank)

def verify (rs : Forest) (links : Array Edge) (rules : Array Rule) (ts : Terms) : Bool :=
  forestOK rs links && ts.size == rs.size &&
  links.all (fun e => (word ts e.1).isPerm (word ts e.2)) &&
  rules.all (fun x => decide (x.1 < rs.size) && decide (x.2.1 < rs.size) &&
    decide (x.2.2 < rs.size) &&
    (word ts x.1).isPerm (word ts x.2.1 ++ word ts x.2.2)) &&
  (List.range rs.size).all (reduction rs ts rules)

variable {rs : Forest} {links : Array Edge} {rules : Array Rule} {ts : Terms}

private theorem stable (ok : verify rs links rules ts = true) :
    (∀ i j, (i,j) ∈ links → (word ts i).Perm (word ts j)) ∧
    (∀ i j k, (i,j,k) ∈ rules → (word ts i).Perm (word ts j ++ word ts k)) := by
  simp only [verify, Bool.and_eq_true, Array.all_eq_true, List.isPerm_iff] at ok
  constructor
  · intro i j h
    obtain ⟨index,hidx,e⟩ := Array.mem_iff_getElem.mp h
    simpa only [e] using ok.1.1.2 index hidx
  · intro i j k h
    obtain ⟨index,hidx,e⟩ := Array.mem_iff_getElem.mp h
    simpa only [e] using (ok.1.2 index hidx).2

theorem invariant (ok : verify rs links rules ts = true) {x y : Word}
    (h : Equal links rules x y) :
    (x.flatMap (word ts)).Perm (y.flatMap (word ts)) := by
  induction h with
  | commute eq => exact eq.flatMap_right _
  | move m => simpa using (stable ok).1 _ _ m
  | factor m => simpa using (stable ok).2 _ _ _ m
  | multiply _ _ left right => simpa using left.append right
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

private theorem from_path {i j : Nat} (path : Related links i j) :
    Equal links rules [i] [j] := by
  induction path with
  | refl => exact .commute .rfl
  | link m => exact .move m
  | symm _ ih => exact .symm ih
  | trans _ _ left right => exact .trans left right

/-- Each row reduces to the reported word by following either the
component forest or one product split into two lower-rank rows. -/
theorem reduces {i : Nat} (ok : verify rs links rules ts = true) (hi : i < rs.size) :
    Equal links rules [i] (word ts i) := by
  have checked := ok
  simp only [verify, Bool.and_eq_true, List.all_eq_true] at checked
  have step := checked.2 _ (List.mem_range.mpr hi)
  unfold reduction at step
  cases h : (term ts i).pointer with
  | zero =>
    simp [h] at step
    rw [step]
    exact from_path (to_rep checked.1.1.1.1 hi)
  | succ p =>
    cases hp : rules[p]? with
    | none => simp [h,hp] at step
    | some v =>
      obtain ⟨a,b,c⟩ := v
      simp [h,hp,and_assoc] at step
      obtain ⟨rfl,hb,hc,lb,lc⟩ := step
      have m := Array.mem_of_getElem? hp
      refine .trans (.factor m) (.trans ?_ (.commute ((stable ok).2 _ _ _ m).symm))
      exact Equal.multiply (reduces ok hb) (reduces ok hc)
termination_by (term ts i).rank

theorem exact_words {i j : Nat} (ok : verify rs links rules ts = true)
    (hi : i < rs.size) (hj : j < rs.size) :
    (word ts i).Perm (word ts j) ↔ Equal links rules [i] [j] := by
  constructor
  · intro eq
    exact .trans (reduces ok hi) (.trans (.commute eq) (.symm (reduces ok hj)))
  · intro h
    simpa using invariant ok h

end Canon.Primitive.Products
