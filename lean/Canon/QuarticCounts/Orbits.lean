import Canon.QuarticCounts.Total

/-!
# Counting orbits by fixed points

For a finite group acting on a finite type, the numbers of fixed points add
up to the group order times the number of orbits. The proof counts pairs of
a group element and a fixed point in two ways.
-/

namespace Canon.QuarticCounts

open CycleSymmetry (Bij)

/-- A group acting on the left. -/
structure Action (G X : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ g h k, mul (mul g h) k = mul g (mul h k)
  mul_one : ∀ g, mul g one = g
  mul_inv : ∀ g, mul g (inv g) = one
  inv_mul : ∀ g, mul (inv g) g = one
  act : G → X → X
  act_one : ∀ x, act one x = x
  act_mul : ∀ g h x, act (mul g h) x = act g (act h x)

namespace Action

variable {G X : Type} (A : Action G X)

theorem act_inv (g : G) (x : X) : A.act (A.inv g) (A.act g x) = x := by
  rw [← A.act_mul, A.inv_mul, A.act_one]

/-- Two points are related when some group element takes one to the other. -/
def orbits : Setoid X where
  r x y := ∃ g, A.act g x = y
  iseqv :=
    { refl := fun x => ⟨A.one, A.act_one x⟩
      symm := fun ⟨g, h⟩ => ⟨A.inv g, by rw [← h, A.act_inv]⟩
      trans := fun ⟨g, h⟩ ⟨k, l⟩ => ⟨A.mul k g, by rw [A.act_mul, h, l]⟩ }

/-- The group elements that fix a point and those that take `r` to it. -/
def coset (r x : X) (t : G) (h : A.act t r = x) :
    Bij { g // A.act g x = x } { g // A.act g r = x } where
  toFun g := ⟨A.mul g.val t, by rw [A.act_mul, h, g.property]⟩
  inv g := ⟨A.mul g.val (A.inv t), by
    rw [A.act_mul, show A.act (A.inv t) x = r from h ▸ A.act_inv t r, g.property]⟩
  left g := Subtype.ext (by simp only [A.mul_assoc, A.mul_inv, A.mul_one])
  right g := Subtype.ext (by simp only [A.mul_assoc, A.inv_mul, A.mul_one])

/-- **Burnside's lemma.** Fixed points average to the number of orbits. -/
theorem burnside [Listed G] [Listed X] :
    (total fun g => card { x // A.act g x = x }) = card G * card (Quotient A.orbits) := by
  classical
  calc (total fun g => card { x // A.act g x = x })
      = total fun g => total fun x => if A.act g x = x then 1 else 0 :=
        total_congr fun g => (total_if (fun x => A.act g x = x) fun _ => 1).symm
    _ = total fun x => card { g // A.act g x = x } := by
        rw [total_comm]
        exact total_congr fun x => total_if (fun g => A.act g x = x) fun _ => 1
    _ = total fun q : Quotient A.orbits => card G := by
        rw [total_fibres (Quotient.mk A.orbits)]
        refine total_congr fun q => ?_
        obtain ⟨r, rfl⟩ := q.exists_rep
        have reach (x : { x // Quotient.mk A.orbits x = Quotient.mk A.orbits r }) :
            ∃ t, A.act t r = x.val := Quotient.exact x.property.symm
        calc (total fun x : { x // Quotient.mk A.orbits x = Quotient.mk A.orbits r } =>
                card { g // A.act g x.val = x.val })
            = total fun x : { x // Quotient.mk A.orbits x = Quotient.mk A.orbits r } =>
                card { g // A.act g r = x.val } :=
              total_congr fun x => (reach x).elim fun t h => card_bij (A.coset r x.val t h)
          _ = card G := by
              rw [card, total_fibres fun g => (⟨A.act g r, Quotient.sound
                (A.orbits.symm ⟨g, rfl⟩)⟩ :
                  { x // Quotient.mk A.orbits x = Quotient.mk A.orbits r })]
              refine total_congr fun x => card_bij ⟨fun g => ⟨g.val, Subtype.ext g.property⟩,
                fun g => ⟨g.val, congrArg Subtype.val g.property⟩, fun _ => rfl, fun _ => rfl⟩
    _ = card G * card (Quotient A.orbits) := total_const _

end Action

end Canon.QuarticCounts
