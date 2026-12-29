import Canon.Bar

/-!
Certificate replay independent of elimination. Positive evidence gives a
gauge. Negative evidence gives an integral row with zero boundary and a
nonzero pairing. The caller supplies the original equations separately.
-/
namespace Canon.PhaseCheck
open Pointed.Bar Torus Lean.Grind

variable {R C P : Type} [IntModule P] [DecidableEq P]

def gauge (rs : Enum R) (cs : Enum C) (D : Matrix R C) (b : R → P) (x : C → P) :=
  rs.items.all fun i => decide (dot cs.items (D i) x = b i)

def obstruction (rs : Enum R) (cs : Enum C) (D : Matrix R C) (b : R → P) (z : R → Int) :=
  (cs.items.all fun j => decide (dot rs.items z (fun i => D i j) = 0)) &&
    decide (dot rs.items z b ≠ 0)

theorem gauge_iff (rs : Enum R) (cs : Enum C) (D : Matrix R C) (b : R → P) (x : C → P) :
    gauge rs cs D b x = true ↔ Torus.apply cs.items D x = b := by
  simp [gauge, List.all_eq_true, rs.full, funext_iff, Torus.apply]

theorem obstruction_iff (rs : Enum R) (cs : Enum C) (D : Matrix R C) (b : R → P)
    (z : R → Int) : obstruction rs cs D b z = true ↔
    (∀ j, dot rs.items z (fun i => D i j) = 0) ∧ dot rs.items z b ≠ 0 := by
  simp [obstruction, List.all_eq_true, cs.full]

theorem excludes (rs : Enum R) (cs : Enum C) (D : Matrix R C) (b : R → P)
    (z : R → Int) (ok : obstruction rs cs D b z = true) :
    ¬∃ x, Torus.apply cs.items D x = b := by
  obtain ⟨cycle,detected⟩ := (obstruction_iff ..).mp ok
  exact Torus.obstruction _ _ D z b cycle detected

theorem complete [DecidableEq R] [DecidableEq C] (roots : Roots P)
    (rs : Enum R) (cs : Enum C) (D : Matrix R C) (b : R → P) :
    (¬∃ x, gauge rs cs D b x = true) ↔ ∃ z, obstruction rs cs D b z = true := by
  simp only [gauge_iff, obstruction_iff]
  exact (plan rs cs D).alternative roots rs.items rs.nd rs.full b

namespace Examples
open Pointed Pointed.Klein Torus.Turn

def arrows : Enum (Unit × Bool) :=
  ⟨[((),false),((),true)], by decide, by rintro ⟨x,g⟩; cases x; cases g <;> decide⟩

def pairs : Enum (Unit × Bool × Bool) :=
  ⟨[((),false,false),((),false,true),((),true,false),((),true,true)], by decide,
    by rintro ⟨x,g,h⟩; cases x; cases g <;> cases h <;> decide⟩

def triples : Enum (Unit × Bool × Bool × Bool) :=
  ⟨[false,true].flatMap fun a => pairs.items.map fun (_,b,c) => ((),a,b,c),
    by decide, by rintro ⟨x,g,h,k⟩; cases x; cases g <;> cases h <;> cases k <;> decide⟩

def regularPairs : Enum (Bool × Bool × Bool) :=
  ⟨[false,true].flatMap fun x => pairs.items.map fun (_,a,b) => (x,a,b),
    by decide, by rintro ⟨x,g,h⟩; cases x <;> cases g <;> cases h <;> decide⟩

def regularTriples : Enum (Bool × Bool × Bool × Bool) :=
  ⟨[false,true].flatMap fun x => triples.items.map fun (_,a,b,c) => (x,a,b,c),
    by decide, by rintro ⟨x,g,h,k⟩; cases x <;> cases g <;> cases h <;> cases k <;> decide⟩

def elements := [V.e,V.a,V.b,V.c]

def kleinArrows : Enum (Unit × V) :=
  ⟨elements.map ((),·), by decide, by rintro ⟨x,g⟩; cases x; cases g <;> decide⟩

def kleinPairs : Enum (Unit × V × V) :=
  ⟨elements.flatMap fun g => elements.map fun h => ((),g,h), by decide,
    by rintro ⟨x,g,h⟩; cases x; cases g <;> cases h <;> decide⟩

def readVec {A : Type} [BEq A] {B : Type} [Zero B] (s : Enum A) (v : List B) (a : A) :=
  (v[s.items.idxOf a]?).getD 0

def checkKlein (z : List Int) : Bool :=
  z.length == kleinPairs.items.length &&
    obstruction kleinPairs kleinArrows (matrix₁ (point group))
      (fun (_,g,h) => representative minus g h) (readVec kleinPairs z)

def checkPoint (z : List Int) : Bool :=
  z.length == triples.items.length &&
    obstruction triples pairs (matrix₂ (point two))
      (fun (_,a,b,c) => -parity minus a b c) (readVec triples z)

def checkSign (v : List Turn) : Bool :=
  let u := readVec arrows v
  v.length == arrows.items.length && decide (u ((),false) = 0) &&
    gauge pairs arrows (matrix₁ (point two))
      (fun (_,a,b) => if a && b then minus else 0) u

def checkRegular (v : List Turn) : Bool :=
  let u := readVec regularPairs v
  v.length == regularPairs.items.length &&
    (regularPairs.items.all fun a => decide (pin (allow₂ two) u a = u a)) &&
    gauge regularTriples regularPairs (matrix₂ (regular two))
      (fun (_,a,b,c) => -parity minus a b c) u

theorem regular_sound (v : List Turn) (ok : checkRegular v) :
    Coherent (regular two) (parity minus) (lift₂ two (readVec regularPairs v)) := by
  simp only [checkRegular, Bool.and_eq_true] at ok
  have eq := (gauge_iff ..).mp ok.2
  intro x g h k
  rw [← compile₂ (regular two) regularPairs, eq]

theorem point_sound (z : List Int) (ok : checkPoint z) :
    ¬∃ u, Coherent (point two) (parity minus) (lift₂ two u) := by
  simp only [checkPoint, Bool.and_eq_true] at ok
  have bad := excludes _ _ _ _ _ ok.2
  rintro ⟨u,h⟩
  apply bad
  refine ⟨u, ?_⟩
  funext ⟨x,a,b,c⟩
  rw [compile₂]
  exact h x a b c

theorem sign_sound (v : List Turn) (ok : checkSign v) (g h : Bool) :
    d₁ (point two) (lift₁ two (readVec arrows v)) () g h =
      if g && h then minus else 0 := by
  simp only [checkSign, Bool.and_eq_true] at ok
  have eq := (gauge_iff ..).mp ok.2
  rw [← compile₁ (point two) arrows, eq]
  simp

theorem klein_sound (z : List Int) (ok : checkKlein z) :
    ¬∃ u, ∀ g h, d₁ (point group) (lift₁ group u) () g h = representative minus g h := by
  simp only [checkKlein, Bool.and_eq_true] at ok
  have bad := excludes _ _ _ _ _ ok.2
  rintro ⟨u,h⟩
  apply bad
  refine ⟨u, ?_⟩
  funext ⟨x,g,k⟩
  cases x
  rw [compile₁]
  exact h g k

end Examples
end Canon.PhaseCheck
