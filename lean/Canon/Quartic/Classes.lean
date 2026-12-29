import Canon.Quartic.Contraction

/-!
# Functionals from one signed function per diagram

Take one representative of every diagram and a signed invariant function on
each. They extend in exactly one way to a functional on all contractions that
respects the curvature relations.
-/

namespace Canon.Quartic.Compact

open Lean.Grind Canon.QuarticCheck
open CycleSymmetry (Bij)
open Matching

variable {n k : Nat} {F : Type} [Field F]

/-- A functional is determined at every matching by its values along any
diagram equivalent to it. -/
theorem Curved.transport {f : Matching n → F} (hf : Curved f) {g : Move n} {M N : Matching n}
    (hg : Maps g M N) : f N = flip (parity g) (along f M (g.inv.carry fun _ => 0)) := by
  let x := g.inv.carry fun _ => 0
  let h := g.mul (spin x).inv
  have target : act h (act (spin x) M) = N := by
    rw [← act_mul, show h.mul (spin x) = g from Move.ext fun s => by simp [h], maps_iff.mp hg]
  have keeps : Keeps h := fun v => by
    have hc : h.carry (fun _ => 0) = fun _ => 0 := by
      rw [Move.carry_mul, spin_inv_carry]
      change g.carry (g.inv.carry _) = _
      rw [← Move.carry_mul, show g.mul g.inv = Move.one n from Move.ext fun s => by simp,
        Move.carry_one]
    have := h.carry_on (fun _ => 0) v
    rw [hc] at this
    exact this.symm
  have signs := hf.keeps keeps (act (spin x) M)
  rw [target] at signs
  refine signs.trans (congrArg (flip · _) ?_)
  rw [parity_mul, parity_inv, parity_spin, Bool.xor_false]

section Glue

variable {M : Fin k → Matching n} (unique : ∀ N, ∃ i, Same (M i) N ∧ ∀ j, Same (M j) N → j = i)

/-- Move each matching to its representative and evaluate there. -/
noncomputable def glue (h : Fin k → (Fin n → Fin 3) → F) (N : Matching n) : F :=
  let i := Classical.choose (unique N)
  let g := Classical.choose (Classical.choose_spec (unique N)).1
  flip (parity g) (h i (g.inv.carry fun _ => 0))

variable {h : Fin k → (Fin n → Fin 3) → F} (hh : ∀ i, Riemann (M i) (h i))
include hh

/-- The value does not depend on the chosen move. -/
theorem glue_eq {i : Fin k} {g : Move n} {N : Matching n} (hg : Maps g (M i) N) :
    glue unique h N = flip (parity g) (h i (g.inv.carry fun _ => 0)) := by
  rw [glue]
  dsimp only
  have hc := Classical.choose_spec (Classical.choose_spec (unique N)).1
  have hi := (Classical.choose_spec (unique N)).2 i ⟨g, hg⟩
  generalize Classical.choose (Classical.choose_spec (unique N)).1 = c at *
  generalize Classical.choose (unique N) = j at *
  subst hi
  have := (hh i).symm ⟨c.inv.mul g, hc.inv.mul hg⟩ (g.inv.carry fun _ => 0)
  rw [← Move.carry_mul, show (c.inv.mul g).mul g.inv = c.inv from Move.ext fun s => by simp] at this
  rw [this, flip_flip, parity_mul, parity_inv, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

theorem glue_moved (m : Move n) (N : Matching n) {i : Fin k} {g : Move n} (hg : Maps g (M i) N) :
    glue unique h (act m N) =
      flip (parity m ^^ parity g) (h i (g.inv.carry (m.inv.carry fun _ => 0))) := by
  rw [glue_eq unique hh ((maps_act m N).mul hg), parity_mul, ← Move.carry_mul]
  exact congrArg (flip _) (congrArg (h i) (congrArg (Move.carry · _) (Move.ext fun s => rfl)))

theorem glue_keeps {m : Move n} (keeps : Keeps m) : Signs (glue unique h) m := fun N => by
  obtain ⟨i, ⟨g, hg⟩, _⟩ := unique N
  have still : m.inv.carry (fun _ => 0) = fun _ => 0 := by
    have : m.carry (fun _ => 0) = fun _ => 0 := funext fun v => by
      rw [← m.on_on_inv v, Move.carry_on]
      exact keeps _
    conv => lhs; rw [← this]
    exact Move.carry_inv m _
  rw [glue_moved unique hh m N hg, still, glue_eq unique hh hg, flip_flip]

/-- The extension respects the four relations. -/
theorem glue_curved : Curved (glue unique h) where
  factors p N := by
    have := glue_keeps unique hh (m := rename p) (fun v => build_turn _ _ v 0) N
    rwa [parity_rename, flip_false] at this
  antisymmetry v N := by
    have := glue_keeps unique hh (m := within v swapPair) (fun u => by
      rw [within, build_turn]
      split <;> rfl) N
    rw [parity_within] at this
    exact this
  exchange v N := by
    have := glue_keeps unique hh (m := within v swapPairs) (fun u => by
      rw [within, build_turn]
      split <;> rfl) N
    rw [parity_within] at this
    exact this
  bianchi v N := by
    obtain ⟨i, ⟨g, hg⟩, _⟩ := unique N
    -- The slot cycle at `v` changes the choice at `v` only.
    have choice (a : Fin 3) : (within v (turnBy a)).inv.carry (fun _ => 0) =
        put (fun _ => 0) v a := by
      have : (within v (turnBy a)).carry (put (fun _ => 0) v a) = fun _ => 0 := funext fun u => by
        have := (within v (turnBy a)).carry_on (put (fun _ => 0) v a) u
        rw [show (within v (turnBy a)).on u = u from build_on _ _ u] at this
        rw [this, within, build_turn, put]
        split
        · exact (show ∀ a : Fin 3, splitOf (turnBy a 0) (turnBy a a.succ) = 0 by decide +kernel) a
        · rfl
      conv => lhs; rw [← this]
      exact Move.carry_inv _ _
    have even (a : Fin 3) : parity (within v (turnBy a)) = false := by
      rw [parity_within]
      revert a
      decide +kernel
    have value (a : Fin 3) : glue unique h (act (within v (turnBy a)) N) =
        flip (parity g) (h i (g.inv.carry (put (fun _ => 0) v a))) := by
      rw [glue_moved unique hh _ N hg, even, Bool.false_xor, choice]
    have v0 := value 0
    rw [show within v (turnBy 0) = Move.one n from within_refl v, act_one] at v0
    have v1 := value 1
    have v2 := value 2
    have sum := (hh i).bianchi.carry g.inv v fun _ => 0
    change glue unique h N + glue unique h (act (within v (turnBy 1)) N) +
      glue unique h (act (within v (turnBy 2)) N) = 0
    rw [v0, v1, v2, ← flip_add, ← flip_add, sum, flip_zero]

/-- On each representative the extension is the given function. -/
theorem glue_along (i : Fin k) : along (glue unique h) (M i) = h i := funext fun x => by
  rw [along, glue_eq unique hh (maps_act (spin x) (M i)), parity_spin, flip_false, spin_inv_carry]

omit hh in
include unique in
/-- Two functionals that agree along the representatives are equal. -/
theorem curved_ext {f f' : Matching n → F} (hf : Curved f) (hf' : Curved f')
    (eq : ∀ i, along f (M i) = along f' (M i)) : f = f' := funext fun N => by
  obtain ⟨i, ⟨g, hg⟩, _⟩ := unique N
  rw [hf.transport hg, hf'.transport hg, eq]

end Glue

end Canon.Quartic.Compact
