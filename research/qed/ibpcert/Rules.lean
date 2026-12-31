import IBP
import Mixed

set_option autoImplicit false
namespace Cert
open Lean.Grind
attribute [local instance] Ring.intCast

/-- Only indices are supplied by the schedule. These guards justify
the equation even for a noncanonical, maliciously chosen index. -/
def rule (i : Node) : Option Eqn :=
  let ⟨s,a,b,c,h,u,v⟩ := i
  if ((a ≤ 0 ∨ h ≤ 0) ∧ (b ≤ 0 ∨ c ≤ 0)) ∨
     (a ≤ 0 ∧ h ≤ 0 ∧ (u ≤ 0 ∨ v ≤ 0)) then some ⟨[1],[]⟩
  else if a < 0 ∧ h ≤ 0 ∧ b > 0 ∧ c > 0 ∧ u > 0 ∧ v > 0 then
    some (insert s (a+1) b c h u v)
  else if a = 0 ∧ h = 0 ∧ b > 0 ∧ c > 0 ∧ u > 0 ∧ v > 0 then
    some (mixed s b c u v)
  else if s ≠ 0 then none
  else if b > 1 then
    if h > 0 then some (cross a (b-1) c h u v)
    else some (side a (b-1) c h u v)
  else if a > 1 ∧ b = 1 ∧ c = 1 ∧ h ≤ 0 then some (centre (a-1) h u v)
  else if a = 1 ∧ b = 1 ∧ c = 1 ∧ h < 0 then some (numerator h u v)
  else if a = 1 ∧ b = 1 ∧ c = 1 ∧ (h = 0 ∨ h = 1) then some (photon h u v)
  else none

variable {K : Type} [Field K] {d : K} {J : Family K} {G : Gamma K}

structure Laws (d : K) (J : Family K) (G : Gamma K) : Prop where
  sym : Symmetry J
  ibp : Masters.IBP d (J 0)
  schwinger : Schwinger d J
  recurs : Recurs d G
  beta : Beta J G

theorem rule_valid (laws : Laws d J G) {i : Node} {r : Eqn}
    (ok : rule i = some r) : Valid d J i r := by
  obtain ⟨s,a,b,c,h,u,v⟩ := i
  unfold rule at ok
  dsimp only at ok
  split at ok
  · rename_i hzero
    cases ok
    simp only [Valid, atNode, laws.sym.scaleless _ _ _ _ _ _ _ hzero,
      Semiring.mul_zero, linear]
  split at ok
  · rename_i hA
    obtain ⟨ha,hh,hb,hc,hu,hv⟩ := hA
    cases ok
    simpa only [Int.add_sub_cancel] using
      insert_valid laws.schwinger s (a+1) b c h u v (by omega) hh hb hc hu hv
  split at ok
  · rename_i hM
    obtain ⟨rfl,rfl,hb,hc,hu,hv⟩ := hM
    cases ok
    exact mixed_valid laws.recurs laws.beta s b c u v hb hc hu hv
  split at ok
  · contradiction
  rename_i hs
  have : s = 0 := by omega
  subst s
  split at ok
  · split at ok
    · cases ok
      simpa only [Int.sub_add_cancel] using cross_valid laws.ibp a (b-1) c h u v
    · cases ok
      simpa only [Int.sub_add_cancel] using side_valid laws.ibp a (b-1) c h u v
  split at ok
  · rename_i hA
    obtain ⟨_,rfl,rfl,hh⟩ := hA
    cases ok
    simpa only [Int.sub_add_cancel] using centre_valid laws.ibp laws.sym (a-1) h u v hh
  split at ok
  · rename_i hH
    obtain ⟨rfl,rfl,rfl,hh⟩ := hH
    cases ok
    exact numerator_valid laws.ibp laws.sym h u v hh
  split at ok
  · rename_i hP
    obtain ⟨rfl,rfl,rfl,hh⟩ := hP
    cases ok
    exact photon_valid laws.ibp laws.sym h u v hh
  contradiction

end Cert
