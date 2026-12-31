import Std

/-! Algebraic reconciliation of the independent cutoff integral and the digamma
    expansion. d=2n counts photons, R=(d−1)!/4^n and K=(d−3)!/(8 · 4^n).
    Each external identity is an explicit hypothesis, including Miki's theorem. -/
set_option autoImplicit false
namespace SelfDual.Cutoff

def corrected (d K Sprev S U V W Hp Hlo D : Rat) : Rat :=
  K * (Sprev + U*(Hp+D) + V + 2*(d-2)*(S*(Hlo+D)+W)) -
    (3/2)*(2-d)*(-K*S)*(D+5/6)

/-- The cutoff D cancels independently of the values of the Bernoulli numbers. -/
theorem subtracted (d K Sprev S U V W Hp Hlo D : Rat)
    (hu : U = (1-d/2)*S)
    (hv : V = (1-d/2)*W - d/4*S)
    (hh : (d-2)*(Hlo-Hp) = 1) :
    corrected d K Sprev S U V W Hp Hlo D =
      K*Sprev + (3/2)*K*(d-2)*(W+(Hlo-1)*S) := by
  unfold corrected
  rw [hu, hv]
  grind

/-- S=(1−y∂y)C, C=1+y∂y L and S=C²−y². Here L2 is [y^d] L². -/
theorem harmonic (d C L S W L2 Hlo Hmid H : Rat)
    (hs : S = (1-d)*C)
    (hl : d*L = C)
    (hw : W = (1-d)*(L+d/2*L2) - d*C)
    (hmid : (d-1)*(Hmid-Hlo) = 1)
    (hhi : d*(H-Hmid) = 1) :
    W+(Hlo-1)*S = (1-d)*(d/2*L2 + H*C) := by
  rw [hw, hs]
  grind

/-- Convert the binomial convolution bsum to the ordinary convolution qsum.
    q and qprev denote B_d/d and B_(d−2)/(d−2) respectively. -/
theorem reconcile (d K R Sprev S U V W Hp Hlo Hmid H D C L L2 qprev q bsum qsum : Rat)
    (hu : U = (1-d/2)*S)
    (hv : V = (1-d/2)*W - d/4*S)
    (hh : (d-2)*(Hlo-Hp) = 1)
    (hs : S = (1-d)*C)
    (hl : d*L = C)
    (hw : W = (1-d)*(L+d/2*L2) - d*C)
    (hmid : (d-1)*(Hmid-Hlo) = 1)
    (hhi : d*(H-Hmid) = 1)
    (hprev : K*Sprev = -(d-3)*qprev/32)
    (hnorm : R = 8*K*(d-2)*(d-1))
    (hq : q = R*C)
    (hb : bsum = d*R*L2)
    (miki : qsum = bsum + 2*H*q) :
    corrected d K Sprev S U V W Hp Hlo D = -((d-3)*qprev + 3*qsum)/32 := by
  rw [subtracted _ _ _ _ _ _ _ _ _ _ hu hv hh, harmonic _ _ _ _ _ _ _ _ _ hs hl hw hmid hhi,
    hprev, miki, hb, hq, hnorm]
  clear hu hv hh hs hl hw hmid hhi hprev hnorm hq hb miki
  grind

end SelfDual.Cutoff
