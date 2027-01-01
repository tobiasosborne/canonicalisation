import Identity

/-! Compare both regulated answers *before* inserting any master values.
d = 4 − 2ε. Each sector has three independently checked residuals. -/
set_option autoImplicit false
namespace QED.Bridge
open QED.Identity Formula

abbrev Raw := List Int × List Int

def horner (x : Formula) : List Int → Formula
  | [] => lit 0
  | a :: xs => plus (lit a) (times x (horner x xs))

structure Frac where
  num : Formula
  den : Formula

def read (x : Formula) (r : Raw) : Frac := ⟨horner x r.1, horner x r.2⟩

namespace Frac
def mul (f g : Frac) : Frac := ⟨times f.num g.num, times f.den g.den⟩
def add (f g : Frac) : Frac :=
  ⟨plus (times f.num g.den) (times g.num f.den), times f.den g.den⟩

def residual (f g : Frac) : Formula :=
  plus (times f.num g.den) (times (lit (-1)) (times g.num f.den))

def agrees (f g : Frac) : Bool :=
  !f.den.check && !g.den.check && (residual f g).check

variable {K : Type} [Lean.Grind.Field K]

def eval (x : K) (f : Frac) : K := f.num.eval x / f.den.eval x

theorem nonzero (f g : Frac) (ok : agrees f g = true) :
    (∃ x : Int, f.den.eval x ≠ 0) ∧ (∃ y : Int, g.den.eval y ≠ 0) := by
  simp only [agrees, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
             check_iff] at ok
  exact ⟨Classical.not_forall.mp (fun h => ok.1.1 (f.den.check_iff.mpr h)),
         Classical.not_forall.mp (fun h => ok.1.2 (g.den.check_iff.mpr h))⟩

theorem same (f g : Frac) (ok : agrees f g = true) (x : K)
    (hf : f.den.eval x ≠ 0) (hg : g.den.eval x ≠ 0) :
    f.eval x = g.eval x := by
  have h := (residual f g).certificate (Bool.and_eq_true _ _ |>.mp ok).2 x
  simp only [residual, Formula.eval, Lean.Grind.Ring.intCast_neg,
    Lean.Grind.Ring.intCast_one] at h
  unfold eval
  grind

theorem mul_eval (f g : Frac) (x : K) :
    (f.mul g).eval x = f.eval x * g.eval x := by
  simp only [eval, mul, Formula.eval]
  grind

theorem add_eval (f g : Frac) (x : K)
    (hf : f.den.eval x ≠ 0) (hg : g.den.eval x ≠ 0) :
    (f.add g).eval x = f.eval x + g.eval x := by
  simp only [eval, add, Formula.eval]
  grind
end Frac

def dim : Formula := plus (lit 4) (times (lit (-2)) var)
def cube (x : Formula) := times x (times x x)
def linear (a b : Int) := plus (lit a) (times (lit b) var)

/-- T, M/G and the rational and B parts of N. The integrals are
normalised by Γ(1+ε)^3 throughout. -/
def tad : Frac := ⟨lit 1, cube (times var (linear (-1) 1))⟩
def mixed : Frac :=
  tad.mul ⟨times (lit (-2)) (times (linear 1 (-4)) (times (linear 1 (-1)) (linear 1 (-1)))),
    times (lit 3) (times (linear 1 (-3)) (times (linear 2 (-3)) (linear 1 (-2))))⟩

def D : Formula := times (lit 3) (times (times (linear (-1) 1) (linear (-1) 2))
                                           (times (linear (-2) 3) (linear (-1) 3)))
def regular : Frac := ⟨linear 12 (-44), times (cube var) D⟩
def shifted : Frac := ⟨times (lit 32) var, D⟩

/-- Square the bubble dimension shift once, starting at h = 1 − e.
We use L_i = e³ I_{−i}, j_i = e² J_{−i}, with Γ(1+e) removed
per loop. The recurrences and radial shift are analytic hypotheses. -/
theorem dimension_shift {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
    (e B N L1 L2 L3 j1 j2 : K) (hh : 1-2*e ≠ 0)
    (hj1 : (1-2*e)*j1 = 4*e-2)
    (hj2 : (2-2*e)*j2 = (4*e-6)*j1)
    (h1 : (-3*e)*L1 = 4*e*(e^3*B) - 4*e)
    (h2 : (1-3*e)*L2 = 4*(e-1)*L1 - 4*e*j1)
    (h3 : (2-3*e)*L3 = 4*(e-2)*L2 - 4*e*j2)
    (hn : 4*(1-e)*(1-2*e)^2*e^3*N = 16*L1+8*L2+L3-16*j1-4*j2) :
    3*(e-1)*(2*e-1)*(3*e-2)*(3*e-1)*e^3*N = 12-44*e+32*e^4*B := by
  have j : j1 = -2 := by grind
  subst j1
  have cancel4 (u v : K) (h : 4*(1-2*e)*u = 4*(1-2*e)*v) : u = v := by
    clear h1 h2 h3 hn hj1 hj2
    grind
  apply cancel4
  calc
    _ = 3*(1-3*e)*(2-3*e)*(4*(1-e)*(1-2*e)^2*e^3*N) := by
      clear h1 h2 h3 hn hj1 hj2
      grind
    _ = 3*(1-3*e)*(2-3*e)*(16*L1+8*L2+L3-16*(-2)-4*j2) := by rw [hn]
    _ = 48*(1-3*e)*(2-3*e)*L1 + 12*(2-5*e)*((1-3*e)*L2)
          - 12*(1-3*e)*((2-2*e)*j2) + 96*(1-3*e)*(2-3*e) := by
      have m := congrArg (fun z => 3*(1-3*e)*z) h3
      clear h1 h2 h3 hn hj1 hj2
      grind
    _ = 32*(1-2*e)*((-3*e)*L1) + 96*(2-5*e)*e +
        24*(1-3*e)*(4*e-6) + 96*(1-3*e)*(2-3*e) := by
      rw [h2, hj2]
      clear h1 h2 h3 hn hj1 hj2
      grind
    _ = _ := by
      rw [h1]
      clear h1 h2 h3 hn hj1 hj2
      grind

/-- Raw input is in ascending powers of d for T, M, N and ε for P, Q, V. -/
def verify (t m n p q v : Raw) : Bool :=
  let t' := read dim t
  let m' := read dim m
  let n' := read dim n
  ((t'.mul tad).add (n'.mul regular)).agrees (read var p) &&
  (m'.mul mixed).agrees (read var q) &&
  (n'.mul shifted).agrees (read var v)

theorem recombine {K : Type} [Lean.Grind.CommRing K]
    (t m n T M N P Q V G B r s j : K)
    (hM : M = j * G) (hN : N = r + s * B)
    (hp : t*T + n*r = P) (hq : m*j = Q) (hv : n*s = V) :
    t*T + m*M + n*N = P + Q*G + V*B := by
  grind

/-- Read the two saved triples as the same linear combination for arbitrary
values of the two analytic functions, wherever all fractions are defined. -/
theorem verify_sound {K : Type} [Lean.Grind.Field K] (x G B : K)
    (t m n p q v : Raw) (ok : verify t m n p q v = true)
    (valid : ∀ f ∈ [(read dim t).mul tad, (read dim m).mul mixed,
                    (read dim n).mul regular, (read dim n).mul shifted,
                    read var p, read var q, read var v], f.den.eval x ≠ 0) :
    (read dim t).eval x * tad.eval x +
    (read dim m).eval x * (mixed.eval x * G) +
    (read dim n).eval x * (regular.eval x + shifted.eval x * B) =
    (read var p).eval x + (read var q).eval x * G + (read var v).eval x * B := by
  simp only [verify, Bool.and_eq_true] at ok
  obtain ⟨⟨a,b⟩,c⟩ := ok
  simp only [List.forall_mem_cons] at valid
  obtain ⟨ht,hm,hn,hs,hp,hq,hv,_⟩ := valid
  have prod_ne (a b : K) (u : a ≠ 0) (w : b ≠ 0) : a*b ≠ 0 := by
    grind
  have hr := Frac.same _ _ a x (by
    simp only [Frac.add,Formula.eval]
    exact prod_ne _ _ ht hn) hp
  have hg := Frac.same _ _ b x hm hq
  have hb := Frac.same _ _ c x hs hv
  rw [Frac.add_eval _ _ x ht hn] at hr
  simp only [Frac.mul_eval] at hr hg hb
  exact recombine _ _ _ _ _ _ _ _ _ G B _ _ _ rfl rfl hr hg hb

example : (read var ([1,1],[1])).agrees (read var ([1,0,-1],[1,-1])) = true := by decide
example : (read var ([1,1],[1])).agrees (read var ([1,0,-1,0,1],[1,-1])) = false := by decide
example : (read var ([0],[0])).agrees (read var ([0],[1])) = false := by decide

end QED.Bridge
