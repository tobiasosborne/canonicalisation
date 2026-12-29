import Canon.CompactCoset
import Canon.WreathGenerators

/-!
# Replay one checked component at arbitrary multiplicity

The input declares independent copies and full exchanges. No attempt is
made to infer independence from a dense set of generators. The factorials,
local moves, exchanges and representative remain symbolic at runtime.
-/

namespace Canon.Power

open Composition Chain CycleSymmetry Wreath CosetCheck

def result (s : Sign) (e : Bool) (n : Nat) : Sign :=
  if n = 0 then .positive
  else if s = .zero ∨ (1 < n ∧ e = true) then .zero
  else if s = .negative ∧ n % 2 = 1 then .negative else .positive

theorem zero_iff {s : Sign} {e : Bool} {n : Nat} :
    result s e n = .zero ↔ (0 < n ∧ s = .zero) ∨ (1 < n ∧ e = true) := by
  cases n with
  | zero => simp [result]
  | succ n => cases s <;> cases e <;> cases n <;> simp [result] <;> split <;> decide

theorem allows {s : Sign} {e b : Bool} {n : Nat} (h : s.allows b = true) :
    (result s e n).allows (b && decide (n % 2 = 1)) = true := by
  cases n with
  | zero => simp [result, Sign.allows]
  | succ n =>
    unfold result
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    split
    · rfl
    · rename_i h'
      by_cases odd : (n + 1) % 2 = 1 <;> cases b <;> cases s <;> simp_all [Sign.allows]

/-- The order is deliberately a formula. It can be far larger than the
data needed to certify or query the group. -/
structure Formula where
  base : Nat
  copies : Nat
  deriving Repr, DecidableEq

def Formula.value (f : Formula) : Nat := f.base ^ f.copies * factorial f.copies

variable {p : Problem} {q : CompactCoset.Proof p.n p.m} {a : Counts}

abbrev Comp (p : Problem) := Embedding.SignedPerm p.n p.m
abbrev problemGroup (p : Problem) := Embedding.group p.n p.m
abbrev act (p : Problem) (n : Nat) := action (Embedding.validWordAction p.n p.m) n
abbrev negative (p : Problem) (e : Bool) (n : Nat) :=
  sign (G := Comp p) (n := n) Embedding.SignedPerm.negative e

structure Verified (p : Problem) (q : CompactCoset.Proof p.n p.m) (n : Nat)
    (e : Bool) (s : Sign) (size fix : Formula) : Prop where
  valid : p.Valid
  least : Minimum (act p n) (fun u v => ∀ i, u i ≤ v i)
    (fun _ => input valid) (fun _ => q.claim.image) (diagonal q.claim.transporter n)
    (Copies (allowed valid) n)
  groupSize : HasOrder (Copies (allowed valid) n) size.value
  stabiliserSize : HasOrder (stabiliser (act p n) (Copies (allowed valid) n)
    (fun _ => input valid)) fix.value
  generators : Schreier.Closure (group (problemGroup p) n) (Atom (problemGroup p) q.claim.fixers) =
    stabiliser (act p n) (Copies (allowed valid) n) (fun _ => input valid)
  transports : ∀ g, Open.Transport (act p n) (Copies (allowed valid) n) (fun _ => input valid)
      (fun _ => q.claim.image) g ↔
      ∃ k, Schreier.Closure (group (problemGroup p) n) (Atom (problemGroup p) q.claim.fixers) k ∧
        g = (group (problemGroup p) n).mul k (diagonal q.claim.transporter n)
  zero : s = .zero ↔ ∃ k, stabiliser (act p n) (Copies (allowed valid) n)
    (fun _ => input valid) k ∧ negative p e n k = true
  bits : ∀ b, (∃ g, Open.Transport (act p n) (Copies (allowed valid) n)
    (fun _ => input valid) (fun _ => q.claim.image) g ∧ negative p e n g = b) ↔
      s.allows b = true

private theorem local_bit (h : CosetCheck.Verified p q.claim a) :
    q.claim.sign.allows q.claim.transporter.negative = true := by
  apply (h.answer.2 _).mp
  apply (Embedding.signed_orbit_iff h.valid _).mpr
  refine ⟨_, h.exact.minimum.permitted, ?_⟩
  rw [Embedding.decode_step _ h.valid.1]
  exact Prod.ext (congrArg Subtype.val h.exact.minimum.reaches) (Bool.false_xor _)

theorem lift (v : CosetCheck.Verified p q.claim a) (n : Nat) (e : Bool) :
    Verified p q n e (result q.claim.sign e n) ⟨a.groupOrder,n⟩ ⟨a.stabiliserOrder,n⟩ := by
  have sub := Coset.generated_subgroup (problemGroup p) (Embedding.encodeAll v.valid.2)
  have stab := sub.stabiliser (Embedding.validWordAction p.n p.m) (input v.valid)
  have base := Wreath.minimum v.exact.minimum n
  have eq := stabiliser_eq (Embedding.validWordAction p.n p.m) (allowed v.valid) (input v.valid) n
  have gens := generates (problemGroup p) q.claim.fixers n
  rw [v.exact.stabiliser, ← eq] at gens
  have hit : Open.Transport (act p n) (Copies (allowed v.valid) n)
      (fun _ => input v.valid) (fun _ => q.claim.image) (diagonal q.claim.transporter n) :=
    ⟨base.permitted, base.reaches⟩
  have zero : result q.claim.sign e n = .zero ↔ ∃ k,
      stabiliser (act p n) (Copies (allowed v.valid) n)
        (fun _ => input v.valid) k ∧ negative p e n k = true := by
    rw [zero_iff, v.zero, eq]
    exact (odd_iff stab Embedding.negative_mul e n).symm
  refine ⟨v.valid, base, Wreath.order v.groupOrder n, ?_, gens, ?_, zero, ?_⟩
  · rw [eq]
    exact Wreath.order v.stabiliserOrder n
  · intro g
    rw [gens]
    constructor
    · intro hg
      obtain ⟨u, hu, e, _⟩ := (Open.left_torsor (subgroup sub n) hit g).mp hg
      exact ⟨u,hu,e⟩
    · rintro ⟨u,hu,rfl⟩
      exact Open.Transport.trans (subgroup sub n) hu hit
  · apply signs (subgroup sub n) (character Embedding.negative_mul e) hit zero
    rw [repeat_sign]
    exact allows (local_bit v)

def check (p : Problem) (q : CompactCoset.Proof p.n p.m) (n : Nat) (e : Bool) :
    Option (Sign × Formula × Formula) :=
  (CompactCoset.check p q).map fun a =>
    (result q.claim.sign e n, ⟨a.groupOrder,n⟩, ⟨a.stabiliserOrder,n⟩)

theorem check_verified {n : Nat} {e : Bool} {s : Sign} {size fix : Formula}
    (pass : check p q n e = some (s,size,fix)) : Verified p q n e s size fix := by
  obtain ⟨_, ok, eq⟩ := Option.map_eq_some_iff.mp pass
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
  exact lift (CompactCoset.check_verified ok) n e

end Canon.Power
