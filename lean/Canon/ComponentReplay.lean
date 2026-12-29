import Canon.ComponentProduct
import Canon.CosetProtocol
import Canon.Signed
import Canon.Existence

/-!
# Checked factors in the product of component groups

Keep one coset proof per class action. A group of indistinguishable
copies reuses its checked class, including the test for the negative
identity. A pinned kernel may forbid every whole-component exchange.
-/
namespace Canon.Component
open Composition Chain Open SignedImage Embedding

structure Checked (p : Problem) where
  proof : CompactCoset.Proof p.n p.m
  counts : CosetCheck.Counts
  bare : Bool
  verified : CosetCheck.Verified p proof.claim counts
  sifted : shared proof = some bare

namespace Checked

def parse (p : Problem) : Tokens.Parser (Checked p) := do
  let q ← cosetTokens p.n p.m
  match h : CompactCoset.check p q with
  | none => throw "class coset replay failed"
  | some a =>
    match e : shared q with
    | none => throw "class sign replay failed"
    | some b => return ⟨q,a,b,CompactCoset.check_verified h,e⟩

variable {p r : Problem}

def image (c : Checked p) := c.proof.claim.image.val

def model (c : Checked p) : Model :=
  ⟨SignedPerm p.n p.m, group p.n p.m, strip p.n p.m, SignedPerm.negative,
    stabiliser (validWordAction p.n p.m) (CosetCheck.allowed c.verified.valid)
      (CosetCheck.input c.verified.valid)⟩

def stats (c : Checked p) : Stats :=
  ⟨.num (c.counts.stabiliserOrder / factor c.bare),c.bare,c.proof.claim.sign == .zero⟩

theorem exact (c : Checked p) : Exact c.model c.stats := by
  refine ⟨(shared_exact c.verified c.sifted).2,?_⟩
  change _ ↔ (c.proof.claim.sign == .zero) = true
  rw [beq_iff_eq]
  exact c.verified.zero.symm

theorem same_image_iff (a : Checked p) (b : Checked r) (same : r.generators = p.generators) :
    a.image = b.image ↔ ∃ z, Reach p.steps p.root (r.input,z) := by
  obtain ⟨d,h⟩ := verify_exists p a.verified.valid
  obtain ⟨e,k⟩ := verify_exists r b.verified.valid
  have v := verify_iff.mp h
  have w := verify_iff.mp k
  rw [image,image,(a.verified.agree v).1,(b.verified.agree w).1]
  exact v.same_image_iff w same

end Checked

structure Block where
  problem : Problem
  cert : Checked problem
  copies : Nat
  exchange : Option Bool

def Block.model (b : Block) := b.cert.model.repeat b.copies b.exchange
def Block.stats (b : Block) := b.cert.stats.repeat b.copies b.exchange

def groups : List Block → Model
  | [] => .unit
  | b::bs => b.model.product (groups bs)

def combine : List Block → Stats
  | [] => .unit
  | b::bs => b.stats.product (combine bs)

theorem combine_exact (bs : List Block) : Exact (groups bs) (combine bs) := by
  induction bs with
  | nil => exact Exact.unit
  | cons b bs ih => exact (b.cert.exact.copies b.copies b.exchange).product ih

theorem combine_verified (bs : List Block) :
    HasOrder (groups bs).moves (combine bs).order.value ∧
    ((∃ x, (groups bs).moves (x,true)) ↔ (combine bs).odd = true) :=
  ⟨(combine_exact bs).order,(combine_exact bs).odd_iff⟩

end Canon.Component
