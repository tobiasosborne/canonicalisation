import Canon.Quartic.Monomial
import Canon.QuarticCheck.Atlas

/-!
One typed input for graph coverage, dimensions and explicit bases. The
streaming implementation can discard the large matrices after each row.
-/
namespace Canon.Quartic.Certificate

inductive Presentation where
  | fourier (ds : List Descriptor)
  | ordinary (masks : List Nat)

structure Claim where
  graph : QuarticCheck.Row
  basis : Presentation

def decode (n : Nat) (data : Array Nat) : Matrix := fun a b =>
  let i := min a b
  let j := max a b
  data[i*n - i*(i-1)/2 + (j-i)]?.getD 0

def upper (n : Nat) (m : Matrix) : List Nat :=
  (QuarticCheck.pairs n).map fun ij => m ij.1.val ij.2.val

def Consistent (n : Nat) (c : Claim) : Prop :=
  let m := decode n c.graph.edges.toArray
  upper n m = c.graph.edges ∧
  match c.basis with
  | .fourier ds => ds.length = c.graph.dim ∧ verifyBasis n m c.graph.order ds
  | .ordinary xs => xs.length = c.graph.dim ∧ Ordinary.verify n m c.graph.order xs

def row (n : Nat) (c : Claim) : Option QuarticCheck.Entry := do
  let m := decode n c.graph.edges.toArray
  guard (upper n m == c.graph.edges)
  match c.basis with
  | .fourier ds => guard (ds.length == c.graph.dim && verifyBasis n m c.graph.order ds)
  | .ordinary xs => guard (xs.length == c.graph.dim && Ordinary.verify n m c.graph.order xs)
  QuarticCheck.checkRow n c.graph

theorem row_iff {n : Nat} {c : Claim} {e : QuarticCheck.Entry} :
    row n c = some e ↔ Consistent n c ∧ QuarticCheck.checkRow n c.graph = some e := by
  cases h : c.basis <;>
    simp [row, Consistent, h, guard, Option.bind_eq_bind, Option.bind_eq_some_iff, and_assoc]

theorem stream {n : Nat} {cs : List Claim} {es : List QuarticCheck.Entry} :
    cs.mapM (row n) = some es →
      (∀ c ∈ cs, Consistent n c) ∧
      QuarticCheck.checkRows n (cs.map Claim.graph) = some es := by
  induction cs generalizing es with
  | nil => simp [QuarticCheck.checkRows]
  | cons c cs ih =>
    rw [List.mapM_cons]
    cases e : row n c with
    | none => simp
    | some head =>
      cases f : cs.mapM (row n) with
      | none => simp
      | some tail =>
        obtain ⟨hc, hg⟩ := row_iff.mp e
        obtain ⟨hcs, hgs⟩ := ih f
        simp [QuarticCheck.checkRows, hc, hg, hgs]
        grind

/-- Acceptance binds every requested presentation to the same matrix
and dimension as the complete, irredundant graph atlas. -/
theorem accepted {n : Nat} {cs : List Claim} {es : List QuarticCheck.Entry}
    (h : cs.mapM (row n) = some es) (ok : QuarticCheck.complete n es) :
    (∀ c ∈ cs, Consistent n c) ∧
    (∃ M, QuarticCheck.Atlas n (cs.map Claim.graph) M) ∧
    QuarticCheck.HasDim (QuarticCheck.Invariant (F := Rat) n) (es.map (·.dim)).sum := by
  obtain ⟨basis, graphs⟩ := stream h
  exact ⟨basis, QuarticCheck.complete_sound graphs ok⟩

end Canon.Quartic.Certificate
