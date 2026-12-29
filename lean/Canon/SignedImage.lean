import Canon.OpenGlue
import Canon.WreathGenerators

/-!
# Counting shared signs

A decorated move retains a visible homomorphic image and one bit for
the whole move. On combining factors the bits are XORed. Several
local negative identities can contribute only one extra factor two.
-/

namespace Canon.SignedImage

open Composition Chain Open Wreath

variable {G B : Type} {K : Group G} {L : Group B} {H : G → Prop}
  {φ : Hom K L} {neg : G → Bool} {n a : Nat} {u : Bool}

/-- The observable pair, including its single global sign. -/
def Image (φ : Hom K L) (neg : G → Bool) (H : G → Prop) (b : B × Bool) : Prop :=
  ∃ g, H g ∧ φ.map g = b.1 ∧ neg g = b.2

def Hidden (φ : Hom K L) (neg : G → Bool) (H : G → Prop) : Prop :=
  ∃ k, φ.Kernel H k ∧ neg k = true

/-- Count visible moves and record whether one of them has both signs. -/
structure Summary (φ : Hom K L) (neg : G → Bool) (H : G → Prop) (a : Nat) (u : Bool) : Prop where
  subgroup : IsSubgroup K H
  mul : ∀ g h, neg (K.mul g h) = (neg g ^^ neg h)
  count : HasOrder (φ.Image H) a
  hidden : Hidden φ neg H ↔ u = true

def factor (u : Bool) : Nat := if u then 2 else 1

theorem Summary.order (s : Summary φ neg H a u) :
    HasOrder (Image φ neg H) (a * factor u) := by
  cases u with
  | true =>
    obtain ⟨k, hk, odd⟩ := s.hidden.mpr rfl
    have eq : Image φ neg H = Both (φ.Image H) (fun _ => True) := by
      funext y
      apply propext
      constructor
      · rintro ⟨g, hg, e, _⟩
        exact ⟨⟨g,hg,e⟩, trivial⟩
      · rintro ⟨⟨g,hg,e⟩,_⟩
        by_cases hit : neg g = y.2
        · exact ⟨g,hg,e,hit⟩
        refine ⟨_, s.subgroup.mul hk.1 hg, ?_, ?_⟩
        · rw [φ.map_mul, hk.2, L.one_mul, e]
        · rw [s.mul, odd]
          cases gbit : neg g <;> cases ybit : y.2 <;> simp_all
    rw [eq]
    exact both_order s.count ⟨[false,true], by decide, fun b => by cases b <;> simp, rfl⟩
  | false =>
    have even (k) (hk : φ.Kernel H k) : neg k = false := Bool.eq_false_iff.mpr fun h =>
      Bool.false_ne_true (s.hidden.mp ⟨k,hk,h⟩)
    obtain ⟨χ, he⟩ := (sign_descends_iff s.subgroup s.mul).mpr even
    obtain ⟨ys, nd, mem, rfl⟩ := s.count
    refine ⟨ys.map fun y => (y,χ y),
      List.pairwise_map.mpr (nd.imp fun ne eq => ne (congrArg Prod.fst eq)), ?_,
      by simp [factor]⟩
    rintro ⟨y,b⟩
    constructor
    · intro h
      obtain ⟨z, hy, eq⟩ := List.mem_map.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨g,hg,rfl⟩ := (mem _).mp hy
      exact ⟨g,hg,rfl,he g hg⟩
    · rintro ⟨g,hg,rfl,rfl⟩
      exact List.mem_map.mpr ⟨_, (mem _).mpr ⟨g,hg,rfl⟩, Prod.ext rfl (he g hg).symm⟩

private theorem neutral (K : Group G) (mul : ∀ g h, neg (K.mul g h) = (neg g ^^ neg h)) :
    neg K.one = false := by rw [← K.one_mul K.one, mul, Bool.xor_self]

variable {G' B' : Type} {K' : Group G'} {L' : Group B'} {H' : G' → Prop}
  {ψ : Hom K' L'} {neg' : G' → Bool} {b : Nat} {v : Bool}

theorem Summary.product (s : Summary φ neg H a u) (t : Summary ψ neg' H' b v) :
    Summary (φ.both ψ) (fun g => neg g.1 ^^ neg' g.2) (Both H H') (a*b) (u || v) := by
  refine ⟨both_subgroup s.subgroup t.subgroup, ?_, ?_, ?_⟩
  · intro g h
    simp only [pair, s.mul, t.mul, Bool.xor_assoc]
    rw [Bool.xor_left_comm (neg h.1)]
  · have eq : (φ.both ψ).Image (Both H H') = Both (φ.Image H) (ψ.Image H') := by
      funext x
      apply propext
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact ⟨⟨_,hg.1,rfl⟩, ⟨_,hg.2,rfl⟩⟩
      · rintro ⟨⟨g,hg,eg⟩, ⟨h,hh,eh⟩⟩
        exact ⟨(g,h), ⟨hg,hh⟩, Prod.ext eg eh⟩
    rw [eq]
    exact both_order s.count t.count
  · rw [Bool.or_eq_true, ← s.hidden, ← t.hidden]
    constructor
    · rintro ⟨⟨g,h⟩, ⟨⟨hg,hh⟩,eq⟩, odd⟩
      change (neg g ^^ neg' h) = true at odd
      by_cases bit : neg g = true
      · exact .inl ⟨g,⟨hg,congrArg Prod.fst eq⟩,bit⟩
      · exact .inr ⟨h,⟨hh,congrArg Prod.snd eq⟩,by simpa [bit] using odd⟩
    · rintro (⟨g, ⟨hg,eg⟩, odd⟩ | ⟨h, ⟨hh,eh⟩, odd⟩)
      · exact ⟨(g, K'.one), ⟨⟨hg,t.subgroup.one⟩, Prod.ext eg ψ.map_one⟩,
          show (neg g ^^ neg' K'.one) = true by rw [odd, neutral K' t.mul]; rfl⟩
      · exact ⟨(K.one, h), ⟨⟨s.subgroup.one,hh⟩, Prod.ext φ.map_one eh⟩,
          show (neg K.one ^^ neg' h) = true by rw [odd, neutral K s.mul]; rfl⟩

/-- All occurrence permutations remain observable. The projection forgets
only information inside each copy. -/
def visible (φ : Hom K L) (n : Nat) : Hom (group K n) (group L n) where
  map g := ⟨fun i => φ.map (g.parts i), g.perm⟩
  map_mul _ _ := Move.ext (fun _ => φ.map_mul _ _) (fun _ => rfl)

theorem Summary.power (s : Summary φ neg H a u) (n : Nat) (e : Bool) :
    Summary (visible φ n) (sign neg e) (Copies H n)
      (a^n * CycleSymmetry.factorial n) (decide (0 < n) && u) := by
  refine ⟨Wreath.subgroup s.subgroup n, character s.mul e, ?_, ?_⟩
  · have eq : (visible φ n).Image (Copies H n) = Copies (φ.Image H) n := by
      funext x
      apply propext
      constructor
      · rintro ⟨g,hg,rfl⟩
        exact fun i => ⟨_, hg i, rfl⟩
      · intro hx
        obtain ⟨f, hf⟩ := Classical.axiomOfChoice (show ∀ i, ∃ g, H g ∧ φ.map g = x.parts i from hx)
        exact ⟨⟨f,x.perm⟩, fun i => (hf i).1, Move.ext (fun i => (hf i).2) (fun _ => rfl)⟩
    rw [eq]
    exact Wreath.order s.count n
  · rw [Bool.and_eq_true, decide_eq_true_eq, ← s.hidden]
    constructor
    · rintro ⟨g,⟨hg,eq⟩,odd⟩
      have perm : g.perm = CycleSymmetry.Bij.refl _ := congrArg Move.perm eq
      rw [sign, perm, parity_one, Bool.and_false, Bool.xor_false] at odd
      by_cases hit : ∃ i, neg (g.parts i) = true
      · obtain ⟨i,hi⟩ := hit
        exact ⟨i.pos, g.parts i, ⟨hg i, congrArg (fun m => m.parts i) eq⟩, hi⟩
      · have even : (fun i => neg (g.parts i)) = fun _ => false :=
          funext fun i => Bool.eq_false_iff.mpr (fun h => hit ⟨i,h⟩)
        simp [even, CycleSymmetry.xorFin_const] at odd
    · rintro ⟨pos,g,⟨hg,eq⟩,odd⟩
      let i : Fin n := ⟨0,pos⟩
      refine ⟨(single K i).map g, ⟨fun j => ?_, Move.ext (fun j => ?_) (fun _ => rfl)⟩, ?_⟩
      · show H (if j = i then g else K.one)
        split <;> first | exact hg | exact s.subgroup.one
      · show φ.map (if j = i then g else K.one) = L.one
        split <;> first | exact eq | exact φ.map_one
      · have bits : (fun j => neg (((single K i).map g).parts j)) =
            fun j => if j = i then true else false := by
          funext j
          by_cases h : j = i <;> simp [single,h,odd,neutral K s.mul]
        rw [sign, bits, CycleSymmetry.xorFin_single]
        simp [single, parity_one]

end Canon.SignedImage
