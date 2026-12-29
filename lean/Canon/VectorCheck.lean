import Canon.VectorSign
import Canon.Tokens

/-! Compact evidence for a flat tensor-v1 document of contracted vectors. -/
namespace Canon.VectorContraction
open CycleSymmetry ArrayParity

structure Input where
  pairs : Nat
  metric : Option Bool
  odd : Bool
  labels : Array Nat

structure Claim where
  pairs : Nat
  parity : Bool
  sign : Sign
  deriving Repr, DecidableEq

def solve (x : Input) : Option Claim := do
  guard (x.labels.size == 2*x.pairs)
  let b ← ArrayParity.check x.labels
  return ⟨x.pairs, b, result x.pairs x.metric x.odd b⟩

def check (x : Input) (c : Claim) : Bool := solve x == some c

private theorem read_iff {a : Array Nat} {n : Nat} {b : Bool} (h : a.size = n) :
    ArrayParity.check a = some b ↔ ∃ w : Sym n, word w = a.toList ∧ Wreath.parity w = b := by
  subst n
  have display (p : Sym a.size) : Shows ⟨a,rfl⟩ p ↔ word p = a.toList := by
    constructor
    · intro s
      apply List.ext_getElem (by simp [word])
      intro i hi hj
      simp only [word, List.getElem_map, List.getElem_finRange, Array.getElem_toList]
      exact (s _).symm
    · intro e i
      have l : i.val < (word p).length := by simp [word]
      have v := List.getElem_of_eq e l
      simpa [word,ArrayParity.get] using v.symm
  constructor
  · intro ok
    obtain ⟨p,hp,e⟩ := check_sound ok
    exact ⟨p,(display p).mp hp,e⟩
  · rintro ⟨p,hp,rfl⟩
    exact check_complete ((display p).mpr hp)

variable {x : Input} {c : Claim}

theorem check_iff : check x c = true ↔ ∃ w : Sym (2*x.pairs),
    word w = x.labels.toList ∧ c = ⟨x.pairs, Wreath.parity w,
      result x.pairs x.metric x.odd (Wreath.parity w)⟩ := by
  rw [check, beq_iff_eq]
  unfold solve
  constructor
  · intro h
    obtain ⟨_,hg,h⟩ := Option.bind_eq_some_iff.mp h
    have size : x.labels.size = 2*x.pairs := by
      by_cases same : x.labels.size = 2*x.pairs
      · exact same
      · simp [guard,same] at hg
    obtain ⟨b,hb,hc⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,rfl⟩ := (read_iff size).mp hb
    exact ⟨w,hw,(Option.some.inj hc).symm⟩
  · rintro ⟨w,hw,rfl⟩
    have size : x.labels.size = 2*x.pairs := by simpa [word] using (congrArg List.length hw).symm
    have ok := (read_iff size).mpr ⟨w,hw,rfl⟩
    simp [size,ok,guard]

/-- Symbolic order and canonical range, actual input as transporter,
all sign possibilities, and an exact parametrisation of every fibre. -/
structure Verified (x : Input) (c : Claim) (w : Sym (2*x.pairs)) : Prop where
  input : word w = x.labels.toList
  count : c.pairs = x.pairs
  parity : Wreath.parity w = c.parity
  image : word (Bij.refl (Fin (2*x.pairs))) = List.range (2*x.pairs)
  least : ∀ g : Moves x.pairs x.metric, List.range (2*x.pairs) ≤ word (act w g)
  reaches : act w (w,identity x.pairs x.metric) = Bij.refl _
  fibre : ∀ (v : Sym (2*x.pairs)) (g : Moves x.pairs x.metric), act w g = v ↔ g.1 = lift w v g.2
  signs : ∀ b, (∃ g : Moves x.pairs x.metric, act w g = Bij.refl _ ∧ bit x.odd g = b) ↔
    c.sign.allows b = true
  zero : c.sign = .zero ↔ ∃ g : Moves x.pairs x.metric, act w g = w ∧ bit x.odd g = true
  groupOrder : Size (Moves x.pairs x.metric) (factorial (2*x.pairs) * labelOrder x.pairs x.metric)
  stabiliserOrder : Size {g : Moves x.pairs x.metric // act w g = w} (labelOrder x.pairs x.metric)

theorem check_verified (ok : check x c = true) : ∃ w, Verified x c w := by
  obtain ⟨w,hw,rfl⟩ := check_iff.mp ok
  have size := orders w w x.metric
  refine ⟨w,hw,rfl,rfl,identity_word _,fun g => minimum _,?_,act_iff w,minimum_signs w x.metric x.odd,
    zero_iff ..,size.1,size.2⟩
  apply Bij.ext
  intro i
  change pack _ ((pack _).inv (w (w.inv i))) = i
  rw [w.right, Bij.right]

end Canon.VectorContraction
