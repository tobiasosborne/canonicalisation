import Canon.Action
import Canon.Orbit

/-!
The answer is checked against the *other* input, the caller's action.
The certificate supplies indices into that action and a claimed result.
There is no second copy of the generators inside a proof.
-/

namespace Canon

/-- A word of generator indices, applied from left to right. -/
def walk {α : Type} (gs : List (α → α)) (x : α) : List Nat → Option α
  | [] => some x
  | i :: is => gs[i]?.bind fun g => walk gs (g x) is

/-- The relational meaning of an indexed path, including every bounds check. -/
inductive Follows {α : Type} (gs : List (α → α)) : α → List Nat → α → Prop where
  | nil (x : α) : Follows gs x [] x
  | cons {x y : α} {g : α → α} {i : Nat} {is : List Nat} :
      gs[i]? = some g → Follows gs (g x) is y → Follows gs x (i :: is) y

section
variable {α : Type} {gs : List (α → α)} {x y : α} {is : List Nat}

theorem walk_iff : walk gs x is = some y ↔ Follows gs x is y := by
  induction is generalizing x with
  | nil =>
    constructor
    · intro h
      cases Option.some.inj h
      exact .nil _
    · intro h
      cases h
      rfl
  | cons i is ih =>
    rw [walk, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨g, hi, h⟩
      exact .cons hi (ih.mp h)
    · intro h
      cases h with
      | cons hi ht => exact ⟨_, hi, ih.mpr ht⟩

theorem Follows.reachable (h : Follows gs x is y) : Reach gs x y := by
  suffices ∀ z, Reach gs z x → Reach gs z y from this x .refl
  induction h with
  | nil => exact fun _ hx => hx
  | cons hi _ ih =>
    exact fun z hx => ih z (.step hx (List.mem_iff_getElem?.mpr ⟨_, hi⟩))

end

/-- These are signs of paths to the least word. Zero means both signs occur. -/
inductive Sign where
  | positive | negative | zero
  deriving Repr, DecidableEq

def Sign.allows (s : Sign) (b : Bool) : Bool :=
  match s with
  | .positive => !b
  | .negative => b
  | .zero => true

structure Claim where
  image : Word
  sign : Sign
  path : List Nat
  opposite : Option (List Nat)
  deriving Repr, DecidableEq

/-- The semantic result. Path choice and traversal order are immaterial. -/
def Canonical (gs : List (State → State)) (root : State) (w : Word) (s : Sign) : Prop :=
  (∀ t, Reach gs root t → w ≤ t.1) ∧
  (∀ b, Reach gs root (w, b) ↔ s.allows b = true)

/-- Require both cancellation witnesses, or exactly one signed transporter. -/
def Witnesses (gs : List (State → State)) (root : State) (c : Claim) : Prop :=
  Follows gs root c.path (c.image, decide (c.sign = .negative)) ∧
    match c.sign, c.opposite with
    | .zero, some p => Follows gs root p (c.image, true)
    | .zero, none => False
    | _, some _ => False
    | _, none => True

def checkPaths (gs : List (State → State)) (root : State) (c : Claim) : Bool :=
  walk gs root c.path == some (c.image, decide (c.sign = .negative)) &&
    match c.sign, c.opposite with
    | .zero, some p => walk gs root p == some (c.image, true)
    | .zero, none => false
    | _, some _ => false
    | _, none => true

theorem checkPaths_iff {gs : List (State → State)} {root : State} {c : Claim} :
    checkPaths gs root c = true ↔ Witnesses gs root c := by
  rcases c with ⟨w, s, p, q⟩
  cases s <;> cases q <;> simp [checkPaths, Witnesses, walk_iff]

/-- Every state matters, including both parities of the same word. -/
def checkAnswer (gs : List (State → State)) (root : State) (xs : List State)
    (c : Claim) : Bool :=
  checkPaths gs root c &&
  xs.all (fun t => decide (c.image ≤ t.1)) &&
  (xs.contains (c.image, false) == c.sign.allows false) &&
  (xs.contains (c.image, true) == c.sign.allows true)

theorem checkAnswer_iff {gs : List (State → State)} {root : State} {xs : List State}
    {c : Claim} (exactOrbit : ∀ t, t ∈ xs ↔ Reach gs root t) :
    checkAnswer gs root xs c = true ↔
      Witnesses gs root c ∧ Canonical gs root c.image c.sign := by
  have signIff (b : Bool) :
      xs.contains (c.image, b) = c.sign.allows b ↔
      (Reach gs root (c.image, b) ↔ c.sign.allows b = true) := by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, exactOrbit]
  simp only [checkAnswer, Bool.and_eq_true, checkPaths_iff, List.all_eq_true,
    decide_eq_true_eq, beq_iff_eq, signIff, exactOrbit, Canonical]
  constructor
  · rintro ⟨⟨⟨paths, min⟩, pos⟩, neg⟩
    exact ⟨paths, min, fun b => by cases b <;> assumption⟩
  · rintro ⟨paths, min, signs⟩
    exact ⟨⟨⟨paths, min⟩, signs false⟩, signs true⟩

theorem Canonical.attained {gs : List (State → State)} {root : State}
    {w : Word} {s : Sign} (h : Canonical gs root w s) :
    ∃ b, Reach gs root (w, b) :=
  ⟨decide (s = .negative), (h.2 _).mpr (by cases s <;> rfl)⟩

/-- Independent accepted claims agree even if the proof trees differ. -/
theorem Canonical.unique {gs : List (State → State)} {root : State}
    {w v : Word} {s r : Sign} (h : Canonical gs root w s)
    (k : Canonical gs root v r) : w = v ∧ s = r := by
  obtain ⟨_, hw⟩ := h.attained
  obtain ⟨_, hv⟩ := k.attained
  have e : w = v := List.le_antisymm (h.1 _ hv) (k.1 _ hw)
  subst v
  have agree (b : Bool) := (h.2 b).symm.trans (k.2 b)
  have hp := agree false
  have hn := agree true
  exact ⟨rfl, by cases s <;> cases r <;> simp_all [Sign.allows]⟩

end Canon
