import Canon.Wreath

/-!
A compressed stabiliser description. Place any one of the local
generators at any one occurrence, or exchange two entire occurrences.
The proofs do not need a list of all the resulting elements.
-/

namespace Canon.Wreath

open Composition Chain CycleSymmetry Schreier

variable {G : Type} {K : Group G} {n : Nat} {S : List G}

def single (K : Group G) (i : Fin n) : Open.Hom K (group K n) where
  map s := ⟨fun j => if j = i then s else K.one, Bij.refl _⟩
  map_mul a b := by
    refine Move.ext (fun j => ?_) (fun _ => rfl)
    by_cases h : j = i <;> simp [group, Bij.refl, h, K.one_mul]

def exchange (K : Group G) (p : Bij (Fin n) (Fin n)) : Move G n := ⟨fun _ => K.one, p⟩

private def flip (i j k : Fin n) := if k = i then j else if k = j then i else k

private theorem flip_left (i j : Fin n) : flip i j i = j := by simp [flip]
private theorem flip_right (i j : Fin n) : flip i j j = i := by
  by_cases e : j = i <;> simp [flip, e]

private theorem twice (i j k : Fin n) : flip i j (flip i j k) = k := by
  by_cases e : k = i
  · rw [e, flip_left, flip_right]
  by_cases f : k = j
  · rw [f, flip_right, flip_left]
  simp [flip, e, f]

def transposition (i j : Fin n) : Bij (Fin n) (Fin n) :=
  ⟨flip i j, flip i j, twice i j, twice i j⟩

def Atom (K : Group G) (S : List G) (g : Move G n) : Prop :=
  (∃ i, ∃ s ∈ S, g = (single K i).map s) ∨ (∃ i j, g = exchange K (transposition i j))

private theorem inside {g : Move G n} (h : Atom K S g) : Copies (Generated K S) n g := by
  rcases h with ⟨i,s,hs,rfl⟩ | ⟨i,j,rfl⟩
  · intro j
    show Generated K S (if j = i then s else K.one)
    split
    · exact .gen hs
    · exact .one
  · exact fun _ => .one

private theorem perm_generated (K : Group G) (S : List G) (p : Bij (Fin n) (Fin n))
    (xs : List (Fin n)) (fixed : ∀ i, i ∉ xs → p i = i) :
    Closure (group K n) (Atom K S) (exchange K p) := by
  induction xs generalizing p with
  | nil =>
    have e : p = Bij.refl _ := Bij.ext fun i => fixed i (by simp)
    rw [e]
    exact .one
  | cons i xs ih =>
    let q := transposition i (p i)
    have tail : ∀ j, j ∉ xs → p.trans q j = j := by
      intro j hj
      change flip i (p i) (p j) = j
      by_cases ji : j = i
      · rw [ji, flip_right]
      have pj := fixed j (by simp [hj, ji])
      have ne : j ≠ p i := fun e => ji (p.inj (pj.trans e))
      simp [flip, pj, ji, ne]
    have e : exchange K p = (group K n).mul (exchange K (p.trans q)) (exchange K q) :=
      Move.ext (fun _ => (K.one_mul _).symm) (fun j => (twice i (p i) (p j)).symm)
    rw [e]
    exact .mul (ih _ tail) (.gen (.inr ⟨_,_,rfl⟩))

private theorem parts_generated (K : Group G) (S : List G) (u : Fin n → G)
    (allowed : ∀ i, Generated K S (u i)) (xs : List (Fin n)) (nd : xs.Nodup) :
    Closure (group K n) (Atom K S) (⟨fun j => if j ∈ xs then u j else K.one, Bij.refl _⟩) := by
  induction xs with
  | nil =>
    simp only [List.not_mem_nil, ↓reduceIte]
    exact .one
  | cons i xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    let r : Move G n := ⟨fun j => if j ∈ xs then u j else K.one, Bij.refl _⟩
    have lifted : Closure (group K n) (Atom K S) ((single K i).map (u i)) := by
      apply ((single K i).generated_map (allowed i)).lift
      intro g hg
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hg
      exact .gen (.inl ⟨i,s,hs,rfl⟩)
    have e : (⟨fun j => if j ∈ i::xs then u j else K.one, Bij.refl _⟩ : Move G n) =
        (group K n).mul ((single K i).map (u i)) r := by
      refine Move.ext (fun j => ?_) (fun _ => rfl)
      by_cases ji : j = i <;> simp [single, group, r, Bij.refl, ji, fresh, K.one_mul, K.mul_one]
    rw [e]
    exact .mul lifted (ih tail)

theorem generates (K : Group G) (S : List G) (n : Nat) :
    Closure (group K n) (Atom K S) = Copies (Generated K S) n := by
  funext g
  apply propext
  constructor
  · intro hg
    have sub := subgroup (Coset.generated_subgroup K S) n
    induction hg with
    | one => exact sub.one
    | gen h => exact inside h
    | mul _ _ ih ih' => exact sub.mul ih ih'
    | inv _ ih => exact sub.inv ih
  · intro hg
    have p := perm_generated K S g.perm (List.finRange n)
      (fun i miss => absurd (List.mem_finRange i) miss)
    have v := parts_generated K S g.parts hg (List.finRange n) (List.nodup_finRange n)
    simp only [List.mem_finRange, ↓reduceIte] at v
    have e : (group K n).mul ⟨g.parts, Bij.refl _⟩ (exchange K g.perm) = g :=
      Move.ext (fun _ => K.mul_one _) (fun _ => rfl)
    exact e ▸ Closure.mul v p

variable {H : G → Prop} {neg : G → Bool}

theorem odd_iff (sub : IsSubgroup K H) (mul : ∀ g h, neg (K.mul g h) = (neg g ^^ neg h))
    (e : Bool) (n : Nat) :
    (∃ g, Copies H n g ∧ sign neg e g = true) ↔
      (0 < n ∧ ∃ x, H x ∧ neg x = true) ∨ (1 < n ∧ e = true) := by
  have one : neg K.one = false := by
    rw [← K.one_mul K.one, mul, Bool.xor_self]
  constructor
  · rintro ⟨g, hg, odd⟩
    by_cases hit : ∃ i, neg (g.parts i) = true
    · obtain ⟨i, hi⟩ := hit
      exact .inl ⟨i.pos, g.parts i, hg i, hi⟩
    have even : (fun i => neg (g.parts i)) = fun _ => false :=
      funext fun i => Bool.eq_false_iff.mpr (fun h => hit ⟨i,h⟩)
    simp only [sign, even, xorFin_const, Bool.false_and, Bool.false_xor, Bool.and_eq_true] at odd
    refine .inr ⟨?_, odd.1⟩
    exact Nat.lt_of_not_ge (fun h => Bool.false_ne_true
      ((parity_small g.perm h).symm.trans odd.2))
  · rintro (⟨pos, x, hx, odd⟩ | ⟨two, rfl⟩)
    · let i : Fin n := ⟨0,pos⟩
      refine ⟨(single K i).map x, fun j => ?_, ?_⟩
      · show H (if j = i then x else K.one)
        split <;> first | exact hx | exact sub.one
      · have bits : (fun j => neg (((single K i).map x).parts j)) =
            fun j => if j = i then true else false := by
          funext j
          by_cases h : j = i <;> simp [single,h,odd,one]
        rw [sign, bits, xorFin_single]
        simp [single, parity_one]
    · cases n with
      | zero => contradiction
      | succ n =>
        cases n with
        | zero => contradiction
        | succ n =>
          exact ⟨exchange K (swap n), fun _ => sub.one, by
            simp [exchange, sign, one, xorFin_const, swap_parity]⟩

/-- Convert an odd-fixer test and an attained sign into both directions of
the signed transporter contract, also for a nonfaithful action. -/
theorem signs {X : Type} {A : RightAction K X} {x c : X} {t : G}
    (sub : IsSubgroup K H) (mul : ∀ g h, neg (K.mul g h) = (neg g ^^ neg h))
    (base : Open.Transport A H x c t) {s : Sign}
    (zero : s = .zero ↔ ∃ k, stabiliser A H x k ∧ neg k = true)
    (attained : s.allows (neg t) = true) (b : Bool) :
    (∃ g, Open.Transport A H x c g ∧ neg g = b) ↔ s.allows b = true := by
  constructor
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨k,hk,rfl,_⟩ := (Open.left_torsor sub base g).mp hg
    rw [mul]
    cases bit : neg k with
    | false => simpa only [Bool.false_xor] using attained
    | true => rw [zero.mpr ⟨k,hk,bit⟩]; rfl
  · intro hit
    by_cases eq : neg t = b
    · exact ⟨t,base,eq⟩
    have both : s = .zero := by
      cases s <;> cases b <;> cases ht : neg t <;> simp_all [Sign.allows]
    obtain ⟨k, hk, odd⟩ := zero.mp both
    refine ⟨_, Open.Transport.trans sub hk base, ?_⟩
    rw [mul, odd]
    cases ht : neg t <;> cases b <;> simp_all

end Canon.Wreath
