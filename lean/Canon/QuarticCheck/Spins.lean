import Canon.QuarticCheck.Curvature

/-!
# Counting curvature invariants by labelling signs

Each generator permutes the `2 ^ n` choices of signs and multiplies by a power
of a cube root of unity. Label every orbit from a root. An orbit with two
different accumulated powers at the same signs carries no invariant. Every
other orbit carries exactly one. The labelling loop is checked afterwards, so
its termination and visiting order do not enter the proofs.
-/

namespace Canon.QuarticCheck

open Lean.Grind
open Matching

variable {n : Nat}

section TableSet

variable {α : Type} {m : Nat}

@[inline] def Table.set (t : Vector α m) (i : Fin m) (a : α) : Vector α m := t.set i.val a i.isLt

theorem Table.get_set (t : Vector α m) (i j : Fin m) (a : α) :
    (Table.set t i a) j = if j = i then a else t j := by
  by_cases h : j = i
  · subst h
    simp [Table.set, Table.get]
  · have : i.val ≠ j.val := fun e => h (Fin.ext e.symm)
    simp [Table.set, Table.get, h, Vector.getElem_set_ne, this]

end TableSet

/-! ## Tables of the action -/

/-- An image and an exponent stored in one word. -/
@[inline] def pack (u : Nat) (a : Fin 3) : Nat := 4 * u + a.val

theorem pack_div (u : Nat) (a : Fin 3) : pack u a / 4 = u := by
  have := a.isLt
  rw [pack]
  omega

theorem pack_mod (u : Nat) (a : Fin 3) : pack u a % 4 = a.val := by
  have := a.isLt
  rw [pack]
  omega

/-- Binary digits marking the vertices with an odd permutation of splits. -/
def oddBits (g : Move n) : Nat :=
  (List.finRange n).foldl (fun a v => if g.odd v then a ^^^ 2 ^ v.val else a) 0

/-- Change the digits set in `k` and add `t` to the exponent. -/
@[inline] def bump (k t a : Nat) : Nat := 4 * ((a / 4) ^^^ k) + (a % 4 + t) % 3

theorem bump_pack (k : Nat) (t : Fin 3) (u : Nat) (a : Fin 3) :
    bump k t.val (pack u a) = pack (u ^^^ k) (a + t) := by
  rw [bump, pack_div, pack_mod, pack, Fin.val_add]

/-- Double the table once for every vertex. -/
def build (g : Move n) : (m : Nat) → m ≤ n → Vector Nat (2 ^ m)
  | 0, _ => tab fun _ => pack (oddBits g) (lsum (List.finRange n) fun v => g.turn v 0)
  | m + 1, h =>
    let q := build g m (Nat.le_of_succ_le h)
    let v := g.inv.on ⟨m, h⟩
    let t := (g.turn v 0).val
    let k := 2 ^ v.val
    (q ++ q.map (bump k t)).cast (by omega)

/-- Images and exponents for every choice of signs. -/
def table (g : Move n) : Vector Nat (2 ^ n) := build g n (Nat.le_refl n)

theorem oddBits_testBit (g : Move n) (v : Fin n) : (oddBits g).testBit v = g.odd v := by
  have key (l : List (Fin n)) (nd : l.Nodup) (a : Nat) :
      (l.foldl (fun a v => if g.odd v then a ^^^ 2 ^ v.val else a) a).testBit v =
        (a.testBit v ^^ (decide (v ∈ l) && g.odd v)) := by
    induction l generalizing a with
    | nil => simp
    | cons u l ih =>
      rw [List.nodup_cons] at nd
      rw [List.foldl_cons, ih nd.2]
      by_cases h : v = u
      · subst h
        by_cases o : g.odd v <;> simp [o, nd.1, Nat.testBit_two_pow_self]
      · have : u.val ≠ v.val := fun e => h (Fin.ext e.symm)
        by_cases o : g.odd u <;> simp [o, h, Nat.testBit_two_pow_of_ne this]
  rw [oddBits, key _ (List.nodup_finRange n)]
  simp

theorem oddBits_lt (g : Move n) : oddBits g < 2 ^ n := by
  have key (l : List (Fin n)) (a : Nat) (ha : a < 2 ^ n) :
      l.foldl (fun a v => if g.odd v then a ^^^ 2 ^ v.val else a) a < 2 ^ n := by
    induction l generalizing a with
    | nil => exact ha
    | cons u l ih =>
      rw [List.foldl_cons]
      apply ih
      split
      · exact Nat.xor_lt_two_pow ha (Nat.pow_lt_pow_right (by decide) u.isLt)
      · exact ha
  exact key _ 0 (Nat.two_pow_pos n)

private theorem testBit_high {m e : Nat} (he : e < 2 ^ m) (j : Nat) :
    (2 ^ m + e).testBit j = (e.testBit j ^^ decide (j = m)) := by
  rcases Nat.lt_trichotomy j m with h | h | h
  · rw [Nat.testBit_two_pow_add_gt h, _root_.decide_eq_false (by omega), Bool.xor_false]
  · subst h
    rw [Nat.testBit_two_pow_add_eq, _root_.decide_eq_true rfl, Bool.xor_true]
  · have : 2 ^ m + e < 2 ^ j := by
      have := Nat.pow_le_pow_right (n := 2) (by decide) h
      rw [Nat.pow_succ] at this
      omega
    rw [Nat.testBit_lt_two_pow this, Nat.testBit_lt_two_pow (by omega),
      _root_.decide_eq_false (by omega), Bool.xor_false]

theorem build_spec (g : Move n) (m : Nat) (hm : m ≤ n) (e : Fin (2 ^ m)) :
    ∃ u, build g m hm e = pack u (g.shift e.val) ∧ u < 2 ^ n ∧ g.Pulls e.val u := by
  induction m with
  | zero =>
    have e0 : e.val = 0 := by simp
    rw [e0]
    refine ⟨oddBits g, ?_, oddBits_lt g, fun v => ?_⟩
    · simp only [build, tab_apply, Move.shift, Nat.zero_testBit, signed, Bool.false_eq_true,
        ite_false]
    · rw [oddBits_testBit, Nat.zero_testBit, Bool.false_xor]
  | succ m ih =>
    by_cases low : e.val < 2 ^ m
    · obtain ⟨u, h⟩ := ih (Nat.le_of_succ_le hm) ⟨e.val, low⟩
      refine ⟨u, ?_, h.2⟩
      rw [← h.1]
      simp only [build, Table.get, Vector.getElem_cast]
      exact Vector.getElem_append_left low
    · have lt : e.val - 2 ^ m < 2 ^ m := by
        have := e.isLt
        have := Nat.pow_succ (n := 2) (m := m)
        omega
      let e0 : Fin (2 ^ m) := ⟨e.val - 2 ^ m, lt⟩
      obtain ⟨a, h0, h1, h2⟩ := ih (Nat.le_of_succ_le hm) e0
      let u := g.inv.on ⟨m, hm⟩
      have hu (v : Fin n) : (g.on v).val = m ↔ v = u := by
        constructor
        · intro h
          have : g.on v = ⟨m, hm⟩ := Fin.ext h
          rw [← g.on_inv_on v, this]
        · rintro rfl
          simp only [u, Move.on_on_inv]
      have split : e.val = 2 ^ m + e0.val := by simp only [e0]; omega
      have value : build g (m + 1) hm e = pack (a ^^^ 2 ^ u.val) (g.shift e0.val + g.turn u 0) := by
        rw [← bump_pack, ← h0]
        simp only [build, Table.get, Vector.getElem_cast]
        rw [Vector.getElem_append_right _ (Nat.le_of_not_lt low), Vector.getElem_map]
      refine ⟨a ^^^ 2 ^ u.val, ?_, Nat.xor_lt_two_pow h1 (Nat.pow_lt_pow_right (by decide) u.isLt),
        fun v => ?_⟩
      · rw [value, split, Move.shift, Move.shift]
        have : (lsum (List.finRange n) fun v =>
            signed ((2 ^ m + e0.val).testBit (g.on v)) (g.turn v 0)) =
            (lsum (List.finRange n) fun v => signed (e0.val.testBit (g.on v)) (g.turn v 0)) +
              lsum (List.finRange n) fun v => if v = u then g.turn u 0 else 0 := by
          rw [← lsum_add]
          refine lsum_congr fun v _ => ?_
          rw [testBit_high lt]
          by_cases h : v = u
          · have hv : (g.on v).val = m := (hu v).mpr h
            rw [_root_.decide_eq_true hv, hv, Nat.testBit_lt_two_pow lt, ite_eq_left h, h]
            simp only [Bool.false_xor, signed, ite_true, Bool.false_eq_true, ite_false]
            generalize g.turn u 0 = a
            revert a
            decide
          · rw [_root_.decide_eq_false (fun e => h ((hu v).mp e)), ite_eq_right h, Bool.xor_false]
            grind
        rw [this, lsum_single (List.nodup_finRange n) (List.mem_finRange u)
          fun v _ h => ite_eq_right h, ite_eq_left rfl]
      · rw [Nat.testBit_xor, h2 v, split, testBit_high lt]
        by_cases h : v = u
        · rw [_root_.decide_eq_true ((hu v).mpr h), h, Nat.testBit_two_pow_self]
          cases e0.val.testBit (g.on u) <;> cases g.odd u <;> rfl
        · have : u.val ≠ v.val := fun e => h (Fin.ext e.symm)
          rw [_root_.decide_eq_false (fun e => h ((hu v).mp e)), Nat.testBit_two_pow_of_ne this,
            Bool.xor_false, Bool.xor_false]

/-! ## Labelling -/

section Labelling

variable {N : Nat}

/-- A label `3 * r + t` says that the signs are reached from the root `r` with
exponent `t`. The label `3 * N` means not yet reached. -/
structure Labels (N : Nat) where
  lab : Vector Nat N
  dead : Vector Bool N

@[inline] def deadAt (L : Labels N) (r : Nat) : Bool := if h : r < N then L.dead ⟨r, h⟩ else false

/-- Follow one arrow out of signs with root `r` and exponent `t`. -/
@[inline] def relax (r t : Nat) (q : List (Fin N) × Labels N) (a : Nat) :
    List (Fin N) × Labels N :=
  let u := a / 4
  if h : u < N then
    let want := 3 * r + (t + a % 4) % 3
    match q with
    | (stack, ⟨lab, dead⟩) =>
      let l := lab ⟨u, h⟩
      if l = want then (stack, ⟨lab, dead⟩)
      else if l < 3 * N then
        if l / 3 = r then
          (stack, ⟨lab, if h : r < N then Table.set dead ⟨r, h⟩ true else dead⟩)
        else (stack, ⟨lab, dead⟩)
      else (⟨u, h⟩ :: stack, ⟨Table.set lab ⟨u, h⟩ want, dead⟩)
  else q

def explore (Ts : List (Vector Nat N)) : Nat → List (Fin N) → Labels N → Labels N
  | 0, _, L => L
  | _, [], L => L
  | fuel + 1, e :: stack, L =>
    let l := L.lab e
    if l < 3 * N then
      let r := l / 3
      let t := l % 3
      let q := Ts.foldl (fun q T => relax r t q (T e)) (stack, L)
      explore Ts fuel q.1 q.2
    else L

def start (r : Fin N) (L : Labels N) : Labels N :=
  match L with
  | ⟨lab, dead⟩ => ⟨Table.set lab r (3 * r.val), dead⟩

def label (Ts : List (Vector Nat N)) : Labels N :=
  Fin.foldl N (fun L r => if L.lab r < 3 * N then L else explore Ts N [r] (start r L))
    ⟨tab fun _ => 3 * N, tab fun _ => false⟩

/-- Every arrow respects the labels, except inside the orbits marked dead. -/
def consistent (Ts : List (Vector Nat N)) (L : Labels N) : Bool :=
  (allFin N fun e =>
    let r := L.lab e / 3
    if h : r < N then L.lab ⟨r, h⟩ == 3 * r else false) &&
    Ts.all fun T => allFin N fun e =>
      let l := L.lab e
      let r := l / 3
      let a := T e
      let u := a / 4
      if h : u < N then
        let l' := L.lab ⟨u, h⟩
        l' == 3 * r + (l % 3 + a % 4) % 3 || (l' / 3 == r && deadAt L r)
      else false

@[inline] def alive (L : Labels N) (r : Fin N) : Bool := L.lab r == 3 * r.val && !L.dead r

def countFin (N : Nat) (p : Fin N → Bool) : Nat := Fin.foldl N (fun k i => if p i then k + 1 else k) 0

theorem countFin_eq (p : Fin N → Bool) : countFin N p = ((List.finRange N).filter p).length := by
  have key (l : List (Fin N)) (k : Nat) :
      l.foldl (fun k i => if p i then k + 1 else k) k = k + (l.filter p).length := by
    induction l generalizing k with
    | nil => rfl
    | cons i l ih =>
      rw [List.foldl_cons, ih, List.filter_cons]
      split <;> simp <;> omega
  rw [countFin, Fin.foldl_eq_finRange_foldl, key, Nat.zero_add]

variable {F : Type} [Field F] {w : F}

/-- The power of the cube root of unity with exponent `t` modulo three. -/
def pow3 (w : F) (t : Nat) : F := rot w (Fin.ofNat 3 t)

theorem pow3_mod (t : Nat) : pow3 w (t % 3) = pow3 w t := by
  rw [pow3, pow3]
  exact congrArg _ (Fin.ext (by simp only [Fin.val_ofNat]; omega))

/-- What the labels say about every invariant coefficient vector. -/
structure Sound (w : F) (c : Nat → F) (L : Labels N) : Prop where
  seen : ∀ e : Fin N, L.lab e < 3 * N → c e.val = c (L.lab e / 3) * pow3 w (L.lab e)
  dead : ∀ r : Fin N, L.dead r = true → c r.val = 0

variable (hw : Root w)
include hw

theorem pow3_add (s t : Nat) : pow3 w (s + t) = pow3 w s * pow3 w t := by
  rw [pow3, pow3, pow3, ← rot_add hw]
  exact congrArg _ (Fin.ext (by simp only [Fin.val_ofNat, Fin.val_add]; omega))

private theorem relax_sound {c : Nat → F} {r t a : Nat} {x : F} (hx : x = c r * pow3 w t)
    (ha : c (a / 4) = x * pow3 w (a % 4)) {q : List (Fin N) × Labels N} (hs : Sound w c q.2) :
    Sound w c (relax r t q a).2 := by
  obtain ⟨stack, ⟨lab, dead⟩⟩ := q
  have value : c (a / 4) = c r * pow3 w (t + a % 4) := by
    rw [ha, hx, pow3_add hw]
    grind
  rw [relax]
  dsimp only
  split
  · rename_i hu
    split
    · exact hs
    · rename_i ne
      split
      · rename_i old
        split
        · rename_i same
          refine ⟨hs.seen, fun s h => ?_⟩
          dsimp only at h
          split at h
          · rename_i hr
            rw [Table.get_set] at h
            split at h
            · rename_i e
              subst e
              have other := hs.seen ⟨a / 4, hu⟩ old
              dsimp only at other
              rw [same, value] at other
              have clash : pow3 w (t + a % 4) ≠ pow3 w (lab ⟨a / 4, hu⟩) := fun h => by
                have := congrArg Fin.val (rot_inj hw h)
                simp only [Fin.val_ofNat] at this
                omega
              have zero : c r * (pow3 w (t + a % 4) + -pow3 w (lab ⟨a / 4, hu⟩)) = 0 := by grind
              rcases Field.of_mul_eq_zero zero with h | h
              · exact h
              · exact absurd (by grind) clash
            · exact hs.dead s h
          · exact hs.dead s h
        · exact hs
      · refine ⟨fun s h => ?_, hs.dead⟩
        dsimp only at h ⊢
        rw [Table.get_set] at h ⊢
        split
        · rename_i e
          subst e
          dsimp only
          rw [value, show (3 * r + (t + a % 4) % 3) / 3 = r by omega, ← pow3_mod (w := w) (3 * r + _),
            show (3 * r + (t + a % 4) % 3) % 3 = (t + a % 4) % 3 by omega, pow3_mod]
        · rename_i e
          rw [ite_eq_right e] at h
          exact hs.seen s h
  · exact hs

private theorem explore_sound {c : Nat → F} {Ts : List (Vector Nat N)}
    (hT : ∀ T ∈ Ts, ∀ e : Fin N, c (T e / 4) = c e.val * pow3 w (T e % 4)) (fuel : Nat) :
    ∀ (stack : List (Fin N)) (L : Labels N), Sound w c L → Sound w c (explore Ts fuel stack L) := by
  induction fuel with
  | zero => intro _ _ h; exact h
  | succ fuel ih =>
    intro stack L hL
    cases stack with
    | nil => exact hL
    | cons e stack =>
      rw [explore]
      dsimp only
      split
      · rename_i h
        have hx := hL.seen e h
        rw [← pow3_mod] at hx
        apply ih
        have key : ∀ (l : List (Vector Nat N)), (∀ T ∈ l, T ∈ Ts) →
            ∀ q : List (Fin N) × Labels N, Sound w c q.2 →
            Sound w c (l.foldl (fun q T => relax (L.lab e / 3) (L.lab e % 3) q (T e)) q).2 := by
          intro l
          induction l with
          | nil => intro _ q h; exact h
          | cons T l ihl =>
            intro sub q h
            exact ihl (fun T h => sub T (List.mem_cons_of_mem _ h)) _
              (relax_sound hw hx (hT T (sub T List.mem_cons_self) e) h)
        exact key Ts (fun _ h => h) (stack, L) hL
      · exact hL

theorem label_sound {c : Nat → F} {Ts : List (Vector Nat N)}
    (hT : ∀ T ∈ Ts, ∀ e : Fin N, c (T e / 4) = c e.val * pow3 w (T e % 4)) :
    Sound w c (label Ts) := by
  rw [label, Fin.foldl_eq_finRange_foldl]
  have key (l : List (Fin N)) (L : Labels N) (hL : Sound w c L) :
      Sound w c (l.foldl
        (fun L r => if L.lab r < 3 * N then L else explore Ts N [r] (start r L)) L) := by
    induction l generalizing L with
    | nil => exact hL
    | cons r l ih =>
      rw [List.foldl_cons]
      apply ih
      split
      · exact hL
      · obtain ⟨lab, dead⟩ := L
        refine explore_sound hw hT _ _ _ ⟨fun s hs => ?_, hL.dead⟩
        simp only [start, Table.get_set] at hs ⊢
        split
        · rename_i h
          rw [h, show 3 * r.val / 3 = r.val by omega, ← pow3_mod, show 3 * r.val % 3 = 0 by omega]
          simp only [pow3, rot, show Fin.ofNat 3 0 = 0 from rfl, ite_true]
          grind
        · rename_i h
          rw [ite_eq_right h] at hs
          exact hL.seen s hs
  refine key _ _ ⟨fun s hs => ?_, fun s hs => ?_⟩
  · simp only [tab_apply] at hs
    exact absurd hs (Nat.lt_irrefl _)
  · simp only [tab_apply] at hs
    cases hs

end Labelling

/-! ## The dimension -/

/-- Number of consistent orbits, when the labelling passes its check. -/
def dimension {M : Matching n} (S : List (Aut M)) : Option Nat :=
  let Ts := S.map fun g => table g.val
  let L := label Ts
  if consistent Ts L then some (countFin (2 ^ n) (alive L)) else none

theorem dimension_eis {F : Type} [Field F] {w : F} (hw : Root w) {M : Matching n}
    {S : List (Aut M)} (gen : ∀ g : Aut M, Gen S g) {d : Nat} (h : dimension S = some d) :
    HasDim (Curvature (F := F) M) d := by
  let Ts := S.map fun g => table g.val
  let L := label Ts
  obtain ⟨ok, rfl⟩ : consistent Ts L = true ∧ countFin (2 ^ n) (alive L) = d := by
    rw [dimension] at h
    dsimp only at h
    split at h
    · rename_i ok; exact ⟨ok, Option.some.inj h⟩
    · cases h
  rw [consistent, Bool.and_eq_true, allFin_iff, List.all_eq_true] at ok
  have base (e : Fin (2 ^ n)) : ∃ r : Fin (2 ^ n), r.val = L.lab e / 3 ∧ L.lab r = 3 * r.val := by
    have := ok.1 e
    dsimp only at this
    split at this
    · rename_i h
      exact ⟨⟨_, h⟩, rfl, by simpa using this⟩
    · cases this
  let root (e : Fin (2 ^ n)) : Fin (2 ^ n) := Classical.choose (base e)
  have root_val (e : Fin (2 ^ n)) : (root e).val = L.lab e / 3 := (Classical.choose_spec (base e)).1
  have root_lab (e : Fin (2 ^ n)) : L.lab (root e) = 3 * (root e).val :=
    (Classical.choose_spec (base e)).2
  have seen (e : Fin (2 ^ n)) : L.lab e < 3 * 2 ^ n := by
    have := (root e).isLt
    rw [root_val] at this
    omega
  -- Read the table of a generator.
  have spec (g : Move n) (e : Fin (2 ^ n)) : ∃ u : Fin (2 ^ n), table g e / 4 = u.val ∧
      Fin.ofNat 3 (table g e % 4) = g.shift e.val ∧ g.Pulls e.val u.val := by
    obtain ⟨u, h, lt, pull⟩ := build_spec g n (Nat.le_refl n) e
    rw [show table g e = _ from h]
    refine ⟨⟨u, lt⟩, pack_div _ _, ?_, pull⟩
    rw [pack_mod]
    exact Fin.ext (Nat.mod_eq_of_lt (g.shift e.val).isLt)
  let img (g : Move n) (e : Fin (2 ^ n)) : Fin (2 ^ n) := Classical.choose (spec g e)
  have img_val (g : Move n) (e : Fin (2 ^ n)) : table g e / 4 = (img g e).val :=
    (Classical.choose_spec (spec g e)).1
  have img_rot (g : Move n) (e : Fin (2 ^ n)) : pow3 w (table g e % 4) = rot w (g.shift e.val) := by
    rw [pow3, (Classical.choose_spec (spec g e)).2.1]
  have img_pull (g : Move n) (e : Fin (2 ^ n)) : g.Pulls e.val (img g e).val :=
    (Classical.choose_spec (spec g e)).2.2
  have arrow (g : Aut M) (hg : g ∈ S) (e : Fin (2 ^ n)) : root (img g.val e) = root e ∧
      (pow3 w (L.lab (img g.val e)) = pow3 w (L.lab e) * rot w (g.val.shift e.val) ∨
        L.dead (root e) = true) := by
    have := allFin_iff.mp (ok.2 (table g.val) (List.mem_map.mpr ⟨g, hg, rfl⟩)) e
    dsimp only at this
    split at this
    · rename_i h
      have at' : (⟨table g.val e / 4, h⟩ : Fin (2 ^ n)) = img g.val e := Fin.ext (img_val g.val e)
      rw [at', Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at this
      constructor
      · apply Fin.ext
        rw [root_val, root_val]
        omega
      · rcases this with h | h
        · left
          rw [h, ← img_rot, ← pow3_add hw, ← pow3_mod,
            show (3 * (L.lab e / 3) + (L.lab e % 3 + table g.val e % 4) % 3) % 3 =
              (L.lab e + table g.val e % 4) % 3 by omega, pow3_mod]
        · right
          have dead := h.2
          rw [deadAt] at dead
          split at dead
          · rename_i hr
            rwa [show (⟨L.lab e / 3, hr⟩ : Fin (2 ^ n)) = root e from Fin.ext (root_val e).symm] at dead
          · cases dead
    · cases this
  -- Invariance on the generators is a condition on coefficients.
  have invariant (c : Nat → F) : (∀ g : Aut M, ∀ x, synth w n c (g.val.carry x) = synth w n c x) ↔
      ∀ g ∈ S, ∀ e : Fin (2 ^ n), c (img g.val e).val = c e.val * rot w (g.val.shift e.val) := by
    constructor
    · intro h g _
      exact (synth_invariant hw g.val (img_pull g.val) c).mp (h g)
    · intro h g
      exact symm_of_gen (S := S) (fun g hg =>
        (synth_invariant hw g.val (img_pull g.val) c).mpr (h g hg)) (gen g)
  -- One basis vector for every live root.
  let coeff (r : Fin (2 ^ n)) (e : Nat) : F := if h : e < 2 ^ n then
    if root ⟨e, h⟩ = r then pow3 w (L.lab ⟨e, h⟩) else 0 else 0
  have coeff_val (r e : Fin (2 ^ n)) :
      coeff r e.val = if root e = r then pow3 w (L.lab e) else 0 := by
    simp only [coeff, dite_eq_left e.isLt]
  have live (r : Fin (2 ^ n)) : r ∈ (List.finRange (2 ^ n)).filter (alive L) ↔
      L.lab r = 3 * r.val ∧ L.dead r = false := by
    simp [alive]
  have root_live {r : Fin (2 ^ n)} (h : L.lab r = 3 * r.val) : root r = r :=
    Fin.ext (by rw [root_val, h]; omega)
  have nd : ((List.finRange (2 ^ n)).filter (alive L)).Nodup := (List.nodup_finRange _).filter _
  have combine (a : Fin (2 ^ n) → F) (l : List (Fin (2 ^ n))) (x : Fin n → Fin 3) :
      (lsum l fun r => a r * synth w n (coeff r) x) =
        synth w n (fun e => lsum l fun r => a r * coeff r e) x := by
    simp only [synth, ← lsum_mul]
    rw [lsum_comm]
    refine lsum_congr fun e _ => ?_
    rw [show (lsum l fun r => a r * coeff r e) * rot w (phase n e x) =
      rot w (phase n e x) * lsum l fun r => a r * coeff r e by grind, ← lsum_mul]
    exact lsum_congr fun r _ => by grind
  rw [countFin_eq]
  refine HasDim.of_list nd (fun r => synth w n (coeff r)) (fun r hr => ?_) (fun f hf => ?_)
    fun a ha r hr => ?_
  · obtain ⟨_, alive⟩ := (live r).mp hr
    refine ⟨synth_bianchi hw n _, (invariant _).mpr fun g hg e => ?_⟩
    obtain ⟨h1, h2⟩ := arrow g hg e
    rw [coeff_val, coeff_val, h1]
    by_cases e1 : root e = r
    · rw [ite_eq_left e1, ite_eq_left e1]
      rcases h2 with h2 | h2
      · exact h2
      · rw [e1, alive] at h2; cases h2
    · rw [ite_eq_right e1, ite_eq_right e1]
      grind
  · obtain ⟨c, hc⟩ := synth_onto hw n hf.bianchi
    have solves := (invariant c).mp fun g x => by rw [← hc, ← hc, hf.symm]
    have sound : Sound w c L := label_sound hw fun T hT e => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hT
      rw [img_val, img_rot]
      exact solves g hg e
    refine ⟨fun r => c r.val, fun x => ?_⟩
    rw [combine, hc]
    refine lsum_congr fun e he => congrArg (· * rot w (phase n e x)) ?_
    let e' : Fin (2 ^ n) := ⟨e, List.mem_range.mp he⟩
    have value : c e'.val = c (root e').val * pow3 w (L.lab e') := by
      rw [root_val]
      exact sound.seen e' (seen e')
    by_cases hd : L.dead (root e') = true
    · have zero := sound.dead _ hd
      rw [show c e = 0 by
        change c e'.val = 0
        rw [value, zero]
        grind]
      symm
      refine lsum_eq_zero fun r hr => ?_
      have : root e' ≠ r := fun h => by
        have := ((live r).mp hr).2
        rw [← h, hd] at this
        cases this
      rw [show coeff r e = coeff r e'.val from rfl, coeff_val, ite_eq_right this]
      grind
    · have mem : root e' ∈ (List.finRange (2 ^ n)).filter (alive L) :=
        (live _).mpr ⟨root_lab e', by simpa using hd⟩
      change c e = lsum ((List.finRange (2 ^ n)).filter (alive L)) fun r => c r.val * coeff r e
      rw [lsum_single nd mem fun r _ hr => by
        rw [show coeff r e = coeff r e'.val from rfl, coeff_val, ite_eq_right (Ne.symm hr)]
        grind]
      rw [show coeff (root e') e = coeff (root e') e'.val from rfl, coeff_val, ite_eq_left rfl]
      exact value
  · have zero := synth_inj hw n (d := fun _ => 0) (fun x => by
      rw [← combine, ha x]
      symm
      exact lsum_eq_zero fun e _ => by grind) r.val r.isLt
    have hlab := ((live r).mp hr).1
    rw [lsum_single nd hr fun s _ hs => by
      rw [coeff_val, root_live hlab, ite_eq_right (Ne.symm hs)]; grind] at zero
    rw [coeff_val, ite_eq_left (root_live hlab), hlab, ← pow3_mod,
      show 3 * r.val % 3 = 0 by omega] at zero
    simp only [pow3, rot, show Fin.ofNat 3 0 = 0 from rfl, ite_true] at zero
    grind

/-- Accepted counts are the dimensions of the rational spaces of invariants. -/
theorem dimension_exact {M : Matching n} {S : List (Aut M)} (gen : ∀ g : Aut M, Gen S g) {d : Nat}
    (h : dimension S = some d) : HasDim (Curvature (F := Rat) M) d :=
  rational_dim (dimension_eis ⟨Eis.omega_spec, Eis.three_ne_zero⟩ gen h)

end Canon.QuarticCheck
