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

/-- Images and exponents for every choice of signs. -/
structure Action (N : Nat) where
  img : Vector (Fin N) N
  rot : Vector (Fin 3) N

/-- Binary digits marking the vertices with an odd permutation of splits. -/
def oddBits (g : Move n) : Nat :=
  (List.finRange n).foldl (fun a v => if g.odd v then a ^^^ 2 ^ v.val else a) 0

/-- Double the table once for every vertex. -/
def build (g : Move n) : (m : Nat) → m ≤ n →
    Vector (Fin (2 ^ n)) (2 ^ m) × Vector (Fin 3) (2 ^ m)
  | 0, _ => (tab fun _ => Fin.ofNat _ (oddBits g),
      tab fun _ => lsum (List.finRange n) fun v => g.turn v 0)
  | m + 1, h =>
    let q := build g m (Nat.le_of_succ_le h)
    let v := g.inv.on ⟨m, h⟩
    let t := g.turn v 0
    let k := 2 ^ v.val
    ((q.1 ++ q.1.map fun e : Fin (2 ^ n) => Fin.ofNat (2 ^ n) (e.val ^^^ k)).cast (by omega),
      (q.2 ++ q.2.map fun a => a + t).cast (by omega))

def table (g : Move n) : Action (2 ^ n) :=
  let q := build g n (Nat.le_refl n)
  ⟨q.1, q.2⟩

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
    g.Pulls e.val ((build g m hm).1 e).val ∧ (build g m hm).2 e = g.shift e.val := by
  induction m with
  | zero =>
    have e0 : e.val = 0 := by simp
    rw [e0]
    constructor
    · intro v
      simp only [build, tab_apply, Fin.val_ofNat, Nat.mod_eq_of_lt (oddBits_lt g),
        oddBits_testBit, Nat.zero_testBit, Bool.false_xor]
    · simp only [build, tab_apply, Move.shift, Nat.zero_testBit, signed, Bool.false_eq_true,
        ite_false]
  | succ m ih =>
    by_cases low : e.val < 2 ^ m
    · obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hm) ⟨e.val, low⟩
      have e1 : (build g (m + 1) hm).1 e = (build g m (Nat.le_of_succ_le hm)).1 ⟨e.val, low⟩ := by
        simp only [build, Table.get, Vector.getElem_cast]
        exact Vector.getElem_append_left low
      have e2 : (build g (m + 1) hm).2 e = (build g m (Nat.le_of_succ_le hm)).2 ⟨e.val, low⟩ := by
        simp only [build, Table.get, Vector.getElem_cast]
        exact Vector.getElem_append_left low
      rw [e1, e2]
      exact ⟨h1, h2⟩
    · have lt : e.val - 2 ^ m < 2 ^ m := by
        have := e.isLt
        have := Nat.pow_succ (n := 2) (m := m)
        omega
      let e0 : Fin (2 ^ m) := ⟨e.val - 2 ^ m, lt⟩
      obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hm) e0
      let u := g.inv.on ⟨m, hm⟩
      have hu (v : Fin n) : (g.on v).val = m ↔ v = u := by
        constructor
        · intro h
          have : g.on v = ⟨m, hm⟩ := Fin.ext h
          rw [← g.on_inv_on v, this]
        · rintro rfl
          simp only [u, Move.on_on_inv]
      have split : e.val = 2 ^ m + e0.val := by simp only [e0]; omega
      have e1 : (build g (m + 1) hm).1 e =
          Fin.ofNat _ (((build g m (Nat.le_of_succ_le hm)).1 e0).val ^^^ 2 ^ u.val) := by
        simp only [build, Table.get, Vector.getElem_cast]
        rw [Vector.getElem_append_right _ (Nat.le_of_not_lt low), Vector.getElem_map]
      have e2 : (build g (m + 1) hm).2 e =
          (build g m (Nat.le_of_succ_le hm)).2 e0 + g.turn u 0 := by
        simp only [build, Table.get, Vector.getElem_cast]
        rw [Vector.getElem_append_right _ (Nat.le_of_not_lt low), Vector.getElem_map]
      constructor
      · intro v
        have bound := Nat.xor_lt_two_pow ((build g m (Nat.le_of_succ_le hm)).1 e0).isLt
          (Nat.pow_lt_pow_right (a := 2) (by decide) u.isLt)
        rw [e1, Fin.val_ofNat, Nat.mod_eq_of_lt bound, Nat.testBit_xor, h1 v, split,
          testBit_high lt]
        by_cases h : v = u
        · rw [_root_.decide_eq_true ((hu v).mpr h), h, Nat.testBit_two_pow_self]
          cases e0.val.testBit (g.on u) <;> cases g.odd u <;> rfl
        · have : u.val ≠ v.val := fun e => h (Fin.ext e.symm)
          rw [_root_.decide_eq_false (fun e => h ((hu v).mp e)), Nat.testBit_two_pow_of_ne this]
          simp only [Bool.xor_false]
          rfl
      · rw [e2, h2, split, Move.shift, Move.shift]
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

/-! ## Labelling -/

section Labelling

variable {N : Nat}

structure Labels (N : Nat) where
  root : Vector (Fin N) N
  turn : Vector (Fin 3) N
  seen : Vector Bool N
  dead : Vector Bool N

/-- Follow one generator out of `e`. -/
@[inline] def relax (e : Fin N) (q : List (Fin N) × Labels N) (T : Action N) :
    List (Fin N) × Labels N :=
  match q with
  | (stack, ⟨root, turn, seen, dead⟩) =>
    let u := T.img e
    let t := turn e + T.rot e
    let r := root e
    if seen u then
      if root u == r && turn u != t then (stack, ⟨root, turn, seen, Table.set dead r true⟩)
      else (stack, ⟨root, turn, seen, dead⟩)
    else (u :: stack, ⟨Table.set root u r, Table.set turn u t, Table.set seen u true, dead⟩)

def explore (Ts : List (Action N)) : Nat → List (Fin N) → Labels N → Labels N
  | 0, _, L => L
  | _, [], L => L
  | fuel + 1, e :: stack, L =>
    let q := Ts.foldl (relax e) (stack, L)
    explore Ts fuel q.1 q.2

def start (r : Fin N) (L : Labels N) : Labels N :=
  match L with
  | ⟨root, turn, seen, dead⟩ =>
    ⟨Table.set root r r, Table.set turn r 0, Table.set seen r true, dead⟩

def label (Ts : List (Action N)) : Labels N :=
  Fin.foldl N (fun L r => if L.seen r then L else explore Ts N [r] (start r L))
    ⟨tab id, tab fun _ => 0, tab fun _ => false, tab fun _ => false⟩

/-- Every arrow respects the labels, except inside the orbits marked dead. -/
def consistent (Ts : List (Action N)) (L : Labels N) : Bool :=
  (allFin N fun e => let r := L.root e; L.seen e && L.root r == r && L.turn r == 0) &&
    Ts.all fun T => allFin N fun e =>
      let u := T.img e
      let r := L.root e
      L.root u == r && (L.turn u == L.turn e + T.rot e || L.dead r)

@[inline] def alive (L : Labels N) (r : Fin N) : Bool := L.root r == r && !L.dead r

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

/-- What the labels say about every invariant coefficient vector. -/
structure Sound (w : F) (c : Fin N → F) (L : Labels N) : Prop where
  seen : ∀ e, L.seen e = true → c e = c (L.root e) * rot w (L.turn e)
  dead : ∀ r, L.dead r = true → c r = 0

variable (hw : Root w)
include hw

private theorem relax_sound {c : Fin N → F} {T : Action N}
    (hT : ∀ e, c (T.img e) = c e * rot w (T.rot e)) {e : Fin N}
    {q : List (Fin N) × Labels N} (hs : Sound w c q.2) (he : q.2.seen e = true)
    (hq : ∀ s ∈ q.1, q.2.seen s = true) :
    Sound w c (relax e q T).2 ∧ (relax e q T).2.seen e = true ∧
      ∀ s ∈ (relax e q T).1, (relax e q T).2.seen s = true := by
  obtain ⟨stack, ⟨root, turn, seen, dead⟩⟩ := q
  have value : c (T.img e) = c (root e) * rot w (turn e + T.rot e) := by
    rw [hT, hs.seen e he, rot_add hw]
    grind
  simp only [relax]
  split
  · rename_i hu
    split
    · rename_i clash
      rw [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at clash
      refine ⟨⟨hs.seen, fun r hr => ?_⟩, he, hq⟩
      simp only [Table.get_set] at hr
      split at hr
      · rename_i h
        subst h
        have other := hs.seen _ hu
        simp only [clash.1] at other
        rw [value] at other
        have ne : rot w (turn (T.img e)) ≠ rot w (turn e + T.rot e) :=
          fun h => clash.2 (rot_inj hw h)
        have zero : c (root e) * (rot w (turn e + T.rot e) + -rot w (turn (T.img e))) = 0 := by grind
        rcases Field.of_mul_eq_zero zero with h | h
        · exact h
        · exact absurd (by grind) ne
      · exact hs.dead r hr
    · exact ⟨hs, he, hq⟩
  · rename_i hu
    have grow (s : Fin N) (h : seen s = true) :
        (Table.set seen (T.img e) true) s = true := by
      rw [Table.get_set]
      split
      · rfl
      · exact h
    refine ⟨⟨fun s h => ?_, hs.dead⟩, grow e he, fun s h => ?_⟩
    · simp only [Table.get_set] at h ⊢
      split
      · rename_i hsu
        rw [hsu]
        exact value
      · rename_i hsu
        rw [ite_eq_right hsu] at h
        exact hs.seen s h
    · rcases List.mem_cons.mp h with rfl | h
      · rw [Table.get_set, ite_eq_left rfl]
      · exact grow s (hq s h)

private theorem explore_sound {c : Fin N → F} {Ts : List (Action N)}
    (hT : ∀ T ∈ Ts, ∀ e, c (T.img e) = c e * rot w (T.rot e)) (fuel : Nat) :
    ∀ (stack : List (Fin N)) (L : Labels N), Sound w c L → (∀ s ∈ stack, L.seen s = true) →
      Sound w c (explore Ts fuel stack L) := by
  induction fuel with
  | zero => intro _ _ h _; exact h
  | succ fuel ih =>
    intro stack L hL hs
    cases stack with
    | nil => exact hL
    | cons e stack =>
      have key : ∀ (l : List (Action N)), (∀ T ∈ l, T ∈ Ts) →
          ∀ q : List (Fin N) × Labels N, Sound w c q.2 → q.2.seen e = true →
            (∀ s ∈ q.1, q.2.seen s = true) →
          Sound w c (l.foldl (relax e) q).2 ∧
            ∀ s ∈ (l.foldl (relax e) q).1, (l.foldl (relax e) q).2.seen s = true := by
        intro l
        induction l with
        | nil => intro _ q h1 _ h3; exact ⟨h1, h3⟩
        | cons T l ihl =>
          intro sub q h1 h2 h3
          obtain ⟨r1, r2, r3⟩ := relax_sound hw (hT T (sub T List.mem_cons_self)) h1 h2 h3
          exact ihl (fun T h => sub T (List.mem_cons_of_mem _ h)) _ r1 r2 r3
      obtain ⟨h1, h2⟩ := key Ts (fun _ h => h) (stack, L) hL (hs e List.mem_cons_self)
        fun s h => hs s (List.mem_cons_of_mem _ h)
      exact ih _ _ h1 h2

theorem label_sound {c : Fin N → F} {Ts : List (Action N)}
    (hT : ∀ T ∈ Ts, ∀ e, c (T.img e) = c e * rot w (T.rot e)) : Sound w c (label Ts) := by
  rw [label, Fin.foldl_eq_finRange_foldl]
  have key (l : List (Fin N)) (L : Labels N) (hL : Sound w c L) :
      Sound w c (l.foldl (fun L r => if L.seen r then L else explore Ts N [r] (start r L)) L) := by
    induction l generalizing L with
    | nil => exact hL
    | cons r l ih =>
      rw [List.foldl_cons]
      apply ih
      split
      · exact hL
      · obtain ⟨root, turn, seen, dead⟩ := L
        refine explore_sound hw hT _ _ _ ⟨fun s hs => ?_, hL.dead⟩ fun s hs => ?_
        · simp only [start, Table.get_set] at hs ⊢
          split
          · rename_i h
            rw [h]
            simp only [rot, ite_true]
            grind
          · rename_i h
            rw [ite_eq_right h] at hs
            exact hL.seen s hs
        · rw [List.mem_singleton] at hs
          simp only [start, Table.get_set, ite_eq_left hs]
  refine key _ _ ⟨fun s hs => ?_, fun s hs => ?_⟩ <;> simp only [tab_apply] at hs <;> cases hs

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
  have base (e : Fin (2 ^ n)) : (L.seen e = true ∧ L.root (L.root e) = L.root e) ∧
      L.turn (L.root e) = 0 := by
    simpa only [Bool.and_eq_true, beq_iff_eq] using ok.1 e
  have arrow (g : Aut M) (hg : g ∈ S) (e : Fin (2 ^ n)) :
      L.root ((table g.val).img e) = L.root e ∧
        (L.turn ((table g.val).img e) = L.turn e + (table g.val).rot e ∨
          L.dead (L.root e) = true) := by
    have := allFin_iff.mp (ok.2 (table g.val) (List.mem_map.mpr ⟨g, hg, rfl⟩)) e
    simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] using this
  have spec (g : Move n) (e : Fin (2 ^ n)) : g.Pulls e.val ((table g).img e).val ∧
      (table g).rot e = g.shift e.val := build_spec g n (Nat.le_refl n) e
  -- Invariance on the generators is a condition on coefficients.
  have invariant (c : Nat → F) : (∀ g : Aut M, ∀ x, synth w n c (g.val.carry x) = synth w n c x) ↔
      ∀ g ∈ S, ∀ e : Fin (2 ^ n), c ((table g.val).img e).val =
        c e.val * rot w ((table g.val).rot e) := by
    constructor
    · intro h g _ e
      rw [(spec g.val e).2]
      exact (synth_invariant hw g.val (fun e => (spec g.val e).1) c).mp (h g) e
    · intro h g
      refine symm_of_gen (S := S) (fun g hg => ?_) (gen g)
      refine (synth_invariant hw g.val (fun e => (spec g.val e).1) c).mpr fun e => ?_
      rw [← (spec g.val e).2]
      exact h g hg e
  -- One basis vector for every live root.
  let coeff (r : Fin (2 ^ n)) (e : Nat) : F := if h : e < 2 ^ n then
    if L.root ⟨e, h⟩ = r then rot w (L.turn ⟨e, h⟩) else 0 else 0
  have coeff_val (r e : Fin (2 ^ n)) :
      coeff r e.val = if L.root e = r then rot w (L.turn e) else 0 := by
    simp only [coeff, dite_eq_left e.isLt]
  have live (r : Fin (2 ^ n)) : r ∈ (List.finRange (2 ^ n)).filter (alive L) ↔
      L.root r = r ∧ L.dead r = false := by
    simp [alive]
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
    by_cases e1 : L.root e = r
    · rw [ite_eq_left e1, ite_eq_left e1]
      rcases h2 with h2 | h2
      · rw [h2, rot_add hw]
      · rw [e1, alive] at h2; cases h2
    · rw [ite_eq_right e1, ite_eq_right e1]
      grind
  · obtain ⟨c, hc⟩ := synth_onto hw n hf.bianchi
    have solves := (invariant c).mp fun g x => by rw [← hc, ← hc, hf.symm]
    have sound : Sound w (fun e : Fin (2 ^ n) => c e.val) L := label_sound hw fun T hT e => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hT
      exact solves g hg e
    refine ⟨fun r => c r.val, fun x => ?_⟩
    rw [combine, hc]
    refine lsum_congr fun e he => congrArg (· * rot w (phase n e x)) ?_
    let e' : Fin (2 ^ n) := ⟨e, List.mem_range.mp he⟩
    have value := sound.seen e' (base e').1.1
    by_cases hd : L.dead (L.root e') = true
    · have zero := sound.dead _ hd
      rw [show c e = 0 by
        change c e'.val = 0
        rw [show c e'.val = c (L.root e').val * rot w (L.turn e') from value,
          show c (L.root e').val = 0 from zero]
        grind]
      symm
      refine lsum_eq_zero fun r hr => ?_
      have : L.root e' ≠ r := fun h => by
        have := ((live r).mp hr).2
        rw [← h, hd] at this
        cases this
      rw [show coeff r e = coeff r e'.val from rfl, coeff_val, ite_eq_right this]
      grind
    · have mem : L.root e' ∈ (List.finRange (2 ^ n)).filter (alive L) :=
        (live _).mpr ⟨(base e').1.2, by simpa using hd⟩
      change c e = lsum ((List.finRange (2 ^ n)).filter (alive L)) fun r => c r.val * coeff r e
      rw [lsum_single nd mem fun r _ hr => by
        rw [show coeff r e = coeff r e'.val from rfl, coeff_val, ite_eq_right (Ne.symm hr)]
        grind]
      rw [show coeff (L.root e') e = coeff (L.root e') e'.val from rfl, coeff_val, ite_eq_left rfl]
      exact value
  · have zero := synth_inj hw n (d := fun _ => 0) (fun x => by
      rw [← combine, ha x]
      symm
      exact lsum_eq_zero fun e _ => by grind) r.val r.isLt
    obtain ⟨hroot, _⟩ := (live r).mp hr
    rw [lsum_single nd hr fun s _ hs => by
      rw [coeff_val, hroot, ite_eq_right (Ne.symm hs)]; grind] at zero
    rw [coeff_val, ite_eq_left hroot, show L.turn r = 0 by rw [← hroot]; exact (base r).2] at zero
    simp only [rot, ite_true] at zero
    grind

/-- Accepted counts are the dimensions of the rational spaces of invariants. -/
theorem dimension_exact {M : Matching n} {S : List (Aut M)} (gen : ∀ g : Aut M, Gen S g) {d : Nat}
    (h : dimension S = some d) : HasDim (Curvature (F := Rat) M) d :=
  rational_dim (dimension_eis ⟨Eis.omega_spec, Eis.three_ne_zero⟩ gen h)

end Canon.QuarticCheck
