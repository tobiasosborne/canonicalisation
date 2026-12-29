import Canon.QuarticCheck.Colour

/-!
# Exact symmetry groups from colours

Fix base slots one at a time until the colours separate all slots. Colours
bound every orbit from above. Explicit symmetries reaching a whole colour
class bound it from below. Together they give a generating set and the order.
The search for symmetries is unverified and each one found is checked.
-/

namespace Canon.QuarticCheck

open CycleSymmetry (Bij Size)
open Matching

variable {n : Nat}

/-! ## Small finite loops -/

@[inline] def allFin (m : Nat) (p : Fin m → Bool) : Bool := Nat.all m fun i h => p ⟨i, h⟩

theorem allFin_iff {m : Nat} {p : Fin m → Bool} : allFin m p = true ↔ ∀ i, p i = true := by
  rw [allFin, Nat.all_eq_finRange_all, List.all_eq_true]
  exact ⟨fun h i => h i (List.mem_finRange i), fun h i _ => h i⟩

/-- The first index passing a test. -/
@[inline] def findFin {m : Nat} (p : Fin m → Bool) : Option (Fin m) := go 0 m
where
  @[specialize] go (i : Nat) : Nat → Option (Fin m)
    | 0 => none
    | fuel + 1 => if h : i < m then if p ⟨i, h⟩ then some ⟨i, h⟩ else go (i + 1) fuel else none

/-! ## Generated symmetries -/

namespace Aut

variable {M : Matching n}

def one (M : Matching n) : Aut M := ⟨.one n, Maps.one M⟩
def mul (g h : Aut M) : Aut M := ⟨g.val.mul h.val, g.property.mul h.property⟩
def inv (g : Aut M) : Aut M := ⟨g.val.inv, g.property.inv⟩

@[ext] theorem ext {g h : Aut M} (e : ∀ s, g.val s = h.val s) : g = h := Subtype.ext (Move.ext e)

@[simp] theorem one_apply (s : Slot n) : (one M).val s = s := Move.one_apply s
@[simp] theorem mul_apply (g h : Aut M) (s : Slot n) : (g.mul h).val s = g.val (h.val s) :=
  Move.mul_apply ..
@[simp] theorem inv_apply_apply (g : Aut M) (s : Slot n) : g.inv.val (g.val s) = s :=
  Move.inv_apply_apply ..
@[simp] theorem apply_inv_apply (g : Aut M) (s : Slot n) : g.val (g.inv.val s) = s :=
  Move.apply_inv_apply ..

end Aut

/-- Finite products of the listed symmetries and their inverses. -/
inductive Gen {M : Matching n} (S : List (Aut M)) : Aut M → Prop
  | one : Gen S (Aut.one M)
  | step {g h : Aut M} : g ∈ S → Gen S h → Gen S (g.mul h)
  | back {g h : Aut M} : g ∈ S → Gen S h → Gen S (g.inv.mul h)

namespace Gen

variable {M : Matching n} {S T : List (Aut M)}

theorem mul {g h : Aut M} (hg : Gen S g) (hh : Gen S h) : Gen S (g.mul h) := by
  induction hg with
  | one => rwa [show (Aut.one M).mul h = h from Aut.ext fun s => by simp]
  | @step a b ha _ ih =>
    rw [show (a.mul b).mul h = a.mul (b.mul h) from Aut.ext fun s => by simp]
    exact .step ha ih
  | @back a b ha _ ih =>
    rw [show (a.inv.mul b).mul h = a.inv.mul (b.mul h) from Aut.ext fun s => by simp]
    exact .back ha ih

theorem mono (sub : ∀ g ∈ S, g ∈ T) {g : Aut M} (hg : Gen S g) : Gen T g := by
  induction hg with
  | one => exact .one
  | step h _ ih => exact .step (sub _ h) ih
  | back h _ ih => exact .back (sub _ h) ih

/-- Slots fixed by every generator are fixed by every product. -/
theorem fixes {b : Slot n} (fix : ∀ g ∈ S, g.val b = b) {g : Aut M} (hg : Gen S g) :
    g.val b = b := by
  induction hg with
  | one => simp
  | step h _ ih => rw [Aut.mul_apply, ih, fix _ h]
  | @back a _ h _ ih =>
    rw [Aut.mul_apply, ih]
    conv => lhs; rw [← fix a h]
    exact Aut.inv_apply_apply a b

end Gen

/-! ## One level of the chain -/

/-- Symmetries fixing the listed slots. -/
abbrev Fix (M : Matching n) (p : List (Slot n)) := { g : Aut M // ∀ b ∈ p, g.val b = b }

/-- `S` lies in and generates the pointwise stabiliser of `p`, of order `k`. -/
structure Good (M : Matching n) (p : List (Slot n)) (S : List (Aut M)) (k : Nat) : Prop where
  fix : ∀ g ∈ S, ∀ b ∈ p, g.val b = b
  gen : ∀ g : Aut M, (∀ b ∈ p, g.val b = b) → Gen S g
  size : Size (Fix M p) k

/-- Slots with the colour of `b`. -/
def cell (f : Vector UInt64 (4 * n)) (b : Slot n) : List (Slot n) :=
  (List.finRange (4 * n)).filter fun s => f s == f b

/-- The colours after marking `p`. -/
abbrev shade (M : Matching n) (p : List (Slot n)) : Vector UInt64 (4 * n) :=
  colour M (ends M) (strong (ends M)) p

/-- When all colours differ only the identity is left. -/
theorem Good.leaf {M : Matching n} {p : List (Slot n)}
    (inj : ∀ s t, shade M p s = shade M p t → s = t) : Good M p [] 1 := by
  have only (g : Aut M) (fix : ∀ b ∈ p, g.val b = b) : g = Aut.one M := Aut.ext fun s => by
    rw [Aut.one_apply]
    exact inj _ _ (colour_fixed g fix s)
  refine ⟨fun _ h => absurd h List.not_mem_nil, fun g fix => only g fix ▸ Gen.one, ?_⟩
  exact CycleSymmetry.Size.singleton ⟨Aut.one M, fun b _ => Aut.one_apply b⟩
    fun g => Subtype.ext (only g.val g.property).symm

/-- A colour class that is reached completely is an orbit. -/
theorem Good.step {M : Matching n} {p : List (Slot n)} {b : Slot n} {S T : List (Aut M)} {k : Nat}
    (deep : Good M (b :: p) S k) (sub : ∀ g ∈ S, g ∈ T) (fix : ∀ g ∈ T, ∀ b ∈ p, g.val b = b)
    (reach : ∀ w, shade M p w = shade M p b → ∃ u, Gen T u ∧ u.val b = w) :
    Good M p T ((cell (shade M p) b).length * k) := by
  have still {u : Aut M} (hu : Gen T u) (c : Slot n) (hc : c ∈ p) : u.val c = c :=
    hu.fixes fun g hg => fix g hg c hc
  have back {u g : Aut M} (hu : Gen T u) (hg : ∀ c ∈ p, g.val c = c) (e : u.val b = g.val b) :
      ∀ c ∈ b :: p, (u.inv.mul g).val c = c := by
    intro c hc
    rw [Aut.mul_apply]
    rcases List.mem_cons.mp hc with rfl | hc
    · rw [← e, Aut.inv_apply_apply]
    · rw [hg c hc]
      conv => lhs; rw [← still hu c hc]
      exact Aut.inv_apply_apply u c
  refine ⟨fix, fun g hg => ?_, ?_⟩
  · obtain ⟨u, hu, e⟩ := reach (g.val b) (colour_fixed g hg b)
    have := (deep.gen _ (back hu hg e)).mono sub
    rw [show g = u.mul (u.inv.mul g) from Aut.ext fun s => by simp]
    exact hu.mul this
  · let W := { w // shade M p w = shade M p b }
    have mem (w : Slot n) : w ∈ cell (shade M p) b ↔ shade M p w = shade M p b := by
      simp [cell]
    have cells : Size W (cell (shade M p) b).length :=
      Size.listed ((List.nodup_finRange _).filter _) mem
    let u (w : W) : Aut M := Classical.choose (reach w.val w.property)
    have gu (w : W) : Gen T (u w) := (Classical.choose_spec (reach w.val w.property)).1
    have eu (w : W) : (u w).val b = w.val := (Classical.choose_spec (reach w.val w.property)).2
    refine CycleSymmetry.Size.via ?_ (CycleSymmetry.Size.prod cells deep.size)
    let at' (g : Fix M p) : W := ⟨g.val.val b, colour_fixed g.val g.property b⟩
    exact
      { toFun g := (at' g, ⟨(u (at' g)).inv.mul g.val, back (gu _) g.property (eu _)⟩)
        inv q := ⟨(u q.1).mul q.2.val, fun c hc => by
          rw [Aut.mul_apply, q.2.property c (List.mem_cons_of_mem _ hc), still (gu _) c hc]⟩
        left g := Subtype.ext (Aut.ext fun s => by simp)
        right q := by
          obtain ⟨w, h⟩ := q
          have e : at' ⟨(u w).mul h.val, fun c hc => by
              rw [Aut.mul_apply, h.property c (List.mem_cons_of_mem _ hc),
                still (gu _) c hc]⟩ = w := by
            apply Subtype.ext
            change ((u w).mul h.val).val b = w.val
            rw [Aut.mul_apply, h.property b List.mem_cons_self, eu]
          refine Prod.ext e (Subtype.ext (Aut.ext fun s => ?_))
          change ((u (at' _)).inv.mul ((u w).mul h.val)).val s = h.val.val s
          rw [e]
          simp }

/-! ## Search -/

/-- Accept a proposed symmetry after checking every requirement. -/
def validate (M : Matching n) (push pull : Vector (Slot n) (4 * n)) : Option (Aut M) :=
  if h : allFin (4 * n) (fun s => pull (push s) == s && push (pull s) == s &&
      vertex (push s) == vertex (push (slot (vertex s) 0)) &&
      vertex (pull s) == vertex (pull (slot (vertex s) 0)) && M (push s) == push (M s)) then
    have h' (s : Slot n) : (((pull (push s) = s ∧ push (pull s) = s) ∧
        vertex (push s) = vertex (push (slot (vertex s) 0))) ∧
        vertex (pull s) = vertex (pull (slot (vertex s) 0))) ∧ M (push s) = push (M s) := by
      simpa only [Bool.and_eq_true, beq_iff_eq] using allFin_iff.mp h s
    some ⟨⟨push, pull, fun s => (h' s).1.1.1.1, fun s => (h' s).1.1.1.2, fun s => (h' s).1.1.2,
      fun s => (h' s).1.2⟩, fun s => (h' s).2⟩
  else none

/-- Mark slots with the recorded colours in turn and return the final colours. -/
def follow (M : Matching n) (t : Vector (Fin n) (4 * n)) (d : Vector UInt64 (4 * n)) :
    List UInt64 → List (Slot n) → Option (Vector UInt64 (4 * n))
  | [], q => some (colour M t d q)
  | x :: xs, q =>
    let f := colour M t d q
    match findFin fun s => f s == x with
    | some w => follow M t d xs (w :: q)
    | none => none

/-- Match equal colours in two complete colourings. -/
def pair (f g : Vector UInt64 (4 * n)) : Vector (Slot n) (4 * n) := tab fun s =>
  let x := f s
  (findFin fun u => g u == x).getD s

structure Found (M : Matching n) where
  gens : List (Aut M)
  order : Nat
  targets : List UInt64
  leaf : Vector UInt64 (4 * n)

/-- Follow the generators from a stack of slots, recording each slot reached. -/
def spread {M : Matching n} (S : List (Aut M)) :
    Nat → List (Slot n) → Vector Bool (4 * n) → Vector Bool (4 * n)
  | 0, _, r => r
  | _, [], r => r
  | fuel + 1, s :: stack, r =>
    let next := S.foldl (fun (q : List (Slot n) × Vector Bool (4 * n)) g =>
      let t := g.val s
      if q.2 t then q else (t :: q.1, q.2.set t.val true)) (stack, r)
    spread S fuel next.1 next.2

def reached {M : Matching n} (S : List (Aut M)) (b : Slot n) : Vector Bool (4 * n) :=
  spread S (4 * n) [b] ((tab fun _ => false).set b.val true)

/-- Add symmetries until the generators carry `b` to every slot in the list. -/
def grow (M : Matching n) (t : Vector (Fin n) (4 * n)) (d : Vector UInt64 (4 * n))
    (p : List (Slot n)) (b : Slot n) (targets : List UInt64) (leaf : Vector UInt64 (4 * n)) :
    List (Slot n) → List (Aut M) → Vector Bool (4 * n) →
      Option (List (Aut M) × Vector Bool (4 * n))
  | [], S, r => some (S, r)
  | w :: ws, S, r =>
    if r w then grow M t d p b targets leaf ws S r
    else
      match follow M t d targets (w :: p) with
      | none => none
      | some leaf' =>
        match validate M (pair leaf leaf') (pair leaf' leaf) with
        | none => none
        | some g => grow M t d p b targets leaf ws (g :: S) (reached (g :: S) b)

/-- A slot in a smallest colour class with at least two members. -/
def pick (f : Vector UInt64 (4 * n)) : Option (Slot n) :=
  (Fin.foldl (4 * n) (fun (best : Option (Slot n × Nat)) s =>
    let x := f s
    let k := Fin.foldl (4 * n) (fun k u => if f u == x then k + 1 else k) 0
    if k < 2 then best else
      match best with
      | some (_, m) => if k < m then some (s, k) else best
      | none => some (s, k)) none).map Prod.fst

def chain (M : Matching n) (t : Vector (Fin n) (4 * n)) (d : Vector UInt64 (4 * n)) :
    Nat → List (Slot n) → Option (Found M)
  | 0, _ => none
  | fuel + 1, p =>
    let f := colour M t d p
    match pick f with
    | none =>
      if allFin (4 * n) fun s => allFin (4 * n) fun u => f s != f u || s == u then
        some { gens := [], order := 1, targets := [], leaf := f }
      else none
    | some b =>
      match chain M t d fuel (b :: p) with
      | none => none
      | some deep =>
        let c := cell f b
        match grow M t d p b deep.targets deep.leaf c deep.gens (reached deep.gens b) with
        | none => none
        | some (S, _) =>
          let r := reached S b
          if (c.all fun w => r w) && (S.all fun g => p.all fun a => g.val a == a) then
            some { gens := S, order := c.length * deep.order, targets := f b :: deep.targets,
                   leaf := deep.leaf }
          else none

/-! ## Soundness -/

theorem spread_sound {M : Matching n} {S : List (Aut M)} {b : Slot n} (fuel : Nat) :
    ∀ (stack : List (Slot n)) (r : Vector Bool (4 * n)),
      (∀ s ∈ stack, ∃ u, Gen S u ∧ u.val b = s) →
      (∀ s, r s = true → ∃ u, Gen S u ∧ u.val b = s) →
      ∀ s, spread S fuel stack r s = true → ∃ u, Gen S u ∧ u.val b = s := by
  induction fuel with
  | zero => intro stack r _ hr; exact hr
  | succ fuel ih =>
    intro stack r hs hr
    cases stack with
    | nil => exact hr
    | cons s stack =>
      obtain ⟨u, hu, e⟩ := hs s List.mem_cons_self
      have key : ∀ (L : List (Aut M)), (∀ g ∈ L, g ∈ S) →
          ∀ q : List (Slot n) × Vector Bool (4 * n),
          (∀ s ∈ q.1, ∃ u, Gen S u ∧ u.val b = s) →
          (∀ s, q.2 s = true → ∃ u, Gen S u ∧ u.val b = s) →
          let next := L.foldl (fun (q : List (Slot n) × Vector Bool (4 * n)) g =>
            let t := g.val s
            if q.2 t then q else (t :: q.1, q.2.set t.val true)) q
          (∀ s ∈ next.1, ∃ u, Gen S u ∧ u.val b = s) ∧
            ∀ s, next.2 s = true → ∃ u, Gen S u ∧ u.val b = s := by
        intro L
        induction L with
        | nil => intro _ q h1 h2; exact ⟨h1, h2⟩
        | cons g L ihL =>
          intro sub q h1 h2
          have hL := ihL fun g hg => sub g (List.mem_cons_of_mem _ hg)
          simp only [List.foldl_cons]
          split
          · exact hL q h1 h2
          · have new : ∃ u, Gen S u ∧ u.val b = g.val s :=
              ⟨g.mul u, .step (sub g List.mem_cons_self) hu, by rw [Aut.mul_apply, e]⟩
            refine hL _ (fun x hx => ?_) fun x hx => ?_
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact new
              · exact h1 x hx
            · by_cases hxt : g.val s = x
              · exact hxt ▸ new
              · refine h2 x ?_
                rw [← hx]
                simp only [Table.get]
                exact (Vector.getElem_set_ne _ _ fun h => hxt (Fin.ext h)).symm
      obtain ⟨h1, h2⟩ := key S (fun _ h => h) (stack, r)
        (fun s h => hs s (List.mem_cons_of_mem _ h)) hr
      exact ih _ _ h1 h2

theorem reached_sound {M : Matching n} {S : List (Aut M)} {b w : Slot n}
    (h : reached S b w = true) : ∃ u, Gen S u ∧ u.val b = w := by
  have root : ∃ u, Gen S u ∧ u.val b = b := ⟨_, .one, Aut.one_apply b⟩
  refine spread_sound _ _ _ (fun s hs => ?_) (fun s hs => ?_) w h
  · rw [List.mem_singleton] at hs
    exact hs ▸ root
  · by_cases e : b = s
    · exact e ▸ root
    · have : (tab fun _ => false : Vector Bool (4 * n)) s = true := by
        rw [← hs]
        simp only [Table.get]
        exact (Vector.getElem_set_ne _ _ fun h => e (Fin.ext h)).symm
      simp at this

theorem grow_sub {M : Matching n} {t : Vector (Fin n) (4 * n)} {d : Vector UInt64 (4 * n)}
    {p : List (Slot n)} {b : Slot n} {targets : List UInt64} {leaf : Vector UInt64 (4 * n)}
    (ws : List (Slot n)) : ∀ {S T : List (Aut M)} {r q : Vector Bool (4 * n)},
      grow M t d p b targets leaf ws S r = some (T, q) → ∀ g ∈ S, g ∈ T := by
  induction ws with
  | nil =>
    intro S T r q h g hg
    simp only [grow, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ hg
  | cons w ws ih =>
    intro S T r q h g hg
    rw [grow] at h
    split at h
    · exact ih h g hg
    · split at h
      · cases h
      · split at h
        · cases h
        · exact ih h g (List.mem_cons_of_mem _ hg)

theorem chain_good {M : Matching n} (fuel : Nat) : ∀ {p : List (Slot n)} {r : Found M},
    chain M (ends M) (strong (ends M)) fuel p = some r → Good M p r.gens r.order := by
  induction fuel with
  | zero => intro p r h; cases h
  | succ fuel ih =>
    intro p r h
    rw [chain] at h
    dsimp only at h
    split at h
    · split at h
      · rename_i inj
        cases h
        refine Good.leaf fun s u e => ?_
        have := allFin_iff.mp (allFin_iff.mp inj s) u
        rw [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at this
        exact this.resolve_left fun ne => ne e
      · cases h
    · rename_i b _
      split at h
      · cases h
      · rename_i deep hdeep
        split at h
        · cases h
        · rename_i S _ hgrow
          split at h
          · rename_i ok
            cases h
            rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at ok
            refine (ih hdeep).step (grow_sub _ hgrow) (fun g hg a ha => ?_) fun w hw => ?_
            · exact beq_iff_eq.mp (List.all_eq_true.mp (ok.2 g hg) a ha)
            · refine reached_sound (ok.1 w ?_)
              simp only [cell, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq]
              exact hw
          · cases h

/-- Compute generators and the order of the full symmetry group. -/
def symmetries (M : Matching n) (d : Vector UInt64 (4 * n)) : Option (List (Aut M) × Nat) :=
  (chain M (ends M) d (4 * n + 1) []).map fun r => (r.gens, r.order)

/-- Accepted generators generate every symmetry, and the order is exact. -/
theorem symmetries_exact {M : Matching n} {S : List (Aut M)} {k : Nat}
    (h : symmetries M (strong (ends M)) = some (S, k)) :
    (∀ g : Aut M, Gen S g) ∧ Size (Aut M) k := by
  rw [symmetries, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, e⟩ := h
  cases e
  have good := chain_good _ hr
  have none (g : Aut M) : ∀ b ∈ ([] : List (Slot n)), g.val b = b := fun _ h => nomatch h
  exact ⟨fun g => good.gen g (none g),
    CycleSymmetry.Size.via ⟨fun g => ⟨g, none g⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩ good.size⟩

end Canon.QuarticCheck
