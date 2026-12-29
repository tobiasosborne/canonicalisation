import Canon.Chain
import Canon.Schreier

/-!
# Certified coset search with complete input stabilisers

`B` acts on the chain's base points. The object action `A` may have a kernel.
A node with prefix `t` and residual subgroup `J` covers the transports `t J`.
All products act in written order. The incumbent is the final witnessed image.
-/

namespace Canon.Coset

open Composition Chain
open Schreier (Generated Closure)

universe u v w

variable {G : Type u} {P : Type v} {X : Type w} {K : Group G}
  {B : RightAction K P} {A : RightAction K X} {H J : G → Prop}
  {L : Level G P} {ls : List (Level G P)} {x c : X} {t s g u₀ : G}
  {kept D : List G}

theorem generated_subgroup (K : Group G) (D : List G) : IsSubgroup K (Generated K D) :=
  ⟨.one, fun a b => .mul a b, fun a => .inv a⟩

theorem generated_le (S : IsSubgroup K H) (members : ∀ d ∈ D, H d)
    (hg : Generated K D g) : H g := by
  induction hg with
  | one => exact S.one
  | gen hd => exact members _ hd
  | mul _ _ ih ik => exact S.mul ih ik
  | inv _ ih => exact S.inv ih

/-- Sift the inverse on the right, so the search extends its prefix on the right
by an inverse representative. No commutation of factors is involved. -/
theorem split_covers (S : IsSubgroup K J) (T : Transversal B J L) (t g : G) :
    (∃ h, J h ∧ g = K.mul t h) ↔
      ∃ r ∈ L.reps, ∃ d, stabiliser B J L.base d ∧
        g = K.mul (K.mul t (K.inv r)) d := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨r, hr, hit⟩ := T.cover _ (S.inv hh)
    have hd := (S.strip_iff (T.member r hr) hit).mpr (S.inv hh)
    refine ⟨r, hr, _, (S.stabiliser B L.base).inv hd, ?_⟩
    have eq : K.mul (K.inv r) (K.inv (K.mul (K.inv h) (K.inv r))) = h := by
      calc
        _ = K.mul h (K.mul (K.mul (K.inv h) (K.inv r))
            (K.inv (K.mul (K.inv h) (K.inv r)))) := by
              rw [← K.mul_assoc h, ← K.mul_assoc h, K.mul_inv, K.one_mul]
        _ = h := by rw [K.mul_inv, K.mul_one]
    rw [K.mul_assoc, eq]
  · rintro ⟨r, hr, d, hd, rfl⟩
    exact ⟨_, S.mul (S.inv (T.member r hr)) hd.1, K.mul_assoc _ _ _⟩

/-- The left multiplier fixes the original input, even when it is invisible
to the object action. The identical residual element works on both sides. -/
theorem reuse_covers (same : A.act x t = A.act x s) :
    A.Fixes x (K.mul t (K.inv s)) ∧
      ∀ h, K.mul t h = K.mul (K.mul t (K.inv s)) (K.mul s h) := by
  refine ⟨relative_transport.mp same, fun h => ?_⟩
  rw [← K.mul_assoc, K.mul_assoc t, K.inv_mul, K.mul_one]

def conjugate (K : Group G) (t h : G) : G := K.mul (K.mul t h) (K.inv t)

/-- It suffices to retain the conjugates of generators at a tied leaf. -/
theorem conjugate_generated (keep : ∀ d ∈ D, Generated K kept (conjugate K t d))
    (hg : Generated K D g) : Generated K kept (conjugate K t g) := by
  induction hg with
  | one => rw [conjugate, K.mul_one, K.mul_inv]; exact .one
  | gen hd => exact keep _ hd
  | @mul a b _ _ ih ik =>
    have eq : conjugate K t (K.mul a b) =
        K.mul (conjugate K t a) (conjugate K t b) := by
      simp only [conjugate, K.mul_assoc]
      rw [← K.mul_assoc (K.inv t), K.inv_mul, K.one_mul]
    rw [eq]
    exact .mul ih ik
  | @inv a _ ih =>
    have eq : conjugate K t (K.inv a) = K.inv (conjugate K t a) := by
      calc
        _ = K.mul (K.mul (conjugate K t (K.inv a)) (conjugate K t a))
            (K.inv (conjugate K t a)) := by rw [K.mul_assoc, K.mul_inv, K.mul_one]
        _ = _ := by
          simp only [conjugate, K.mul_assoc]
          rw [← K.mul_assoc (K.inv t), K.inv_mul, K.one_mul,
            ← K.mul_assoc (K.inv a), K.inv_mul, K.one_mul,
            ← K.mul_assoc t, K.mul_inv, K.one_mul]
    rw [eq]
    exact .inv ih

section Order

variable [LE X]

/-- Strict comparison expressed using just the partial order and equality. -/
def Above (c y : X) : Prop := c ≤ y ∧ y ≠ c

/-- A finite derivation. A reuse premise must itself have a derivation.
The same output list is available to every subproof, so they can be shared. -/
inductive Covered (B : RightAction K P) (A : RightAction K X) (x c : X)
    (u₀ : G) (kept : List G) : (G → Prop) → G → Prop where
  | split {J : G → Prop} {L : Level G P} {t : G}
      (subgroup : IsSubgroup K J) (level : Transversal B J L)
      (children : ∀ r ∈ L.reps, Covered B A x c u₀ kept
        (stabiliser B J L.base) (K.mul t (K.inv r))) :
      Covered B A x c u₀ kept J t
  | prune {J : G → Prop} {t : G} {b : X}
      (strict : Above c b) (lower : ∀ h, J h → b ≤ A.act (A.act x t) h) :
      Covered B A x c u₀ kept J t
  | reuse {J : G → Prop} {s t : G}
      (earlier : Covered B A x c u₀ kept J s) (same : A.act x t = A.act x s)
      (retain : Generated K kept (K.mul t (K.inv s))) :
      Covered B A x c u₀ kept J t
  | transfer {J : G → Prop} {s t k d : G}
      (earlier : Covered B A x c u₀ kept J s) (subgroup : IsSubgroup K J)
      (fixed : A.Fixes x k) (retain : Generated K kept k)
      (residual : J d) (same : K.mul k t = K.mul s d) :
      Covered B A x c u₀ kept J t
  | collapse {J : G → Prop} {t : G} {D : List G}
      (span : ∀ h, J h → Generated K D h)
      (fixed : ∀ d ∈ D, A.Fixes (A.act x t) d) (ge : c ≤ A.act x t)
      (retain : A.act x t = c → Generated K kept (K.mul t (K.inv u₀)) ∧
        ∀ d ∈ D, Generated K kept (conjugate K t d)) :
      Covered B A x c u₀ kept J t

/-- All retained elements have to be genuine fixers in the requested group.
This condition also rules out unrelated extra generators. -/
structure Certified (B : RightAction K P) (A : RightAction K X) (H : G → Prop)
    (x c : X) (u₀ : G) (kept : List G) : Prop where
  permitted : H u₀
  reaches : A.act x u₀ = c
  fixers : ∀ k ∈ kept, stabiliser A H x k
  root : Covered B A x c u₀ kept H K.one

variable [Std.IsPartialOrder X]

/-- The induction invariant is stronger than minimality. It factors *every*
transport that is not strictly worse, using only the retained list. -/
theorem Covered.sound (cov : Covered B A x c u₀ kept J t) (h : G) (hh : J h) :
    Above c (A.act x (K.mul t h)) ∨
      ∃ k, Generated K kept k ∧ K.mul t h = K.mul k u₀ := by
  induction cov generalizing h with
  | @split J L t S T _ ih =>
    obtain ⟨r, hr, d, hd, eq⟩ := (split_covers S T t _).mp ⟨h, hh, rfl⟩
    rw [eq]
    exact ih r hr d hd
  | prune strict lower =>
    rw [← A.act_mul]
    have bound := lower h hh
    refine .inl ⟨Std.IsPreorder.le_trans _ _ _ strict.1 bound, fun eq => strict.2 ?_⟩
    exact Std.IsPartialOrder.le_antisymm _ _ (eq ▸ bound) strict.1
  | @reuse J s t _ same retain ih =>
    rcases ih h hh with worse | ⟨k, hk, eq⟩
    · left
      rwa [← A.act_mul, same, A.act_mul]
    · refine .inr ⟨_, .mul retain hk, ?_⟩
      rw [(reuse_covers same).2 h, eq, K.mul_assoc _ k u₀]
  | @transfer J s t k d _ S fixed retain residual same ih =>
    have eq : K.mul s (K.mul d h) = K.mul k (K.mul t h) := by
      rw [← K.mul_assoc, ← same, K.mul_assoc]
    rcases ih _ (S.mul residual hh) with worse | ⟨j, hj, hj'⟩
    · rw [eq, ← A.act_mul, show A.act x k = x from fixed] at worse
      exact .inl worse
    · refine .inr ⟨_, .mul (.inv retain) hj, ?_⟩
      rw [K.mul_assoc, ← hj', eq, ← K.mul_assoc, K.inv_mul, K.one_mul]
  | @collapse J t D span fixed ge retain =>
    have sub := generated_subgroup K D
    have hg := span h hh
    have fix := (generated_le (sub.stabiliser A (A.act x t))
      (fun d hd => ⟨.gen hd, fixed d hd⟩) hg).2
    by_cases eq : A.act x t = c
    · obtain ⟨diff, conj⟩ := retain eq
      refine .inr ⟨_, .mul (conjugate_generated conj hg) diff, ?_⟩
      rw [conjugate, K.mul_assoc _ _ u₀, K.mul_assoc t (K.inv u₀), K.inv_mul, K.mul_one,
        K.mul_assoc, K.inv_mul, K.mul_one]
    · left
      rw [← A.act_mul, show A.act (A.act x t) h = A.act x t from fix]
      exact ⟨ge, eq⟩

/-- A complete description of the minimum fibre and of the input stabiliser. -/
structure Exact (A : RightAction K X) (H : G → Prop) (x c : X) (u₀ : G)
    (kept : List G) : Prop where
  minimum : Minimum A (· ≤ ·) x c u₀ H
  transports : ∀ g, H g ∧ A.act x g = c ↔ ∃ k, Generated K kept k ∧ g = K.mul k u₀
  stabiliser : Generated K kept = Chain.stabiliser A H x

theorem cosetSearch_exact (S : IsSubgroup K H) (cert : Certified B A H x c u₀ kept) :
    Exact A H x c u₀ kept := by
  have inside {k} (hk : Generated K kept k) : stabiliser A H x k :=
    generated_le (S.stabiliser A x) cert.fixers hk
  have image {k} (hk : Generated K kept k) : A.act x (K.mul k u₀) = c := by
    rw [← A.act_mul, show A.act x k = x from (inside hk).2, cert.reaches]
  have cover (g) (hg : H g) := cert.root.sound g hg
  simp only [K.one_mul] at cover
  have fibre (g) : H g ∧ A.act x g = c ↔ ∃ k, Generated K kept k ∧ g = K.mul k u₀ := by
    constructor
    · rintro ⟨hg, eq⟩
      exact (cover g hg).resolve_left (fun h => h.2 eq)
    · rintro ⟨k, hk, rfl⟩
      exact ⟨S.mul (inside hk).1 cert.permitted, image hk⟩
  refine ⟨⟨cert.permitted, cert.reaches, ?_⟩, fibre, ?_⟩
  · intro g hg
    rcases cover g hg with worse | ⟨k, hk, rfl⟩
    · exact worse.1
    · rw [image hk]
      exact Std.IsPreorder.le_refl c
  · funext k
    apply propext
    refine ⟨inside, fun hk => ?_⟩
    have reaches : A.act x (K.mul k u₀) = c := by
      rw [← A.act_mul, show A.act x k = x from hk.2, cert.reaches]
    obtain ⟨j, hj, eq⟩ := (fibre _).mp ⟨S.mul hk.1 cert.permitted, reaches⟩
    have e := congrArg (K.mul · (K.inv u₀)) eq
    simp only [K.mul_assoc, K.mul_inv, K.mul_one] at e
    exact e.symm ▸ hj

end Order

/-! ## Detecting both signs, including invisible odd fixers -/

/-- `true` is the negative bit. A negative retained generator is itself a
witness to cancellation, and otherwise the witness transport gives the sign. -/
def resultSign (neg : G → Bool) (u₀ : G) (kept : List G) : Sign :=
  if kept.any neg then .zero else if neg u₀ then .negative else .positive

variable {neg : G → Bool}

theorem any_negative_iff (mul : ∀ a b, neg (K.mul a b) = (neg a ^^ neg b)) :
    kept.any neg = true ↔ ∃ k, Generated K kept k ∧ neg k = true := by
  constructor
  · intro hn
    obtain ⟨k, hk, odd⟩ := List.any_eq_true.mp hn
    exact ⟨k, .gen hk, odd⟩
  · rintro ⟨k, hk, odd⟩
    by_cases hn : kept.any neg = true
    · exact hn
    have one : neg K.one = false := by
      rw [← K.one_mul K.one, mul, Bool.xor_self]
    have even : neg k = false := by
      clear odd
      induction hk with
      | one => exact one
      | gen hg => exact Bool.eq_false_iff.mpr (List.any_eq_false.mp (Bool.eq_false_iff.mpr hn) _ hg)
      | mul _ _ ih ik => rw [mul, ih, ik]; rfl
      | @inv a _ ih =>
        have eq := mul (K.inv a) a
        rw [K.inv_mul, one, ih, Bool.xor_false] at eq
        exact eq.symm
    exact False.elim (Bool.false_ne_true (even.symm.trans odd))

theorem Exact.zero_iff [LE X] (ex : Exact A H x c u₀ kept)
    (mul : ∀ a b, neg (K.mul a b) = (neg a ^^ neg b)) :
    resultSign neg u₀ kept = .zero ↔ ∃ k, Chain.stabiliser A H x k ∧ neg k = true := by
  rw [← ex.stabiliser, ← any_negative_iff mul]
  cases h : kept.any neg <;> cases e : neg u₀ <;> simp [resultSign, h, e]

/-- Exactly the attainable signs at the minimum, using the same `Sign.allows`
as the signed orbit checker. -/
theorem Exact.signs [LE X] (ex : Exact A H x c u₀ kept)
    (mul : ∀ a b, neg (K.mul a b) = (neg a ^^ neg b)) (b : Bool) :
    (∃ g, H g ∧ A.act x g = c ∧ neg g = b) ↔
      (resultSign neg u₀ kept).allows b = true := by
  by_cases hn : kept.any neg = true
  · obtain ⟨k, hk, odd⟩ := (any_negative_iff mul).mp hn
    refine iff_of_true ?_ (by simp [resultSign, hn, Sign.allows])
    by_cases hit : neg u₀ = b
    · exact ⟨u₀, ex.minimum.permitted, ex.minimum.reaches, hit⟩
    have h := (ex.transports _).mpr ⟨k, hk, rfl⟩
    refine ⟨_, h.1, h.2, ?_⟩
    rw [mul, odd]
    cases e : neg u₀ <;> cases b <;> simp_all
  · have sign : (resultSign neg u₀ kept).allows b = true ↔ neg u₀ = b := by
      cases h : neg u₀ <;> cases b <;> simp [resultSign, hn, h, Sign.allows]
    rw [sign]
    constructor
    · rintro ⟨g, hg, reaches, rfl⟩
      obtain ⟨k, hk, rfl⟩ := (ex.transports _).mp ⟨hg, reaches⟩
      have even : neg k = false := Bool.eq_false_iff.mpr fun odd =>
        hn ((any_negative_iff mul).mpr ⟨k, hk, odd⟩)
      rw [mul, even, Bool.false_xor]
    · exact fun hit => ⟨u₀, ex.minimum.permitted, ex.minimum.reaches, hit⟩

/-! ## Reading the residual generators directly from a certified chain -/

/-- Representatives from all remaining levels, including identities and repeats. -/
def reps (ls : List (Level G P)) : List G := ls.flatMap Level.reps

theorem reps_generate (S : IsSubgroup K H) (V : Valid B H ls) :
    Generated K (reps ls) = H := by
  funext g
  apply propext
  constructor
  · apply generated_le S
    intro d hd
    obtain ⟨L, hL, hr⟩ := List.mem_flatMap.mp hd
    exact V.members L hL d hr
  · intro hg
    induction V generalizing g with
    | nil terminal =>
      rw [terminal g hg]
      exact .one
    | @cons H L ls level _ ih =>
      obtain ⟨r, hr, h, hh, rfl⟩ := (level.split_iff S g).mp hg
      have member := ih (S.stabiliser B L.base) h hh
      rw [reps, List.flatMap_cons]
      exact .mul (Closure.lift (fun _ hd => .gen (List.mem_append_right _ hd)) member)
        (.gen (List.mem_append_left _ hr))

theorem suffix_valid (S : IsSubgroup K H) (V : Valid B H ls) (i : Nat) :
    Valid B (Generated K (reps (ls.drop i))) (ls.drop i) := by
  induction V generalizing i with
  | nil terminal =>
    rw [List.drop_nil, reps_generate S (Valid.nil (A := B) terminal)]
    exact .nil terminal
  | @cons H L ls level tail ih =>
    cases i with
    | zero =>
      rw [List.drop_zero, reps_generate S (Valid.cons level tail)]
      exact .cons level tail
    | succ i => exact ih (S.stabiliser B L.base) i

/-! ## A finite certificate in dependency order -/

/-- The checker obtains children from the chain and the earlier table.
A proposed bound carries no authority on its own. -/
inductive Rule (G : Type u) (X : Type w) where
  | split
  | prune (bound : X)
  | reuse (earlier : G)
  | transfer (earlier fixer : G)
  | collapse
  deriving Repr

structure Row (G : Type u) (X : Type w) where
  depth : Nat
  transport : G
  rule : Rule G X
  deriving Repr

/-- An adapter may reject any bound. It needs to justify accepted bounds
only for the input's reachable states and residual generator lists. -/
def BoundValid [LE X] (A : RightAction K X) (H : G → Prop) (ls : List (Level G P))
    (x : X) (checkBound : List G → X → X → Bool) : Prop :=
  ∀ i, i ≤ ls.length → ∀ t, H t → ∀ b,
    checkBound (reps (ls.drop i)) (A.act x t) b = true →
    ∀ h, Generated K (reps (ls.drop i)) h → b ≤ A.act (A.act x t) h

/-- A safe default when no domain-specific bound checker is available. -/
def noBounds (_ : List G) (_ _ : X) : Bool := false

theorem noBounds_valid [LE X] : BoundValid A H ls x noBounds := by
  simp [BoundValid, noBounds]

section Check

variable [DecidableEq G] [DecidableEq P] [DecidableEq X] [LE X] [DecidableLE X]
  {checkBound : List G → X → X → Bool} {rows : List (Row G X)}
  {seen table : List (Nat × G)}

/-- Recompute the output from the rows. A tied collapse retains the difference
to the witness and the whole conjugated residual generating list. -/
def emit (A : RightAction K X) (ls : List (Level G P)) (x c : X) (u₀ : G)
    (row : Row G X) : List G :=
  let t := row.transport
  match row.rule with
  | .reuse s => [K.mul t (K.inv s)]
  | .transfer _ k => [k]
  | .collapse =>
    if A.act x t = c then
      K.mul t (K.inv u₀) :: (reps (ls.drop row.depth)).map (conjugate K t)
    else []
  | .split | .prune _ => []

def checkRule (B : RightAction K P) (A : RightAction K X) (ls : List (Level G P))
    (checkBound : List G → X → X → Bool) (x c : X)
    (seen : List (Nat × G)) (i : Nat) (t : G) : Rule G X → Bool
  | .split =>
    match ls.drop i with
    | [] => false
    | L :: _ => L.reps.all fun r => decide ((i + 1, K.mul t (K.inv r)) ∈ seen)
  | .prune b => decide (c ≤ b ∧ b ≠ c) && checkBound (reps (ls.drop i)) (A.act x t) b
  | .reuse s => decide ((i, s) ∈ seen ∧ A.act x t = A.act x s)
  | .transfer s k =>
    decide ((i, s) ∈ seen ∧ A.act x k = x) && sift B ls k &&
      sift B (ls.drop i) (K.mul (K.inv s) (K.mul k t))
  | .collapse =>
    let y := A.act x t
    decide (c ≤ y) && (reps (ls.drop i)).all (fun d => decide (A.act y d = y))

/-- The table contains only earlier checked keys. No recursive lookup of a
reference, even on a malformed or cyclic input. -/
def replay (B : RightAction K P) (A : RightAction K X) (ls : List (Level G P))
    (checkBound : List G → X → X → Bool) (x c : X) :
    List (Nat × G) → List (Row G X) → Option (List (Nat × G))
  | seen, [] => some seen
  | seen, row :: rest =>
    let i := row.depth
    let t := row.transport
    if decide (i ≤ ls.length) && sift B ls t && checkRule B A ls checkBound x c seen i t row.rule
    then replay B A ls checkBound x c ((i, t) :: seen) rest
    else none

/-- Verify a final witnessed image over a certified chain. Return the retained
input stabiliser generators on success, including identities and repeats. -/
def verify (B : RightAction K P) (A : RightAction K X) (ls : List (Level G P))
    (checkBound : List G → X → X → Bool) (x c : X) (u₀ : G)
    (rows : List (Row G X)) : Option (List G) :=
  if sift B ls u₀ && decide (A.act x u₀ = c) then do
    let table ← replay B A ls checkBound x c [] rows
    if (0, K.one) ∈ table then some (rows.flatMap (emit A ls x c u₀)) else none
  else none

private def Known (B : RightAction K P) (A : RightAction K X) (H : G → Prop)
    (ls : List (Level G P)) (x c : X) (u₀ : G) (kept : List G) (seen : List (Nat × G)) : Prop :=
  ∀ i t, (i, t) ∈ seen → H t ∧ Covered B A x c u₀ kept (Generated K (reps (ls.drop i))) t

private theorem rule_sound (S : IsSubgroup K H) (V : Valid B H ls)
    (bounds : BoundValid A H ls x checkBound) (hu : H u₀) (hit : A.act x u₀ = c)
    (known : Known B A H ls x c u₀ kept seen) {i : Nat} {rule : Rule G X}
    (depth : i ≤ ls.length) (ht : H t)
    (ok : checkRule B A ls checkBound x c seen i t rule = true)
    (incl : emit A ls x c u₀ ⟨i, t, rule⟩ ⊆ kept) :
    Covered B A x c u₀ kept (Generated K (reps (ls.drop i))) t ∧
      ∀ k ∈ emit A ls x c u₀ ⟨i, t, rule⟩, stabiliser A H x k := by
  cases rule with
  | split =>
    refine ⟨?_, by simp [emit]⟩
    have chain := suffix_valid S V i
    cases suffix : ls.drop i with
    | nil => simp [checkRule, suffix] at ok
    | cons L tail =>
      rw [suffix] at chain
      cases chain with
      | cons level valid =>
        have sub := generated_subgroup K (reps (L :: tail))
        refine .split sub level ?_
        intro r hr
        simp only [checkRule, suffix, List.all_eq_true, decide_eq_true_eq] at ok
        have child := (known _ _ (ok r hr)).2
        rw [← List.drop_drop, suffix, List.drop_succ_cons, List.drop_zero,
          reps_generate (sub.stabiliser B L.base) valid] at child
        exact child
  | prune b =>
    simp only [checkRule, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨.prune ok.1 (bounds i depth t ht b ok.2), by simp [emit]⟩
  | reuse s =>
    have cond : (i, s) ∈ seen ∧ A.act x t = A.act x s := of_decide_eq_true ok
    obtain ⟨hs, earlier⟩ := known i s cond.1
    refine ⟨.reuse earlier cond.2 (.gen (incl (List.mem_singleton_self _))), ?_⟩
    simp only [emit, List.mem_singleton]
    rintro k rfl
    exact ⟨S.mul ht (S.inv hs), (reuse_covers cond.2).1⟩
  | transfer s k =>
    simp only [checkRule, Bool.and_eq_true, decide_eq_true_eq] at ok
    have earlier := (known i s ok.1.1.1).2
    have hk := (V.sift_iff S k).mp ok.1.2
    have sub := generated_subgroup K (reps (ls.drop i))
    have residual := ((suffix_valid S V i).sift_iff sub _).mp ok.2
    refine ⟨.transfer earlier sub ok.1.1.2 (.gen (incl (List.mem_singleton_self _)))
      residual ?_, ?_⟩
    · rw [← K.mul_assoc, K.mul_inv, K.one_mul]
    · simp only [emit, List.forall_mem_singleton]
      exact ⟨hk, ok.1.1.2⟩
  | collapse =>
    simp only [checkRule, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
    refine ⟨.collapse (fun _ h => h) ok.2 ok.1 ?_, ?_⟩
    · intro tie
      simp only [emit, tie, ↓reduceIte] at incl
      exact ⟨.gen (incl List.mem_cons_self), fun d hd =>
        .gen (incl (List.mem_cons_of_mem _ (List.mem_map_of_mem hd)))⟩
    · by_cases tie : A.act x t = c
      · simp only [emit, tie, ↓reduceIte, List.forall_mem_cons, List.forall_mem_map]
        refine ⟨⟨S.mul ht (S.inv hu), relative_transport.mp (tie.trans hit.symm)⟩, ?_⟩
        intro d hd
        obtain ⟨L, hL, hr⟩ := List.mem_flatMap.mp hd
        have member := V.members L (List.mem_of_mem_drop hL) d hr
        exact ⟨S.mul (S.mul ht member) (S.inv ht),
          relative_transport.mp ((A.act_mul x t d).symm.trans (ok.2 d hd))⟩
      · simp [emit, tie]

private theorem replay_sound (S : IsSubgroup K H) (V : Valid B H ls)
    (bounds : BoundValid A H ls x checkBound) (hu : H u₀) (hit : A.act x u₀ = c)
    (known : Known B A H ls x c u₀ kept seen)
    (run : replay B A ls checkBound x c seen rows = some table)
    (incl : rows.flatMap (emit A ls x c u₀) ⊆ kept) :
    Known B A H ls x c u₀ kept table ∧
      ∀ k ∈ rows.flatMap (emit A ls x c u₀), stabiliser A H x k := by
  induction rows generalizing seen with
  | nil =>
    cases run
    exact ⟨known, by simp⟩
  | cons row rest ih =>
    rcases row with ⟨i, t, rule⟩
    simp only [replay, Bool.and_eq_true, decide_eq_true_eq] at run
    split at run
    · rename_i pass
      have ht := (V.sift_iff S t).mp pass.1.2
      rw [List.flatMap_cons, List.append_subset] at incl
      obtain ⟨covered, fixers⟩ := rule_sound S V bounds hu hit known pass.1.1 ht pass.2 incl.1
      have next : Known B A H ls x c u₀ kept ((i, t) :: seen) := by
        intro j s key
        rcases List.mem_cons.mp key with eq | prior
        · cases eq
          exact ⟨ht, covered⟩
        · exact known j s prior
      obtain ⟨final, tail⟩ := ih next run incl.2
      rw [List.flatMap_cons, List.forall_mem_append]
      exact ⟨final, fixers, tail⟩
    · contradiction

/-- Acceptance constructs a derivation and proves the provenance and fixation
of every retained element. There is no assumed stabiliser generating list. -/
theorem verify_certified (S : IsSubgroup K H) (V : Valid B H ls)
    (bounds : BoundValid A H ls x checkBound)
    (ok : verify B A ls checkBound x c u₀ rows = some kept) :
    Certified B A H x c u₀ kept := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at ok
  split at ok
  · rename_i witness
    have hu := (V.sift_iff S u₀).mp witness.1
    obtain ⟨table, run, output⟩ := Option.bind_eq_some_iff.mp ok
    split at output
    · rename_i root
      cases output
      obtain ⟨known, fixers⟩ := replay_sound S V bounds hu witness.2
        (seen := []) (by simp [Known]) run (List.Subset.refl _)
      have covered := (known 0 K.one root).2
      rw [List.drop_zero, reps_generate S V] at covered
      exact ⟨hu, witness.2, fixers, covered⟩
    · contradiction
  · contradiction

/-- The executable verifier's complete stabiliser and minimum guarantee.
Apply `Exact.signs` and `Exact.zero_iff` for any Boolean character. -/
theorem verify_exact [Std.IsPartialOrder X] (S : IsSubgroup K H) (V : Valid B H ls)
    (bounds : BoundValid A H ls x checkBound)
    (ok : verify B A ls checkBound x c u₀ rows = some kept) :
    Exact A H x c u₀ kept :=
  cosetSearch_exact S (verify_certified S V bounds ok)

end Check

end Canon.Coset
