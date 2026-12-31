import Canon.AnswerWord

/-!
# Guarded dispatch with an exact fallback

The first guard tests the object action. The second tests a square in the
group itself. An element that happens to return a particular object in two
steps can still have a nontrivial square on unused points.
-/

namespace Canon.Answer

open Chain Composition Embedding
open Schreier (Generated)

variable {G X : Type} {K : Group G} {A : RightAction K X} {S : List G}
  {neg : G → Bool} {x : X} {g : G} {total nodes : Nat} {q : Proposal G X}

inductive Route (G : Type) where
  | fixed
  | involution (g : G)
  | cosets
  deriving DecidableEq

section Select

variable [DecidableEq G] [DecidableEq X]

def choose (A : RightAction K X) (x : X) (S : List G) : Route G :=
  if S.all (fun s => decide (A.act x s = x)) then .fixed
  else match S with
  | [g] => if K.mul g g = K.one then .involution g else .cosets
  | _ => .cosets

theorem choose_fixed_iff :
    choose A x S = .fixed ↔ ∀ s ∈ S, A.act x s = x := by
  unfold choose
  split
  · rename_i h
    simpa only [List.all_eq_true, decide_eq_true_eq, true_iff] using h
  · rename_i h
    simp only [List.all_eq_true, decide_eq_true_eq] at h
    rw [iff_false_intro h]
    split
    · split <;> simp
    · simp

theorem choose_involution_iff :
    choose A x S = .involution g ↔ S = [g] ∧ A.act x g ≠ x ∧ K.mul g g = K.one := by
  constructor
  · intro pass
    unfold choose at pass
    split at pass
    · contradiction
    · rename_i moved
      split at pass
      · split at pass
        · rename_i square
          cases pass
          refine ⟨rfl, ?_, square⟩
          simpa using moved
        · contradiction
      · contradiction
  · rintro ⟨rfl, moved, square⟩
    simp [choose, moved, square]

end Select

/-- Test a square on the two tables of a generator, the position pullback
and the label pushforward. The sign bit of a square is always positive. -/
theorem square_iff {n m : Nat} (a : SignedPerm n m) :
    (group n m).mul a a = (group n m).one ↔
      (∀ i, a.position.pull (a.position.pull i) = i) ∧
      ∀ j, a.label.push (a.label.push j) = j := by
  constructor
  · intro eq
    exact ⟨fun i => congrArg (fun b : SignedPerm n m => b.position.pull i) eq,
      fun j => congrArg (fun b : SignedPerm n m => b.label.push j) eq⟩
  · rintro ⟨positions, labels⟩
    refine SignedPerm.ext (fun i => ?_) labels (Bool.xor_self _)
    change a.position.push (a.position.push i) = i
    have := positions (a.position.push (a.position.push i))
    rwa [a.position.pull_push, a.position.pull_push, eq_comm] at this

/-- All factors fix the input, including invisible elements and their inverses. -/
theorem fixed_group (fix : ∀ s ∈ S, A.act x s = x) :
    Generated K S = stabiliser A (Generated K S) x := by
  have sub := Coset.generated_subgroup K S
  funext k
  exact propext ⟨Coset.generated_le (sub.stabiliser A x) (fun s hs => ⟨.gen hs, fix s hs⟩),
    fun h => h.1⟩

private theorem inv_eq_self (square : K.mul g g = K.one) : K.inv g = g := by
  calc
    _ = K.mul (K.inv g) (K.mul g g) := by rw [square, K.mul_one]
    _ = g := by rw [← K.mul_assoc, K.inv_mul, K.one_mul]

theorem involution_group (square : K.mul g g = K.one) (h : G) :
    Generated K [g] h ↔ h = K.one ∨ h = g := by
  constructor
  · intro inside
    induction inside with
    | one => exact .inl rfl
    | gen hg => exact .inr (List.mem_singleton.mp hg)
    | mul _ _ ih ik =>
      rcases ih with rfl | rfl <;> rcases ik with rfl | rfl <;>
        simp only [K.one_mul, K.mul_one, square, true_or, or_true]
    | inv _ ih =>
      rcases ih with rfl | rfl
      · exact .inl (inv_eq_self (K.one_mul _))
      · exact .inr (inv_eq_self square)
  · rintro (rfl | rfl)
    · exact .one
    · exact .gen List.mem_cons_self

private theorem empty_group (K : Group G) : ∀ h, Generated K [] h → h = K.one := by
  have sub : IsSubgroup K (fun h => h = K.one) :=
    ⟨rfl, by rintro _ _ rfl rfl; exact K.one_mul _,
      by rintro _ rfl; exact inv_eq_self (K.one_mul _)⟩
  exact fun _ => Coset.generated_le sub (by simp)

theorem involution_stabiliser (moved : A.act x g ≠ x) (square : K.mul g g = K.one) :
    Generated K [] = stabiliser A (Generated K [g]) x := by
  funext k
  apply propext
  constructor
  · intro h
    rw [empty_group K k h]
    exact ⟨.one, A.act_one x⟩
  · rintro ⟨h, fix⟩
    rcases (involution_group square k).mp h with rfl | rfl
    · exact .one
    · exact False.elim (moved fix)

section Direct

variable [LE X] [Std.IsLinearOrder X]

def fixedProposal (K : Group G) (neg : G → Bool) (x : X) (S : List G) (total : Nat) :
    Proposal G X := ⟨x, Coset.resultSign neg K.one S, K.one, S, total⟩

theorem fixed_complete (size : HasOrder (Generated K S) total)
    (fix : ∀ s ∈ S, A.act x s = x) :
    Complete A neg x S (fixedProposal K neg x S total) := by
  have eq := fixed_group fix
  have inside (h) (hh : Generated K S h) : stabiliser A (Generated K S) x h := eq ▸ hh
  refine ⟨⟨.one, A.act_one x, inside, size, rfl⟩,
    exact_of_minimum ⟨.one, A.act_one x, ?_⟩ eq⟩
  intro h hh
  rw [show A.act x h = x from (inside h hh).2]
  exact Std.IsPreorder.le_refl x

variable [DecidableLE X]

def two (A : RightAction K X) (neg : G → Bool) (x : X) (g : G) : Proposal G X :=
  if x ≤ A.act x g then ⟨x, Coset.resultSign neg K.one [], K.one, [], 1⟩
  else ⟨A.act x g, Coset.resultSign neg g [], g, [], 1⟩

theorem two_complete (moved : A.act x g ≠ x) (square : K.mul g g = K.one) :
    Complete A neg x [g] (two A neg x g) := by
  have eq := involution_stabiliser moved square
  have inside (h) (hh : Generated K [] h) : stabiliser A (Generated K [g]) x h := eq ▸ hh
  have size := (Coset.generated_subgroup K []).order_one (empty_group K)
  unfold two
  split
  · rename_i le
    refine ⟨⟨.one, A.act_one x, inside, size, rfl⟩,
      exact_of_minimum ⟨.one, A.act_one x, ?_⟩ eq⟩
    intro h hh
    rcases (involution_group square h).mp hh with rfl | rfl
    · rw [A.act_one]
      exact Std.IsPreorder.le_refl x
    · exact le
  · rename_i lt
    have hg : Generated K [g] g := .gen List.mem_cons_self
    refine ⟨⟨hg, rfl, inside, size, rfl⟩, exact_of_minimum ⟨hg, rfl, ?_⟩ eq⟩
    intro h hh
    rcases (involution_group square h).mp hh with rfl | rfl
    · rw [A.act_one]
      exact Std.le_of_not_ge lt
    · exact Std.IsPreorder.le_refl _

end Direct

section Dispatch

variable [DecidableEq G] [DecidableEq X] [LE X] [DecidableLE X]
  {count : Unit → Nat} {fallback : Nat → Option (Proposal G X)}

/-- Both the order calculation and exact fallback are lazy. Only the fixed
case needs the order of the whole group. Only the general case needs a
search beyond the root. -/
def dispatch (A : RightAction K X) (neg : G → Bool) (x : X) (S : List G)
    (count : Unit → Nat) (fallback : Nat → Option (Proposal G X)) (nodes : Nat) :
    Option (Proposal G X) :=
  if nodes = 0 then none
  else match choose A x S with
  | .fixed => some (fixedProposal K neg x S (count ()))
  | .involution g => some (two A neg x g)
  | .cosets => fallback nodes

theorem dispatch_exhausted_iff :
    dispatch A neg x S count fallback nodes = none ↔
      nodes = 0 ∨ choose A x S = .cosets ∧ fallback nodes = none := by
  cases h : choose A x S <;> by_cases zero : nodes = 0 <;> simp [dispatch, h, zero]

theorem dispatch_complete [Std.IsLinearOrder X]
    (correct : HasOrder (Generated K S) (count ()))
    (exactFallback : ∀ a, fallback nodes = some a → Complete A neg x S a)
    (run : dispatch A neg x S count fallback nodes = some q) :
    Complete A neg x S q := by
  unfold dispatch at run
  split at run
  · contradiction
  split at run
  · rename_i fixed
    cases run
    exact fixed_complete correct (choose_fixed_iff.mp fixed)
  · rename_i s single
    cases run
    obtain ⟨rfl, moved, square⟩ := choose_involution_iff.mp single
    exact two_complete moved square
  · exact exactFallback _ run

end Dispatch

/-! ## A reference instance for signed words

The reference charges one node for either direct case and the number of
rows of the explicit Lean search for its fallback. Rust charges *visited
cosets* in a different search. The abstract dispatch theorem covers either
accounting convention when given the corresponding exact fallback.
-/

variable {p : Problem} {a : WordProposal p.n p.m}

def fallback (p : Problem) (nodes : Nat) : Option (WordProposal p.n p.m) := do
  let proof ← CosetCheck.solve p
  let counts ← CosetCheck.checkExplicit p proof
  if proof.rows.length ≤ nodes then return ofClaim proof.claim counts.stabiliserOrder
  else none

theorem fallback_complete (hp : p.Valid) (run : fallback p nodes = some a) :
    Complete (validWordAction p.n p.m) SignedPerm.negative (CosetCheck.input hp)
      (encodeAll hp.2) a := by
  obtain ⟨proof, counts, solve, accepted⟩ := CosetCheck.solve_complete hp
  simp [fallback, solve, accepted] at run
  obtain ⟨_, rfl⟩ := run
  exact from_verified (CosetCheck.explicit_verified accepted)

def produce (hp : p.Valid) (nodes : Nat) : Option (WordProposal p.n p.m) :=
  let S := encodeAll hp.2
  dispatch (validWordAction p.n p.m) SignedPerm.negative (CosetCheck.input hp) S
    (fun _ => order ((Support.build S).getD [])) (fallback p) nodes

theorem produce_complete (hp : p.Valid) (run : produce hp nodes = some a) :
    Complete (validWordAction p.n p.m) SignedPerm.negative (CosetCheck.input hp)
      (encodeAll hp.2) a := by
  unfold produce at run
  dsimp only at run
  refine dispatch_complete (nodes := nodes) ?_ (fun _ => fallback_complete hp) run
  obtain ⟨ls, built⟩ := Support.build_complete (encodeAll hp.2)
  rw [built, Option.getD_some]
  exact (BuildChain.build_exact built).2

/-- The guarded result is the general one. The other answer can come from
any engine whose claim is complete, whatever route or budget it used. Only
the choice of transport and of generators is free. -/
theorem produce_agree (hp : p.Valid) (run : produce hp nodes = some a) {b : WordProposal p.n p.m}
    (other : Complete (validWordAction p.n p.m) SignedPerm.negative (CosetCheck.input hp)
      (encodeAll hp.2) b) :
    a.image = b.image ∧ a.sign = b.sign ∧ a.order = b.order ∧
      Generated (group p.n p.m) a.fixers = Generated (group p.n p.m) b.fixers ∧
      ∀ g, (∃ k, Generated (group p.n p.m) a.fixers k ∧ g = (group p.n p.m).mul k a.transporter) ↔
        ∃ k, Generated (group p.n p.m) b.fixers k ∧ g = (group p.n p.m).mul k b.transporter :=
  (produce_complete hp run).agree other negative_mul

theorem produce_exists (hp : p.Valid) :
    ∃ limit, ∀ n ≥ limit, (produce hp n).isSome := by
  obtain ⟨proof, counts, solve, accepted⟩ := CosetCheck.solve_complete hp
  refine ⟨proof.rows.length + 1, fun n bound => ?_⟩
  have enough : proof.rows.length ≤ n := by omega
  have pos : n ≠ 0 := by omega
  have found : (fallback p n).isSome := by simp [fallback, solve, accepted, enough]
  unfold produce
  rw [Option.isSome_iff_ne_none]
  exact mt dispatch_exhausted_iff.mp fun h =>
    (Option.isSome_iff_ne_none.mp found) (h.resolve_left pos).2

inductive Outcome (n m : Nat) where
  | invalid
  | exhaustedNodes
  | exhaustedImages
  | rejected
  | answer (q : WordProposal n m)

def finish (p : Problem) (q : WordProposal p.n p.m) (r : Option Request) : Outcome p.n p.m :=
  match r with
  | none => .answer q
  | some scope =>
    match check p q scope with
    | .accepted => .answer q
    | .inconclusive => .exhaustedImages
    | .rejected => .rejected

def solve (p : Problem) (nodes : Nat) (r : Option Request) : Outcome p.n p.m :=
  if h : validInput p.n p.m p.input p.generators then
    match produce (p := p) (validInput_iff.mp h) nodes with
    | none => .exhaustedNodes
    | some q => finish p q r
  else .invalid

theorem solve_invalid (bad : ¬ p.Valid) (nodes : Nat) (r : Option Request) :
    solve p nodes r = .invalid := by
  simp [solve, mt validInput_iff.mp bad]

theorem solve_exhausted_iff (hp : p.Valid) (r : Option Request) :
    solve p nodes r = .exhaustedNodes ↔ produce hp nodes = none := by
  simp only [solve, dite_eq_left (validInput_iff.mpr hp)]
  cases produce hp nodes with
  | none => simp
  | some a =>
    cases r with
    | none => simp [finish]
    | some scope => cases h : check p a scope <;> simp [finish, h]

theorem solve_produced (hp : p.Valid) (run : produce hp nodes = some a) :
    solve p nodes none = .answer a ∧ solve p nodes (some .witnesses) = .answer a := by
  have ok := check_witnesses_iff.mpr ⟨hp, (produce_complete hp run).toWitnessed⟩
  simp [solve, validInput_iff.mpr hp, run, finish, ok]

theorem solve_replay (hp : p.Valid) (run : produce hp nodes = some a) (budget : Nat) :
    (solve p nodes (some (.complete budget)) = .answer a ↔
      Fits (validWordAction p.n p.m) (CosetCheck.input hp) (encodeAll hp.2) budget) ∧
    (solve p nodes (some (.complete budget)) = .exhaustedImages ↔
      ¬ Fits (validWordAction p.n p.m) (CosetCheck.input hp) (encodeAll hp.2) budget) := by
  have exact := produce_complete hp run
  by_cases fit : Fits (validWordAction p.n p.m) (CosetCheck.input hp) (encodeAll hp.2) budget
  · have ok := check_complete_iff.mpr ⟨hp, exact, fit⟩
    simp [solve, validInput_iff.mpr hp, run, finish, ok, fit]
  · have short := check_inconclusive_iff.mpr ⟨hp, exact.toWitnessed, fit⟩
    simp [solve, validInput_iff.mpr hp, run, finish, short, fit]

/-- This conclusion concerns execution of the proved Lean producer. Unchecked
Rust fields do not inherit it merely by sharing the format. -/
theorem solve_verified {r : Option Request} (run : solve p nodes r = .answer a) :
    ∃ total, CosetCheck.Verified p (asClaim a) ⟨total, a.order⟩ := by
  unfold solve at run
  split at run
  · rename_i h
    let hp : p.Valid := validInput_iff.mp h
    cases produced : produce hp nodes with
    | none => simp [produced] at run
    | some b =>
      rw [produced] at run
      have same : b = a := by
        cases r with
        | none => exact Outcome.answer.inj run
        | some scope =>
          cases checked : check p b scope <;> simp [finish, checked] at run
          exact run
      subst a
      exact complete_verified (produce_complete hp produced)
  · contradiction

/-- Validity suffices for eventual success. Both bounds are on logical
work in the reference implementation and make no machine resource claim. -/
theorem solve_sufficient (hp : p.Valid) :
    ∃ nodes images, ∀ n ≥ nodes, ∀ i ≥ images,
      ∃ a, solve p n (some (.complete i)) = .answer a := by
  obtain ⟨nodes, enough⟩ := produce_exists hp
  obtain ⟨_, counts, _, accepted⟩ := CosetCheck.solve_complete hp
  have orbit := (CosetCheck.explicit_verified accepted).orbit
  refine ⟨nodes, counts.orbit, fun n hn i hi => ?_⟩
  obtain ⟨a, produced⟩ := Option.isSome_iff_exists.mp (enough n hn)
  exact ⟨a, (solve_replay hp produced i).1.mpr ⟨_, orbit, hi⟩⟩

end Canon.Answer
