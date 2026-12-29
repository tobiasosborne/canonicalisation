import Canon.ChainProof
import Canon.CosetBound
import Canon.ProduceCoset
import Canon.ValidateChain

/-!
# Verifying signed minima, transporters, full stabilisers and orders

The checker compares the retained list and the supplied list as subgroups.
The sign and orders refer to the supplied generators, including the kernel.
-/

namespace Canon.CosetCheck

open Composition Chain Embedding
open CosetBound (Words)
open Schreier (Generated InOrbit)

variable {G P X : Type} {K : Group G} {A : RightAction K X} {B : RightAction K P}
  {H : G → Prop} {S U : List G} {ls fs : List (Level G P)} {x : X}

/-- The group order divided by the unsigned stabiliser order counts unsigned
images even when some fixers have negative sign. -/
theorem orbit_order [DecidableEq X] {m n : Nat}
    (size : HasOrder (Generated K S) m)
    (fix : HasOrder (stabiliser A (Generated K S) x) n) :
    HasOrder (InOrbit A x S) (m / n) := by
  have sub := Coset.generated_subgroup K S
  have pos : 0 < n := by
    obtain ⟨_, _, mem, rfl⟩ := fix
    exact List.length_pos_of_mem ((mem _).mpr (sub.stabiliser A x).one)
  cases hs : search (Schreier.steps A S) x m with
  | none =>
    obtain ⟨ys, distinct, big, reach⟩ := search_none_iff.mp hs
    obtain ⟨gs, _, mem, len⟩ := size
    have incl : ys ⊆ gs.map (A.act x) := by
      intro y hy
      have inside : InOrbit A x S y := by
        have path := reach y hy
        clear hy
        induction path with
        | refl => exact .root
        | step _ hf ih =>
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
          exact ih.act (.gen hg)
      obtain ⟨g, hg, rfl⟩ := inside
      exact List.mem_map_of_mem ((mem _).mpr hg)
    have le := distinct.length_le_of_subset incl
    rw [List.length_map, len] at le
    exact absurd le (Nat.not_le.mpr big)
  | some ys =>
    obtain ⟨_, _, checked⟩ := search_discovery hs
    have ht := (BuildChain.representatives_spec checked).1
    have ex := Schreier.checked_orbit checked
    have T := Transversal.of_orbit (A := A) (H := Generated K S) (b := x)
      (t := _) (checkOrbit_exact checked).1 (fun y hy => ht.entry y ((ex y).mp hy))
      (fun g hg => (ex _).mpr ⟨g, hg, rfl⟩)
    rw [size.unique (T.order_mul sub fix), Nat.mul_div_cancel _ pos]
    exact T.orbit_order

section Verify

variable [DecidableEq G] [DecidableEq P] [DecidableEq X] [LE X] [DecidableLE X]
  {c : X} {u : G} {rows : List (Coset.Row G X)}
  {bound : List G → X → X → Bool}

/-- The supplied stabiliser may use a completely different generating set.
Check inclusion in the actual stabiliser and containment of the replay output. -/
def confirm (B : RightAction K P) (A : RightAction K X) (ls fs : List (Level G P))
    (bound : List G → X → X → Bool) (x c : X) (u : G) (U : List G)
    (rows : List (Coset.Row G X)) : Bool :=
  U.all (fun g => sift B ls g && decide (A.act x g = x)) &&
    match Coset.verify B A ls bound x c u rows with
    | none => false
    | some kept => kept.all (sift B fs)

theorem confirm_exact [Std.IsPartialOrder X] (sub : IsSubgroup K H)
    (groupValid : Valid B H ls) (fixValid : Valid B (Generated K U) fs)
    (bounds : Coset.BoundValid A H ls x bound)
    (ok : confirm B A ls fs bound x c u U rows = true) :
    Coset.Exact A H x c u U := by
  rw [confirm, Bool.and_eq_true] at ok
  obtain ⟨fixers, check⟩ := ok
  cases run : Coset.verify B A ls bound x c u rows with
  | none => simp [run] at check
  | some kept =>
    rw [run] at check
    have ex := Coset.verify_exact sub groupValid bounds run
    have eq : Generated K U = Generated K kept := by
      funext g
      apply propext
      constructor
      · rw [ex.stabiliser]
        apply Coset.generated_le (sub.stabiliser A x)
        intro d hd
        obtain ⟨hs, fixed⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp fixers _ hd)
        exact ⟨(groupValid.sift_iff sub d).mp hs, show A.act x d = x from of_decide_eq_true fixed⟩
      · have subgroup := Coset.generated_subgroup K U
        exact Coset.generated_le subgroup (fun d hd =>
          (fixValid.sift_iff subgroup d).mp (List.all_eq_true.mp check _ hd))
    refine ⟨ex.minimum, ?_, eq.trans ex.stabiliser⟩
    rw [eq]
    exact ex.transports

theorem confirm_of_replay (sub : IsSubgroup K H) (groupValid : Valid B H ls)
    (fixValid : Valid B (Generated K U) fs) (bounds : Coset.BoundValid A H ls x bound)
    (run : Coset.verify B A ls bound x c u rows = some U) :
    confirm B A ls fs bound x c u U rows = true := by
  have cert := Coset.verify_certified sub groupValid bounds run
  rw [confirm, run, Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr ?_, List.all_eq_true.mpr ?_⟩
  · intro d hd
    exact Bool.and_eq_true_iff.mpr ⟨groupValid.sift_complete sub (cert.fixers d hd).1,
      decide_eq_true (cert.fixers d hd).2⟩
  · exact fun _ hd => fixValid.sift_complete (Coset.generated_subgroup K U) (.gen hd)

end Verify

variable {n m : Nat} {p : Problem}

abbrev Levels (n m : Nat) := List (Level (SignedPerm n m) (Point n m))
abbrev Rows (n m : Nat) := List (Coset.Row (SignedPerm n m) (Words n m))

structure Claim (n m : Nat) where
  image : Words n m
  sign : Sign
  transporter : SignedPerm n m
  fixers : List (SignedPerm n m)

structure Counts where
  groupOrder : Nat
  stabiliserOrder : Nat
  deriving Repr, DecidableEq

def Counts.orbit (a : Counts) : Nat := a.groupOrder / a.stabiliserOrder

def input (hp : p.Valid) : Words p.n p.m := ⟨p.input, hp.1⟩
def allowed (hp : p.Valid) := Generated (group p.n p.m) (encodeAll hp.2)

/-- The contract uses the original orbit-checker semantics and additionally
identifies the whole transporter fibre and the subgroup generated by the
*submitted* fixers. -/
structure Verified (p : Problem) (c : Claim p.n p.m) (a : Counts) : Prop where
  valid : p.Valid
  answer : Canonical p.steps p.root c.image.val c.sign
  exact : Coset.Exact (validWordAction p.n p.m) (allowed valid) (input valid)
    c.image c.transporter c.fixers
  zero : c.sign = .zero ↔ ∃ k, stabiliser (validWordAction p.n p.m)
    (allowed valid) (input valid) k ∧ k.negative = true
  groupOrder : HasOrder (allowed valid) a.groupOrder
  stabiliserOrder : HasOrder (stabiliser (validWordAction p.n p.m)
    (allowed valid) (input valid)) a.stabiliserOrder
  orbit : HasOrder (InOrbit (validWordAction p.n p.m) (input valid) (encodeAll valid.2)) a.orbit

variable {c : Claim p.n p.m} {a : Counts}

theorem canonical (hp : p.Valid)
    (ex : Coset.Exact (validWordAction p.n p.m) (allowed hp) (input hp)
      c.image c.transporter c.fixers)
    (sign : c.sign = Coset.resultSign SignedPerm.negative c.transporter c.fixers) :
    Canonical p.steps p.root c.image.val c.sign := by
  let A := validWordAction p.n p.m
  have step (g : SignedPerm p.n p.m) :
      (decode g).step p.root = ((A.act (input hp) g).val, g.negative) := by
    rw [decode_step g (s := p.root) hp.1]
    exact Prod.ext rfl (Bool.false_xor _)
  constructor
  · intro t h
    obtain ⟨g, hg, rfl⟩ := (signed_orbit_iff hp t).mp h
    rw [step]
    exact ex.minimum.least g hg
  · intro b
    rw [sign, ← ex.signs negative_mul b, signed_orbit_iff hp]
    apply exists_congr
    intro g
    rw [step, Prod.mk.injEq, ← Subtype.ext_iff]
    rfl

abbrev Bound (n m : Nat) := List (SignedPerm n m) → Words n m → Words n m → Bool

def finish (hp : p.Valid) (bound : Bound p.n p.m) (c : Claim p.n p.m) (ls fs : Levels p.n p.m)
    (rows : Rows p.n p.m) : Option Counts :=
  if decide (c.sign = Coset.resultSign SignedPerm.negative c.transporter c.fixers) &&
    confirm (pointAction p.n p.m) (validWordAction p.n p.m) ls fs bound
      (input hp) c.image c.transporter c.fixers rows
  then some ⟨order ls, order fs⟩
  else none

theorem finish_verified (hp : p.Valid) {ls fs : Levels p.n p.m} {rows : Rows p.n p.m}
    (groupValid : Valid (pointAction p.n p.m) (allowed hp) ls)
    (fixValid : Valid (pointAction p.n p.m) (Generated (group p.n p.m) c.fixers) fs)
    {bound : Bound p.n p.m}
    (bounds : Coset.BoundValid (validWordAction p.n p.m) (allowed hp) ls (input hp) bound)
    (ok : finish hp bound c ls fs rows = some a) : Verified p c a := by
  unfold finish at ok
  split at ok
  · rename_i pass
    cases ok
    obtain ⟨bit, confirmPass⟩ := Bool.and_eq_true_iff.mp pass
    have sign := of_decide_eq_true bit
    have sub := Coset.generated_subgroup (group p.n p.m) (encodeAll hp.2)
    have ex := confirm_exact sub groupValid fixValid bounds confirmPass
    have total := groupValid.order_exact sub
    have size := fixValid.order_exact (Coset.generated_subgroup _ _)
    rw [ex.stabiliser] at size
    refine ⟨hp, canonical hp ex sign, ex, ?_, total, size, orbit_order total size⟩
    rw [sign]
    exact ex.zero_iff negative_mul
  · contradiction

theorem Verified.agree {d : Certificate} (v : Verified p c a) (w : Canon.Verified p d) :
    c.image.val = d.claim.image ∧ c.sign = d.claim.sign := v.answer.unique w.answer

/-! ## A complete reference path using explicit levels and rows -/

structure Explicit (n m : Nat) where
  claim : Claim n m
  groupChain : Levels n m
  fixerChain : Levels n m
  rows : Rows n m

def checkExplicit (p : Problem) (q : Explicit p.n p.m) : Option Counts :=
  if h : validInput p.n p.m p.input p.generators then
    let hp : p.Valid := validInput_iff.mp h
    let B := pointAction p.n p.m
    let budget := (points p.n p.m).length
    if ValidateChain.validate B budget (encodeAll hp.2) q.groupChain &&
      ValidateChain.validate B budget q.claim.fixers q.fixerChain then
      finish hp CosetBound.check q.claim q.groupChain q.fixerChain q.rows
    else none
  else none

theorem explicit_verified {q : Explicit p.n p.m} (ok : checkExplicit p q = some a) :
    Verified p q.claim a := by
  unfold checkExplicit at ok
  split at ok
  · rename_i h
    dsimp only at ok
    split at ok
    · rename_i chains
      obtain ⟨left, right⟩ := Bool.and_eq_true_iff.mp chains
      exact finish_verified (validInput_iff.mp h)
        (ValidateChain.validate_sound left) (ValidateChain.validate_sound right)
        CosetBound.bound_valid ok
    · contradiction
  · contradiction

def build (S : List (SignedPerm n m)) : Option (Levels n m) :=
  BuildChain.build (pointAction n m) (points n m).length (points n m) S

theorem build_complete (S : List (SignedPerm n m)) : ∃ ls, build S = some ls :=
  BuildChain.build_complete mem_points (Nat.le_refl _) (fun _ _ => fixes_points)

/-- Computation may be large. This total reference path concerns existence
and has no dependence on the compact producer's search choices. -/
def solve (p : Problem) : Option (Explicit p.n p.m) :=
  if h : validInput p.n p.m p.input p.generators then
    let hp : p.Valid := validInput_iff.mp h
    let A := validWordAction p.n p.m
    (build (encodeAll hp.2)).bind fun ls =>
    (Coset.produce A (input hp) ls).bind fun tr =>
    (Coset.verify (pointAction p.n p.m) A ls CosetBound.check
      (input hp) tr.image tr.transport tr.rows).bind fun U =>
    (build U).map fun fs =>
      let sign := Coset.resultSign SignedPerm.negative tr.transport U
      ⟨⟨tr.image, sign, tr.transport, U⟩, ls, fs, tr.rows⟩
  else none

theorem solve_complete (hp : p.Valid) :
    ∃ q a, solve p = some q ∧ checkExplicit p q = some a := by
  obtain ⟨ls, groupOK⟩ := build_complete (encodeAll hp.2)
  have V := BuildChain.build_valid groupOK
  have sub := Coset.generated_subgroup (group p.n p.m) (encodeAll hp.2)
  obtain ⟨tr, U, produced, run⟩ := Coset.produce_complete sub V
    CosetBound.check (input hp) (validWordAction p.n p.m)
  obtain ⟨fs, stabOK⟩ := build_complete U
  have W := BuildChain.build_valid stabOK
  have confirmed := confirm_of_replay sub V W CosetBound.bound_valid run
  let c : Claim p.n p.m :=
    ⟨tr.image, Coset.resultSign SignedPerm.negative tr.transport U, tr.transport, U⟩
  refine ⟨⟨c, ls, fs, tr.rows⟩, ⟨order ls, order fs⟩, ?_, ?_⟩
  · simp only [solve, dite_eq_left (validInput_iff.mpr hp), groupOK, Option.bind_some,
      produced, run, stabOK, Option.map_some, c]
  · have g := (ValidateChain.validate_iff mem_points).mpr V
    have s := (ValidateChain.validate_iff mem_points).mpr W
    simp only [checkExplicit, dite_eq_left (validInput_iff.mpr hp), c, g, s,
      finish, confirmed, decide_true, Bool.and_true, ↓reduceIte]

theorem solve_iff : (solve p).isSome ↔ p.Valid := by
  constructor
  · unfold solve
    split
    · rename_i h
      exact fun _ => validInput_iff.mp h
    · simp
  · intro hp
    obtain ⟨q, _, run, _⟩ := solve_complete hp
    exact Option.isSome_iff_exists.mpr ⟨q, run⟩

end Canon.CosetCheck
