import Canon.DefectLedger

/-!
Independent typed replay of defect-v1. The input specifies a basis vector,
every exchange, every requested projection and its claimed probability, and
the entire final signed matching. Acceptance implies the claimed outcomes
on the wave function without ever evaluating that function.
-/
universe u

namespace Canon.Defect
open Crossed

inductive Op where
  | braid (i : Nat) (inverse : Bool)
  | measure (i j : Nat) (channel fair : Bool)
  deriving DecidableEq, Repr

def halvings (ops : List Op) : Nat :=
  ops.countP fun op => match op with
    | .measure _ _ _ true => true
    | _ => false

def advance (r : Bool) (L : Ledger) : Op → Option Ledger
  | .braid i inv =>
      if i+1 < L.size then some (cross L (r ^^ inv) i) else none
  | .measure i j m fair =>
      if i < j ∧ j < L.size then
        if (read L i).mate = j then
          if !fair && (read L i).neg == m then some L else none
        else
          if fair then some (cut L i j m) else none
      else none

def run (r : Bool) (L : Ledger) : List Op → Option Ledger
  | [] => some L
  | step :: steps =>
      match advance r L step with
      | none => none
      | some M => run r M steps

abbrev Row := Nat × Nat × Bool

/-- Each pair appears once with its smaller endpoint first. -/
def rows (L : Ledger) : Array Row :=
  ((List.range L.size).filterMap fun k =>
    let e := read L k
    if k < e.mate then some (k, e.mate, e.neg) else none).toArray

theorem mem_rows (L : Ledger) (i j : Nat) (o : Bool) :
    (i,j,o) ∈ rows L ↔ i < L.size ∧ i < j ∧ read L i = ⟨j,o⟩ := by
  simp only [rows, List.mem_toArray, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨k,hk,h⟩
    split at h
    · obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨hk, by assumption, rfl⟩
    · contradiction
  · rintro ⟨hi,hj,h⟩
    exact ⟨i,hi,by simp [h,hj]⟩

structure Trace where
  signs : Signs
  minusSide : Bool
  channels : Array Bool
  ops : List Op
  halves : Nat
  output : Array Row
  deriving Repr

def Trace.reverse (t : Trace) : Bool := t.minusSide ^^ t.signs.fermion

def check (t : Trace) : Bool :=
  t.halves == halvings t.ops &&
    match run t.reverse (initial t.channels) t.ops with
    | none => false
    | some L => rows L == t.output

theorem check_iff (t : Trace) :
    check t ↔ t.halves = halvings t.ops ∧
      ∃ L, run t.reverse (initial t.channels) t.ops = some L ∧ rows L = t.output := by
  unfold check
  cases run t.reverse (initial t.channels) t.ops <;> simp

section Physics
variable {A : Type u} [Lean.Grind.CommRing A] (w : Root A)

/-- A fair measurement has an incident anticommuting stabiliser. A definite
measurement must agree with the eigenvalue. 'half_mass' and 'definite'
supply the probability statements for the two alternatives. -/
def Licensed (n : Nat) (v : Wave A) : Op → Prop
  | .braid i _ => i+1 < n
  | .measure i j m fair =>
      i < j ∧ j < n ∧
      if fair then ∃ k s, k < n ∧ i ≠ k ∧ k ≠ j ∧ Eigen w i k s v
      else Eigen w i j m v

/-- Vectors are unnormalised. A definite projection that is known to
succeed leaves the vector itself. -/
def applyOp (r : Bool) (v : Wave A) : Op → Wave A
  | .braid i inv => rotate w (r ^^ inv) i v
  | .measure i j m fair => if fair then post w i j m v else v

def Allowed (n : Nat) (r : Bool) (v : Wave A) : List Op → Prop
  | [] => Live v
  | op :: ops => Live v ∧ Licensed w n v op ∧ Allowed n r (applyOp w r v op) ops

theorem advance_sound {r : Bool} {v : Wave A} {L M : Ledger} {op : Op} (h : Realises w L v)
    (ok : advance r L op = some M) :
    M.size = L.size ∧ Licensed w L.size v op ∧ Realises w M (applyOp w r v op) := by
  cases op with
  | braid i inv =>
    simp [advance] at ok
    obtain ⟨hi, rfl⟩ := ok
    exact ⟨cross_size .., hi, cross_realises w h hi _⟩
  | measure i j m fair =>
    simp only [advance] at ok
    split at ok
    · rename_i hij
      have hi := Nat.lt_trans hij.1 hij.2
      split at ok
      · rename_i known
        cases fair <;> simp at ok
        obtain ⟨hm,rfl⟩ := ok
        have eig := h.eigen i hi
        rw [hm, known] at eig
        exact ⟨rfl, ⟨hij.1,hij.2,eig⟩, h⟩
      · rename_i fresh
        cases fair <;> simp at ok
        subst M
        exact ⟨cut_size .., ⟨hij.1, hij.2, ⟨_,_,h.bound i hi, h.different i hi,
          fresh, h.eigen i hi⟩⟩, cut_realises w h hi hij.2 (Nat.ne_of_lt hij.1) fresh m⟩
    · contradiction

theorem run_sound {r : Bool} {v : Wave A} {L M : Ledger} {ops : List Op}
    (h : Realises w L v) (ok : run r L ops = some M) :
    M.size = L.size ∧ Allowed w L.size r v ops ∧
      Realises w M (ops.foldl (applyOp w r) v) := by
  induction ops generalizing L v with
  | nil =>
    simp [run] at ok
    subst M
    exact ⟨rfl,h.live,h⟩
  | cons op ops ih =>
    rw [run] at ok
    cases step : advance r L op with
    | none => simp [step] at ok
    | some K =>
      simp [step] at ok
      obtain ⟨eq,good,hm⟩ := advance_sound w h step
      obtain ⟨sz,tail,last⟩ := ih hm ok
      rw [eq] at tail
      exact ⟨sz.trans eq, ⟨h.live,good,tail⟩, last⟩

/-- Every checked trace, including every individual fair/definite bit and
every oriented final edge, has the stated wave-function semantics. -/
theorem check_sound (hne : (1 : A) ≠ 0) {t : Trace} (ok : check t) :
    t.halves = halvings t.ops ∧
    Allowed w (2*t.channels.size) t.reverse (ket (initialBits t.channels)) t.ops ∧
    ∃ L, L.size = 2*t.channels.size ∧ rows L = t.output ∧
      Realises w L (t.ops.foldl (applyOp w t.reverse) (ket (initialBits t.channels))) := by
  obtain ⟨cnt,L,exec,out⟩ := (check_iff t).mp ok
  obtain ⟨sz,good,last⟩ := run_sound w (initial_realises w hne _) exec
  rw [initial_size] at sz good
  exact ⟨cnt,good,L,sz,out,last⟩

theorem unique_outcome {i j : Nat} {s t : Bool} {v : Wave A} (h : Live v)
    (e : Eigen w i j s v) (f : Eigen w i j t v) : s = t := by
  apply Classical.byContradiction
  intro ht
  have neg : t = !s := by cases s <;> cases t <;> simp_all
  rw [neg] at f
  have z := (definite w f).1
  rw [(definite w e).2] at z
  obtain ⟨b,hb⟩ := h
  exact twice_nonzero w hb (congrFun z.symm b)

theorem conflicting {i j k : Nat} {s t : Bool} {v : Wave A} (h : Live v)
    (ij : i ≠ j) (ik : i ≠ k) (kj : k ≠ j) (e : Eigen w i k s v)
    (f : Eigen w i j t v) : False :=
  live_iff.mp (post_live w ij ik kj e h (!t)) (definite w f).2

theorem advance_complete {v : Wave A} {L : Ledger} {op : Op} (h : Realises w L v)
    (ok : Licensed w L.size v op) (r : Bool) : ∃ M, advance r L op = some M := by
  cases op with
  | braid i inv =>
    unfold Licensed at ok
    simp [advance,ok]
  | measure i j m fair =>
    obtain ⟨ij,hj,e⟩ := ok
    have hi := Nat.lt_trans ij hj
    have g := h.eigen i hi
    have ne := Nat.ne_of_lt ij
    simp only [advance, ij, hj, and_self, ite_true]
    by_cases known : (read L i).mate = j
    · rw [known] at g
      cases fair
      · have val := unique_outcome w h.live g e
        simp [known,val]
      · obtain ⟨k,s,_,ik,kj,p⟩ := e
        exact (conflicting w h.live ne ik kj p g).elim
    · cases fair
      · exact (conflicting w h.live ne (h.different i hi) known g e).elim
      · simp [known]

theorem run_complete {r : Bool} {v : Wave A} {L : Ledger} {ops : List Op}
    (h : Realises w L v) (ok : Allowed w L.size r v ops) :
    ∃ M, run r L ops = some M := by
  induction ops generalizing L v with
  | nil => exact ⟨L, rfl⟩
  | cons op ops ih =>
    obtain ⟨_,good,tail⟩ := ok
    obtain ⟨K,step⟩ := advance_complete w h good r
    obtain ⟨eq,_,hm⟩ := advance_sound w h step
    rw [← eq] at tail
    obtain ⟨M,exec⟩ := ih hm tail
    exact ⟨M, by simp [run,step,exec]⟩

/-- No spurious failure for a sequence in the declared operation fragment. -/
theorem run_exact (hne : (1 : A) ≠ 0) (xs : Array Bool) (ops : List Op) (r : Bool) :
    (∃ M, run r (initial xs) ops = some M) ↔
      Allowed w (2*xs.size) r (ket (initialBits xs)) ops := by
  rw [← initial_size]
  refine ⟨?_,run_complete w (initial_realises w hne _)⟩
  rintro ⟨M,ok⟩
  exact (run_sound w (initial_realises w hne _) ok).2.1

end Physics

/-- Hand-calculated calibration. The middle exchange followed by the
fermion result on the first pair also sets the last pair to fermion. -/
def calibration : Trace :=
  ⟨⟨false,false,false⟩, true, #[false,false], [.braid 1 false, .measure 0 1 true true],
    1, #[(0,1,true),(2,3,true)]⟩

theorem calibrate : check calibration = true ∧
    check {calibration with halves := 0} = false ∧
    check {calibration with output := #[(0,1,true),(2,3,false)]} = false ∧
    check {calibration with ops := [.measure 0 1 true true]} = false := by decide +kernel

end Canon.Defect
