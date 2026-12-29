import Std

/-!
# Lifting a cubic gate quotient

Write a turn as one free bit per link. The other end differs by the
prescribed twist difference. Deposit these differences at one end,
then turn both ends of a link together. The following elimination works
for any connected multigraph presented by a tree in leaf-removal order
and a list of chords. No hypothesis about the base group is needed.
-/

namespace Canon.Sparse.CFI

variable {V : Type} [DecidableEq V]

abbrev Edge (V : Type) := V × V
abbrev Bits (V : Type) := V → Bool

def total (vs : List V) (b : Bits V) : Bool :=
  vs.foldr (fun v s => b v ^^ s) false

def flip (b : Bits V) (v : V) (s : Bool) : Bits V :=
  fun x => if x = v then b x ^^ s else b x

def turn (b : Bits V) (e : Edge V) (s : Bool) := flip (flip b e.1 s) e.2 s

def run : List (Edge V) → List Bool → Bits V → Bits V
  | e::es, s::ss, b => run es ss (turn b e s)
  | _, _, b => b

def sweep : List (Edge V) → Bits V → List Bool
  | [], _ => []
  | e::es, b => b e.1 :: sweep es (turn b e (b e.1))

/-- The parent remains in the list after removing its child. -/
inductive Tree (root : V) : List V → List (Edge V) → Prop where
  | leaf : Tree root [root] []
  | step {v u : V} {vs es} (fresh : v ∉ vs) (parent : u ∈ vs)
      (rest : Tree root vs es) : Tree root (v::vs) ((v,u)::es)

def Inside (vs : List V) (es : List (Edge V)) :=
  ∀ e ∈ es, e.1 ∈ vs ∧ e.2 ∈ vs

def Solves (vs : List V) (es : List (Edge V)) (b : Bits V) (ss : List Bool) :=
  ss.length = es.length ∧ ∀ x ∈ vs, run es ss b x = false

variable {v u root : V} {vs : List V} {es cs : List (Edge V)} {b : Bits V}

omit [DecidableEq V] in
theorem Tree.distinct (t : Tree root vs es) : vs.Nodup := by
  induction t with
  | leaf => simp
  | step fresh _ _ ih => exact List.nodup_cons.mpr ⟨fresh,ih⟩

private theorem flip_away (away : v ∉ vs) (s : Bool) :
    total vs (flip b v s) = total vs b := by
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at away
    change (flip b v s x ^^ total xs (flip b v s)) = (b x ^^ total xs b)
    rw [ih away.2]
    simp [flip,Ne.symm away.1]

theorem flip_total (distinct : vs.Nodup) (hit : v ∈ vs) (s : Bool) :
    total vs (flip b v s) = (s ^^ total vs b) := by
  induction vs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨away,nd⟩ := List.nodup_cons.mp distinct
    change (flip b v s x ^^ total xs (flip b v s)) = (s ^^ (b x ^^ total xs b))
    by_cases h : x = v
    · subst v
      rw [flip_away away]
      simp [flip,Bool.xor_left_comm]
    · rw [ih nd ((List.mem_cons.mp hit).resolve_left (Ne.symm h))]
      simp [flip,h,Bool.xor_left_comm]

theorem run_total (nd : vs.Nodup) (inside : Inside vs es) (ss : List Bool) :
    total vs (run es ss b) = total vs b := by
  induction es generalizing ss b with
  | nil => rfl
  | cons e es ih =>
    cases ss with
    | nil => rfl
    | cons s ss =>
      have both := inside e (.head _)
      rw [run, ih (fun f mem => inside f (.tail _ mem)),turn,flip_total nd both.2,
        flip_total nd both.1]
      simp

private theorem Tree.outside (t : Tree root vs es) (away : v ∉ vs) (ss : List Bool) :
    run es ss b v = b v := by
  induction t generalizing ss b with
  | leaf => rfl
  | @step x y vs es _ parent _ ih =>
    cases ss with
    | nil => rfl
    | cons s ss =>
      simp only [List.mem_cons,not_or] at away
      have ne : v ≠ y := fun e => away.2 (e ▸ parent)
      rw [run,ih away.2]
      simp [turn,flip,away.1,ne]

theorem tree_solution (t : Tree root vs es) (ss : List Bool) :
    Solves vs es b ss ↔ ss = sweep es b ∧ total vs b = false := by
  induction t generalizing ss b with
  | leaf =>
    cases ss <;> simp [Solves,run,sweep,total]
  | @step x y vs es fresh parent rest ih =>
    have ne : x ≠ y := fun e => fresh (e ▸ parent)
    cases ss with
    | nil => simp [Solves,sweep]
    | cons s ss =>
      have at_x : run es ss (turn b (x,y) s) x = (b x ^^ s) := by
        rw [rest.outside fresh]
        simp [turn,flip,ne]
      have equation : Solves (x::vs) ((x,y)::es) b (s::ss) ↔
          s = b x ∧ Solves vs es (turn b (x,y) s) ss := by
        simp only [Solves,List.length_cons,Nat.succ.injEq,run,List.forall_mem_cons,at_x]
        cases s <;> cases b x <;> simp [and_comm]
      rw [equation,sweep,List.cons.injEq]
      have sum : total vs (turn b (x,y) (b x)) = total (x::vs) b := by
        rw [turn,flip_total rest.distinct parent,flip_away fresh]
        rfl
      by_cases h : s = b x
      · subst s
        rw [ih,sum]
        simp
      · simp [h]

/-- Initial contribution of one chosen end of each link. -/
def deposit : List (V × Bool) → Bits V
  | [] => fun _ => false
  | (x,s)::xs => flip (deposit xs) x s

theorem deposit_total (nd : vs.Nodup) (ds : List (V × Bool))
    (inside : ∀ d ∈ ds, d.1 ∈ vs) :
    total vs (deposit ds) = ds.foldr (fun d s => d.2 ^^ s) false := by
  induction ds with
  | nil =>
    suffices ∀ xs : List V, total xs (fun _ => false) = false from this _
    intro xs
    induction xs <;> simp_all [total]
  | cons p ds ih =>
    obtain ⟨x,s⟩ := p
    have mem : x ∈ vs := inside _ (.head _)
    rw [deposit,flip_total nd mem,ih (fun d h => inside d (.tail _ h))]
    rfl

/-- All assignments of a fixed number of chord bits. -/
def words : Nat → List (List Bool)
  | 0 => [[]]
  | r+1 => (words r).map (false :: ·) ++ (words r).map (true :: ·)

theorem words_length (r : Nat) : (words r).length = 2^r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [words,ih,Nat.pow_succ,Nat.mul_two]

theorem mem_words {r : Nat} {ss : List Bool} : ss ∈ words r ↔ ss.length = r := by
  induction r generalizing ss with
  | zero => simp [words]
  | succ r ih =>
    cases ss with
    | nil => simp [words]
    | cons s ss => cases s <;> simp [words,ih]

theorem nodup_words (r : Nat) : (words r).Nodup := by
  induction r with
  | zero => simp [words]
  | succ r ih =>
    rw [words,List.nodup_append]
    refine ⟨List.pairwise_map.mpr (ih.imp (by simp)),
      List.pairwise_map.mpr (ih.imp (by simp)),?_⟩
    simp

def lifts (vs : List V) (cs es : List (Edge V)) (b : Bits V) :=
  if total vs b then [] else (words cs.length).map fun w => (w, sweep es (run cs w b))

theorem lifts_exact (t : Tree root vs es) (inside : Inside vs cs) (w z : List Bool) :
    (w,z) ∈ lifts vs cs es b ↔ w.length = cs.length ∧ Solves vs es (run cs w b) z := by
  rw [tree_solution t,run_total t.distinct inside]
  cases h : total vs b <;> simp [lifts,h,mem_words,eq_comm]
  grind

theorem lifts_count (vs : List V) (cs es : List (Edge V)) (b : Bits V) :
    (lifts vs cs es b).Nodup ∧
    (lifts vs cs es b).length = if total vs b then 0 else 2^cs.length := by
  cases h : total vs b
  · simp only [lifts,h,Bool.false_eq_true,ite_false,List.length_map,words_length,and_true]
    exact List.pairwise_map.mpr ((nodup_words _).imp (by simp_all))
  · simp [lifts,h]

end Canon.Sparse.CFI
