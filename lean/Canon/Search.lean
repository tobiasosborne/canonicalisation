import Canon.Orbit

/-!
Bounded breadth-first traversal. The processed prefix and the pending FIFO
together form the list of distinct states in discovery order. Each non-root
state has an earlier parent, so we can recover a tree for independent replay.
-/

namespace Canon

variable {α : Type}

namespace Search

/-- Process the generators in order, stopping at the first new state that
would exceed capacity. A repeated state is free, even at capacity. -/
private def expand [DecidableEq α] (budget : Nat) (x : α) (done : List α) :
    List (α → α) → List α → Option (List α)
  | [], queue => some queue
  | g :: rest, queue =>
    let y := g x
    let seen := done ++ queue
    if y ∈ seen then expand budget x done rest queue
    else if seen.length < budget then expand budget x done rest (queue ++ [y])
    else none

/-- One unit of fuel processes one queue head. The invariant rules out
running out of fuel with a nonempty queue. -/
private def run [DecidableEq α] (gs : List (α → α)) (budget : Nat) :
    Nat → List α → List α → Option (List α)
  | _, done, [] => some done
  | 0, _, _ :: _ => none
  | fuel + 1, done, x :: queue =>
    let done' := done ++ [x]
    match expand budget x done' gs queue with
    | none => none
    | some queue' => run gs budget fuel done' queue'

end Search

/-- Enumerate the forward orbit in FIFO discovery order, trying generators
left to right. The root costs one state. Return `none` iff the orbit exceeds
the budget, including when the orbit is infinite. -/
def search [DecidableEq α] (gs : List (α → α)) (root : α) (budget : Nat) :
    Option (List α) :=
  if budget = 0 then none else Search.run gs budget budget [] [root]

namespace Search

variable {gs : List (α → α)} {root x : α} {budget : Nat}

/-- Every non-root state is the image of a strictly earlier state. -/
private def Parents (gs : List (α → α)) (seen : List α) : Prop :=
  ∀ i y, seen[i + 1]? = some y → ∃ x ∈ seen.take (i + 1), ∃ g ∈ gs, g x = y

private theorem Parents.snoc {seen : List α} {g : α → α}
    (h : Parents gs seen) (hx : x ∈ seen) (hg : g ∈ gs) :
    Parents gs (seen ++ [g x]) := by
  intro i y hy
  by_cases old : i + 1 < seen.length
  · rw [List.getElem?_append_left old] at hy
    rw [List.take_append_of_le_length (Nat.le_of_lt old)]
    exact h i y hy
  · obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp hy
    simp only [List.length_append, List.length_singleton] at bound
    have last : i + 1 = seen.length := by omega
    rw [last, List.getElem?_concat_length] at hy
    rw [last, List.take_append_length]
    exact ⟨x, hx, g, hg, Option.some.inj hy⟩

/-- Facts about the whole discovery list, including during a generator scan. -/
private structure Valid (gs : List (α → α)) (root : α) (budget : Nat) (seen : List α) : Prop where
  nodup : seen.Nodup
  bound : seen.length ≤ budget
  initial : root ∈ seen
  reachable : ∀ y ∈ seen, Reach gs root y
  parents : Parents gs seen

/-- On failure exhibit distinct reachable states exceeding the budget.
On success check the postcondition specific to the current computation. -/
private def Checked (gs : List (α → α)) (root : α) (budget : Nat)
    (result : Option (List α)) (post : List α → Prop) : Prop :=
  match result with
  | none => ∃ xs : List α, xs.Nodup ∧ budget < xs.length ∧ ∀ y ∈ xs, Reach gs root y
  | some xs => post xs

private theorem Checked.map {result : Option (List α)} {P Q : List α → Prop}
    (h : Checked gs root budget result P) (f : ∀ xs, P xs → Q xs) :
    Checked gs root budget result Q := by
  cases result with
  | none => exact h
  | some xs => exact f xs h

/-- Appending a fresh reachable state preserves distinctness and soundness,
even for the witness that proves exhaustion. -/
private theorem Valid.fresh {seen : List α} (v : Valid gs root budget seen)
    (hx : Reach gs root x) (new : x ∉ seen) :
    (seen ++ [x]).Nodup ∧ ∀ y ∈ seen ++ [x], Reach gs root y := by
  constructor
  · refine List.nodup_append.mpr ⟨v.nodup, by simp, ?_⟩
    intro a ha b hb
    obtain rfl := List.mem_singleton.mp hb
    exact fun e => new (e ▸ ha)
  · exact List.forall_mem_append.mpr ⟨v.reachable, by simpa using hx⟩

private theorem expand_spec [DecidableEq α] {done queue : List α} {remaining : List (α → α)}
    (hx : x ∈ done) (sub : remaining ⊆ gs)
    (v : Valid gs root budget (done ++ queue)) :
    Checked gs root budget (expand budget x done remaining queue) fun queue' =>
      Valid gs root budget (done ++ queue') ∧
      (done ++ queue).IsPrefix (done ++ queue') ∧
      ∀ g ∈ remaining, g x ∈ done ++ queue' := by
  induction remaining generalizing queue with
  | nil => exact ⟨v, List.prefix_refl _, by simp⟩
  | cons g rest ih =>
    obtain ⟨hg, sub'⟩ := List.cons_subset.mp sub
    simp only [expand]
    split
    · rename_i old
      apply (ih sub' v).map
      rintro queue' ⟨v', pre, all⟩
      exact ⟨v', pre, List.forall_mem_cons.mpr ⟨pre.subset old, all⟩⟩
    · rename_i new
      have parent := List.mem_append_left queue hx
      obtain ⟨nd, reach⟩ := v.fresh (.step (v.reachable x parent) hg) new
      split
      · rename_i room
        have next : Valid gs root budget (done ++ (queue ++ [g x])) := by
          rw [← List.append_assoc]
          refine ⟨nd, ?_, List.mem_append_left _ v.initial, reach, v.parents.snoc parent hg⟩
          rw [List.length_append, List.length_singleton]
          exact room
        apply (ih sub' next).map
        rintro queue' ⟨v', pre, all⟩
        rw [← List.append_assoc] at pre
        exact ⟨v', (List.prefix_append _ _).trans pre,
          List.forall_mem_cons.mpr ⟨pre.subset (by simp), all⟩⟩
      · rename_i full
        refine ⟨_, nd, ?_, reach⟩
        rw [List.length_append, List.length_singleton]
        omega

/-- At each loop boundary the processed prefix has all its successors in
the discovery list, and its length accounts for exactly the fuel spent. -/
private theorem run_spec [DecidableEq α] {fuel : Nat} {done queue : List α}
    (v : Valid gs root budget (done ++ queue))
    (closed : ∀ y ∈ done, ∀ g ∈ gs, g y ∈ done ++ queue)
    (count : done.length + fuel = budget) :
    Checked gs root budget (run gs budget fuel done queue) fun xs =>
      (done ++ queue).IsPrefix xs ∧ Parents gs xs ∧ xs.Nodup ∧ xs.length ≤ budget ∧
      ∀ y, y ∈ xs ↔ Reach gs root y := by
  cases queue with
  | nil =>
    simp only [List.append_nil] at v closed ⊢
    rw [run]
    refine ⟨List.prefix_refl _, v.parents, v.nodup, v.bound, fun y => ⟨v.reachable y, ?_⟩⟩
    intro hy
    induction hy with
    | refl => exact v.initial
    | step _ hg ih => exact closed _ ih _ hg
  | cons x queue =>
    cases fuel with
    | zero =>
      have bound := v.bound
      simp only [List.length_append, List.length_cons] at bound
      omega
    | succ fuel =>
      have hx : x ∈ done ++ [x] := by simp
      have moved : done ++ [x] ++ queue = done ++ x :: queue := by simp
      rw [← moved] at v closed ⊢
      have scan := expand_spec hx (List.Subset.refl gs) v
      simp only [run]
      cases he : expand budget x (done ++ [x]) gs queue with
      | none =>
        rw [he] at scan
        exact scan
      | some queue' =>
        rw [he] at scan
        obtain ⟨v', pre, successors⟩ := scan
        have closed' : ∀ y ∈ done ++ [x], ∀ g ∈ gs, g y ∈ done ++ [x] ++ queue' := by
          refine List.forall_mem_append.mpr ⟨?_, by simpa using successors⟩
          exact fun y hy g hg => pre.subset (closed y hy g hg)
        have count' : (done ++ [x]).length + fuel = budget := by
          simp only [List.length_append, List.length_singleton]
          omega
        apply (run_spec v' closed' count').map
        rintro xs ⟨pre', spec⟩
        exact ⟨pre.trans pre', spec⟩
termination_by fuel

private theorem search_spec [DecidableEq α] :
    Checked gs root budget (search gs root budget) fun xs =>
      [root].IsPrefix xs ∧ Parents gs xs ∧ xs.Nodup ∧ xs.length ≤ budget ∧
      ∀ y, y ∈ xs ↔ Reach gs root y := by
  unfold search
  split
  · subst budget
    exact ⟨[root], by simp, by simp, by simp [Reach.refl]⟩
  · apply run_spec (done := []) (queue := [root])
    · refine ⟨by simp, ?_, by simp, by simp [Reach.refl], by simp [Parents]⟩
      simp
      omega
    · simp
    · simp

end Search

variable [DecidableEq α] {gs : List (α → α)} {root : α} {budget : Nat} {xs : List α}

/-- A successful search starts at the root. -/
theorem search_first (h : search gs root budget = some xs) : xs[0]? = some root := by
  have spec := Search.search_spec (gs := gs) (root := root) (budget := budget)
  rw [h] at spec
  obtain ⟨⟨suffix, rfl⟩, _⟩ := spec
  simp

/-- A successful search enumerates exactly the reachable states, once
each and within the given budget. -/
theorem search_exact (h : search gs root budget = some xs) :
    xs.Nodup ∧ xs.length ≤ budget ∧ ∀ x, x ∈ xs ↔ Reach gs root x := by
  have spec := Search.search_spec (gs := gs) (root := root) (budget := budget)
  rw [h] at spec
  exact spec.2.2

/-- Exhaustion is equivalent to the existence of more distinct reachable
states than the budget allows. No finiteness assumption is needed. -/
theorem search_none_iff :
    search gs root budget = none ↔
      ∃ ys : List α, ys.Nodup ∧ budget < ys.length ∧ ∀ y ∈ ys, Reach gs root y := by
  constructor
  · intro h
    have spec := Search.search_spec (gs := gs) (root := root) (budget := budget)
    rw [h] at spec
    exact spec
  · rintro ⟨ys, nd, big, reach⟩
    cases h : search gs root budget with
    | none => rfl
    | some xs =>
      obtain ⟨_, bound, membership⟩ := search_exact h
      have sub : ys ⊆ xs := fun {y} hy => (membership y).mpr (reach y hy)
      exact absurd (Nat.le_trans (nd.length_le_of_subset sub) bound) (Nat.not_le.mpr big)

/-- An independently accepted orbit gives the exact budget threshold.
The certificate may use a different discovery order. -/
theorem search_of_checkOrbit {edges : List (Nat × Nat)}
    (h : checkOrbit gs root edges = some xs) :
    (∃ ys, search gs root budget = some ys ∧ ys.Perm xs) ↔ xs.length ≤ budget := by
  constructor
  · rintro ⟨ys, hs, perm⟩
    rw [← perm.length_eq]
    exact (search_exact hs).2.1
  · intro fit
    obtain ⟨nd, membership⟩ := checkOrbit_exact h
    cases hs : search gs root budget with
    | none =>
      obtain ⟨zs, distinct, big, reach⟩ := search_none_iff.mp hs
      have sub : zs ⊆ xs := fun {z} hz => (membership z).mpr (reach z hz)
      exact absurd (Nat.le_trans (distinct.length_le_of_subset sub) fit) (Nat.not_le.mpr big)
    | some ys =>
      obtain ⟨distinct, _, members⟩ := search_exact hs
      refine ⟨ys, rfl, (List.perm_ext_iff_of_nodup distinct nd).mpr ?_⟩
      exact fun y => (members y).trans (membership y).symm

namespace Search

/-- Try parents in prefix order, then generators in list order. -/
private def findEdge (gs : List (α → α)) (seen : List α) (y : α) : Option (Nat × Nat) :=
  seen.zipIdx.findSome? fun (x, p) =>
    (gs.findIdx? fun g => decide (g x = y)).map fun k => (p, k)

private theorem findEdge_some {seen : List α} {y : α}
    (h : ∃ x ∈ seen, ∃ g ∈ gs, g x = y) : (findEdge gs seen y).isSome := by
  obtain ⟨x, hx, g, hg, rfl⟩ := h
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hx
  refine List.findSome?_isSome_iff.mpr ⟨(x, p), List.mk_mem_zipIdx_iff_getElem?.mpr hp, ?_⟩
  rw [Option.isSome_map, List.findIdx?_isSome]
  exact List.any_eq_true.mpr ⟨g, hg, by simp⟩

private theorem findEdge_spec {i p k : Nat} {y : α}
    (h : findEdge gs (xs.take i) y = some (p, k)) :
    p < i ∧ ∃ x g, xs[p]? = some x ∧ gs[k]? = some g ∧ g x = y := by
  obtain ⟨⟨x, a⟩, mem, found⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨b, hb, pair⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
  have lt := Nat.lt_of_lt_of_le (List.mem_zipIdx' mem).1 (List.length_take_le i xs)
  have parent := List.mk_mem_zipIdx_iff_getElem?.mp mem
  rw [List.getElem?_take_of_lt lt] at parent
  obtain ⟨bound, image, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hb
  exact ⟨lt, x, _, parent, List.getElem?_eq_getElem bound, of_decide_eq_true image⟩

/-- A successful pointwise computation preserves positions, including
the correspondence between a child in the tail and its edge. -/
private theorem mapM_success {β γ : Type} {ys : List β} {f : β → Option γ}
    (h : ∀ y ∈ ys, (f y).isSome) :
    ∃ zs, ys.mapM f = some zs ∧ zs.length = ys.length ∧
      ∀ i : Nat, ys[i]?.bind f = zs[i]? := by
  induction ys with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons y ys ih =>
    obtain ⟨head, rest⟩ := List.forall_mem_cons.mp h
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp head
    obtain ⟨zs, hzs, len, atIdx⟩ := ih rest
    refine ⟨z :: zs, by simp [hz, hzs], by simp [len], ?_⟩
    intro i
    cases i with
    | zero => exact hz
    | succ i => exact atIdx i

end Search

/-- Recover one earlier parent and generator per non-root state. Return
`none` for an empty list or a missing edge. Distinctness and closure are
checked separately by `checkOrbit`. -/
def discoveryEdges (gs : List (α → α)) (xs : List α) : Option (List (Nat × Nat)) :=
  match xs with
  | [] => none
  | _ :: ys => ys.zipIdx.mapM fun (y, i) => Search.findEdge gs (xs.take (i + 1)) y

/-- Successful FIFO discovery yields a certificate that the independent
checker replays in exactly the same order. -/
theorem search_discovery (h : search gs root budget = some xs) :
    ∃ es, discoveryEdges gs xs = some es ∧ checkOrbit gs root es = some xs := by
  have spec := Search.search_spec (gs := gs) (root := root) (budget := budget)
  rw [h] at spec
  obtain ⟨⟨ys, rfl⟩, parents, nd, _, members⟩ := spec
  let edge := fun (y, i) => Search.findEdge gs ((root :: ys).take (i + 1)) y
  have all : ∀ t ∈ ys.zipIdx, (edge t).isSome := by
    rintro ⟨y, i⟩ ht
    have hy := List.mk_mem_zipIdx_iff_getElem?.mp ht
    exact Search.findEdge_some (parents i y hy)
  obtain ⟨es, built, len, atIdx⟩ := Search.mapM_success all
  refine ⟨es, built, checkOrbit_complete ⟨rfl, nd, by simp [len], ?_⟩ ?_⟩
  · intro i p k he
    have hit := (atIdx i).trans he
    rw [List.getElem?_zipIdx, Nat.zero_add] at hit
    obtain ⟨t, ht, found⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp ht
    obtain ⟨lt, x, g, hp, hk, rfl⟩ := Search.findEdge_spec found
    exact ⟨lt, x, g, hp, hk, hy⟩
  · intro x hx g hg
    exact (members _).mpr (.step ((members x).mp hx) hg)

-- A five-cycle with both directions distinguishes FIFO order from a depth-first walk.
example : search [fun x => (x + 1) % 5, fun x => (x + 4) % 5] (0 : Nat) 5 =
    some [0, 1, 4, 2, 3] := by decide

example : search [fun x => (x + 1) % 5, fun x => (x + 4) % 5] (0 : Nat) 4 =
    none := by decide

example : discoveryEdges [fun x => (x + 1) % 5, fun x => (x + 4) % 5] [0, 1, 4, 2, 3] =
    some [(0, 0), (0, 1), (1, 0), (2, 1)] := by decide

example : discoveryEdges [] [0] = some [] := by decide

-- A later parent cannot justify an earlier child.
example : discoveryEdges [Nat.succ] [0, 2, 1] = none := by decide

end Canon
