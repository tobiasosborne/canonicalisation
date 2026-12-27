import Std

/-!
# Checking orbit discovery trees

The certificate carries only parent and generator indices. The checker recomputes
every state and tests every outgoing transition, including those absent from the tree.
-/

namespace Canon

variable {α : Type}

/-- Forward reachability by a finite word in the supplied generators. -/
inductive Reach (gs : List (α → α)) (root : α) : α → Prop where
  | refl : Reach gs root root
  | step {x : α} {g : α → α} : Reach gs root x → g ∈ gs → Reach gs root (g x)

/-- Index specification independent of replay. Edge `i` discovers state `i + 1`. -/
structure OrbitTree (gs : List (α → α)) (root : α) (edges : List (Nat × Nat))
    (xs : List α) : Prop where
  first : xs[0]? = some root
  nodup : xs.Nodup
  length : xs.length = edges.length + 1
  edge : ∀ i p k, edges[i]? = some (p, k) → p < i + 1 ∧
    ∃ x g, xs[p]? = some x ∧ gs[k]? = some g ∧ xs[i + 1]? = some (g x)

/-- Every supplied generator maps every listed state back into the list. -/
def OrbitClosed (gs : List (α → α)) (xs : List α) : Prop :=
  ∀ x ∈ xs, ∀ g ∈ gs, g x ∈ xs

private def replay [DecidableEq α] (gs : List (α → α)) :
    List (Nat × Nat) → List α → Option (List α)
  | [], seen => some seen
  | (p, k) :: es, seen => do
    let x ← seen[p]?
    let g ← gs[k]?
    let y := g x
    if y ∈ seen then none else replay gs es (seen ++ [y])

/-- Replay zero-based indices from the implicit root and check full closure.
Returns distinct states in discovery order, or `none` on any failed check. -/
def checkOrbit [DecidableEq α] (gs : List (α → α)) (root : α)
    (edges : List (Nat × Nat)) : Option (List α) :=
  (replay gs edges [root]).filter fun xs =>
    xs.all fun x => gs.all fun g => decide (g x ∈ xs)

private theorem prefix_lookup {seen xs : List α} {i : Nat} (h : seen <+: xs)
    (hi : i < seen.length) : xs[i]? = seen[i]? := by
  obtain ⟨suffix, rfl⟩ := h
  exact List.getElem?_append_left hi

private theorem prefix_snoc {seen xs : List α} {y : α} :
    seen ++ [y] <+: xs ↔ seen <+: xs ∧ xs[seen.length]? = some y := by
  constructor
  · intro h
    refine ⟨(List.prefix_append seen [y]).trans h, ?_⟩
    rw [prefix_lookup h (by simp : seen.length < (seen ++ [y]).length)]
    exact List.getElem?_concat_length
  · rintro ⟨⟨suffix, rfl⟩, hy⟩
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hy
    cases suffix with
    | nil => simp at hy
    | cons z zs =>
      simp at hy
      subst z
      exact ⟨zs, by simp⟩

private theorem nodup_snoc {seen : List α} {y : α} :
    (seen ++ [y]).Nodup ↔ seen.Nodup ∧ y ∉ seen := by
  simp [List.nodup_append]
  exact fun _ => ⟨fun h hy => h _ hy rfl, fun h _ hz eq => h (eq ▸ hz)⟩

variable [DecidableEq α] {gs : List (α → α)} {root : α} {edges : List (Nat × Nat)}
  {xs : List α}

/-- The starting prefix offsets every remaining edge's destination index. -/
private theorem replay_iff {seen : List α} (hd : seen.Nodup) :
    replay gs edges seen = some xs ↔
      seen <+: xs ∧ xs.Nodup ∧ xs.length = edges.length + seen.length ∧
      ∀ i p k, edges[i]? = some (p, k) → p < i + seen.length ∧
        ∃ x g, xs[p]? = some x ∧ gs[k]? = some g ∧ xs[i + seen.length]? = some (g x) := by
  induction edges generalizing seen with
  | nil =>
    simp only [replay, Option.some.injEq, List.length_nil, Nat.zero_add]
    constructor
    · rintro rfl
      exact ⟨List.prefix_refl _, hd, rfl, by simp⟩
    · rintro ⟨h, _, hl, _⟩
      exact h.eq_of_length hl.symm
  | cons e es ih =>
    obtain ⟨p, k⟩ := e
    simp only [replay, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_left_eq_some]
    constructor
    · rintro ⟨x, hp, g, hk, hnew, hr⟩
      obtain ⟨hpre, hxs, hl, he⟩ := (ih (nodup_snoc.mpr ⟨hd, hnew⟩)).mp hr
      obtain ⟨hsub, hchild⟩ := prefix_snoc.mp hpre
      refine ⟨hsub, hxs, by simpa [Nat.succ_add, ← Nat.add_assoc] using hl, ?_⟩
      intro i a b hab
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hab
        obtain ⟨rfl, rfl⟩ := hab
        rw [Nat.zero_add]
        obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hp
        exact ⟨hlt, x, g, (prefix_lookup hsub hlt).trans hp, hk, hchild⟩
      | succ i =>
        rw [List.getElem?_cons_succ] at hab
        simpa [Nat.succ_add, ← Nat.add_assoc] using he i a b hab
    · rintro ⟨hsub, hxs, hl, he⟩
      have h := he 0 p k rfl
      rw [Nat.zero_add] at h
      obtain ⟨hlt, x, g, hp, hk, hchild⟩ := h
      have hpre := prefix_snoc.mpr ⟨hsub, hchild⟩
      have hd' := hxs.sublist hpre.sublist
      refine ⟨x, (prefix_lookup hsub hlt).symm.trans hp, g, hk, (nodup_snoc.mp hd').2, ?_⟩
      refine (ih hd').mpr ⟨hpre, hxs, by simpa [Nat.succ_add, ← Nat.add_assoc] using hl, ?_⟩
      intro i a b hab
      simpa [Nat.succ_add, ← Nat.add_assoc] using he (i + 1) a b (by simpa using hab)

/-- Exact acceptance criterion, including the output's length and index provenance. -/
theorem checkOrbit_iff :
    checkOrbit gs root edges = some xs ↔ OrbitTree gs root edges xs ∧ OrbitClosed gs xs := by
  have hfirst : [root] <+: xs ↔ xs[0]? = some root := by
    simpa using (prefix_snoc (seen := []) (xs := xs) (y := root))
  rw [checkOrbit, Option.filter_eq_some_iff, replay_iff (by simp), hfirst]
  simp only [List.length_singleton, List.all_eq_true, decide_eq_true_eq, OrbitClosed]
  exact ⟨fun ⟨⟨hf, hd, hl, he⟩, hc⟩ => ⟨⟨hf, hd, hl, he⟩, hc⟩,
    fun ⟨ht, hc⟩ => ⟨⟨ht.first, ht.nodup, ht.length, ht.edge⟩, hc⟩⟩

/-- Any closed discovery tree is accepted in its specified order. -/
theorem checkOrbit_complete (ht : OrbitTree gs root edges xs)
    (hc : OrbitClosed gs xs) : checkOrbit gs root edges = some xs :=
  checkOrbit_iff.mpr ⟨ht, hc⟩

omit [DecidableEq α] in
/-- A tree alone witnesses reachability, even before testing closure. -/
theorem OrbitTree.reachable (ht : OrbitTree gs root edges xs) {x : α} (hx : x ∈ xs) :
    Reach gs root x := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
  clear hx
  induction i using Nat.strongRecOn generalizing x with
  | ind i ih =>
    cases i with
    | zero =>
      have h := Option.some.inj (hi.symm.trans ht.first)
      exact h.symm ▸ Reach.refl
    | succ i =>
      obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hi
      rw [ht.length] at hlt
      have hedge := List.getElem?_eq_getElem (Nat.lt_of_succ_lt_succ hlt)
      obtain ⟨hp, y, g, hy, hg, hchild⟩ := ht.edge i _ _ hedge
      have h := Option.some.inj (hi.symm.trans hchild)
      exact h.symm ▸ Reach.step (ih _ hp hy) (List.mem_of_getElem? hg)

/-- Acceptance proves that the list enumerates precisely the reachable states once each. -/
theorem checkOrbit_exact (h : checkOrbit gs root edges = some xs) :
    xs.Nodup ∧ ∀ x, x ∈ xs ↔ Reach gs root x := by
  obtain ⟨ht, hc⟩ := checkOrbit_iff.mp h
  refine ⟨ht.nodup, fun x => ⟨ht.reachable, ?_⟩⟩
  intro hx
  induction hx with
  | refl => exact List.mem_of_getElem? ht.first
  | step _ hg ih => exact hc _ ih _ hg

end Canon
