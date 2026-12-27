import Canon.Verify

/-!
# Existence of an accepted certificate

Every valid problem has a finite cover of its signed orbit. A tree can
grow by one fresh state whenever it is not closed. The resulting exact
orbit supplies the least word, its signs and the required indexed paths.
-/

namespace Canon
namespace Existence

private def words (m : Nat) : Nat → List Word
  | 0 => [[]]
  | n + 1 => (List.range m).flatMap fun a => (words m n).map (a :: ·)

private theorem words_length (m n : Nat) : (words m n).length = m ^ n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    simp only [words, List.length_flatMap, List.length_map, ih, List.map_const',
      List.sum_replicate_nat, List.length_range, Nat.pow_succ']

private theorem mem_words {n m : Nat} {w : Word} (h : ValidWord n m w) :
    w ∈ words m n := by
  obtain ⟨rfl, labels⟩ := h
  induction w with
  | nil => simp [words]
  | cons a w ih =>
    obtain ⟨ha, hw⟩ := List.forall_mem_cons.mp labels
    rw [List.length_cons, words]
    exact List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha, List.mem_map.mpr ⟨w, ih hw, rfl⟩⟩

/-- A finite upper bound independent of any orbit enumeration or certificate. -/
theorem reach_cover {p : Problem} (hp : p.Valid) :
    ∃ ys : List State, ys.length = 2 * p.m ^ p.n ∧ ∀ t, Reach p.steps p.root t → t ∈ ys := by
  let ws := words p.m p.n
  refine ⟨ws.map (·, false) ++ ws.map (·, true), ?_, ?_⟩
  · simp [ws, words_length, Nat.two_mul]
  · intro t ht
    have valid : ValidWord p.n p.m t.1 := by
      induction ht with
      | refl => exact hp.1
      | step _ hg ih =>
        obtain ⟨g, member, rfl⟩ := List.mem_map.mp hg
        exact (hp.2 g member).step_valid ih
    obtain ⟨w, b⟩ := t
    cases b
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨w, mem_words valid, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨w, mem_words valid, rfl⟩)

section Tree

variable {α : Type} {gs : List (α → α)} {root x : α} {g : α → α}
  {edges : List (Nat × Nat)} {xs ys : List α}

private theorem lookup_append {i : Nat} (h : xs[i]? = some x) :
    (xs ++ ys)[i]? = some x := by
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp h
  exact (List.getElem?_append_left lt).trans h

/-- A fresh successor can be added without invalidating earlier edge equations. -/
private theorem extend (tree : OrbitTree gs root edges xs) {p k : Nat}
    (hp : xs[p]? = some x) (hk : gs[k]? = some g) (fresh : g x ∉ xs) :
    OrbitTree gs root (edges ++ [(p, k)]) (xs ++ [g x]) := by
  refine ⟨lookup_append tree.first, ?_, by simp [tree.length], ?_⟩
  · refine List.nodup_append.mpr ⟨tree.nodup, by simp, ?_⟩
    intro a ha b hb
    obtain rfl := List.mem_singleton.mp hb
    exact fun eq => fresh (eq ▸ ha)
  · intro i a b he
    by_cases old : i < edges.length
    · rw [List.getElem?_append_left old] at he
      obtain ⟨lt, y, f, hy, hf, hz⟩ := tree.edge i a b he
      exact ⟨lt, y, f, lookup_append hy, hf, lookup_append hz⟩
    · obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp he
      simp only [List.length_append, List.length_singleton] at bound
      have last : i = edges.length := by omega
      subst i
      rw [List.getElem?_concat_length, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [← tree.length]
      obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hp
      exact ⟨lt, x, g, lookup_append hp, hk, List.getElem?_concat_length⟩

private theorem close [DecidableEq α] (cover : ∀ t, Reach gs root t → t ∈ ys)
    {edges : List (Nat × Nat)} {xs : List α} (tree : OrbitTree gs root edges xs) :
    ∃ es zs, OrbitTree gs root es zs ∧ OrbitClosed gs zs := by
  by_cases missing : ∃ x ∈ xs, ∃ g ∈ gs, g x ∉ xs
  · obtain ⟨x, hx, g, hg, fresh⟩ := missing
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hg
    have next := extend tree hp hk fresh
    exact close cover next
  · refine ⟨edges, xs, tree, ?_⟩
    intro x hx g hg
    exact Decidable.byContradiction fun fresh => missing ⟨x, hx, g, hg, fresh⟩
termination_by ys.length - xs.length
decreasing_by
  have sub : xs ++ [g x] ⊆ ys := fun {t} ht => cover t (next.reachable ht)
  have bound := next.nodup.length_le_of_subset sub
  simp only [List.length_append, List.length_singleton] at bound ⊢
  omega

/-- Any list covering forward reachability suffices. It may have repetitions
and unreachable entries. The discovered states themselves are distinct. -/
theorem closed_tree [DecidableEq α] (cover : ∀ t, Reach gs root t → t ∈ ys) :
    ∃ edges xs, OrbitTree gs root edges xs ∧ OrbitClosed gs xs :=
  close cover (edges := []) (xs := [root]) ⟨rfl, by simp, rfl, by simp⟩

private theorem follows_snoc {is : List Nat} {i : Nat} (h : Follows gs root is x)
    (hi : gs[i]? = some g) : Follows gs root (is ++ [i]) (g x) := by
  induction h with
  | nil => exact .cons hi (.nil _)
  | cons hj _ ih => exact .cons hj ih

/-- Replace each generator in a reachability derivation by an index in the list. -/
theorem follows_of_reach (h : Reach gs root x) : ∃ is, Follows gs root is x := by
  induction h with
  | refl => exact ⟨[], .nil _⟩
  | step _ hg ih =>
    obtain ⟨is, path⟩ := ih
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hg
    exact ⟨is ++ [i], follows_snoc path hi⟩

end Tree

variable {gs : List (State → State)} {root : State} {xs : List State}

private theorem sign_of_mem {w : Word} {b : Bool} (h : (w, b) ∈ xs) :
    ∃ s : Sign, ∀ c, (w, c) ∈ xs ↔ s.allows c = true := by
  by_cases pos : (w, false) ∈ xs
  · by_cases neg : (w, true) ∈ xs
    · exact ⟨.zero, by intro c; cases c <;> simp [Sign.allows, pos, neg]⟩
    · exact ⟨.positive, by intro c; cases c <;> simp [Sign.allows, pos, neg]⟩
  · have neg : (w, true) ∈ xs := by cases b <;> simp_all
    exact ⟨.negative, by intro c; cases c <;> simp [Sign.allows, pos, neg]⟩

/-- Minimize the word projection, then recover the full set of signs from the orbit. -/
theorem canonical_of_exact (exactOrbit : ∀ t, t ∈ xs ↔ Reach gs root t) :
    ∃ w s, Canonical gs root w s := by
  have hr : root ∈ xs := (exactOrbit root).mpr .refl
  have nonempty : xs.map Prod.fst ≠ [] :=
    List.ne_nil_of_mem (List.mem_map_of_mem hr)
  let w := (xs.map Prod.fst).min nonempty
  obtain ⟨⟨v, b⟩, hb, eq⟩ := List.mem_map.mp (List.min_mem nonempty)
  change v = w at eq
  subst v
  obtain ⟨s, signs⟩ := sign_of_mem hb
  refine ⟨w, s, ?_, fun c => (exactOrbit _).symm.trans (signs c)⟩
  intro t ht
  exact List.min_le_of_mem (List.mem_map_of_mem ((exactOrbit t).mpr ht))

/-- For cancellation, the primary witness is positive and the second is negative. -/
theorem claim_of_canonical {w : Word} {s : Sign} (h : Canonical gs root w s) :
    ∃ c : Claim, Witnesses gs root c ∧ c.image = w ∧ c.sign = s := by
  have primary := (h.2 (decide (s = .negative))).mpr (by cases s <;> rfl)
  obtain ⟨path, hp⟩ := follows_of_reach primary
  cases s with
  | positive => exact ⟨⟨w, .positive, path, none⟩, ⟨hp, trivial⟩, rfl, rfl⟩
  | negative => exact ⟨⟨w, .negative, path, none⟩, ⟨hp, trivial⟩, rfl, rfl⟩
  | zero =>
    obtain ⟨opposite, ho⟩ := follows_of_reach ((h.2 true).mpr rfl)
    exact ⟨⟨w, .zero, path, some opposite⟩, ⟨hp, ho⟩, rfl, rfl⟩

end Existence

/-- Every valid problem has a certificate accepted by the independent checker. -/
theorem verify_exists (p : Problem) (hp : p.Valid) :
    ∃ c : Certificate, verify p c = true := by
  obtain ⟨_, _, cover⟩ := Existence.reach_cover hp
  obtain ⟨edges, xs, tree, closed⟩ := Existence.closed_tree cover
  have exactOrbit := (checkOrbit_exact (checkOrbit_complete tree closed)).2
  obtain ⟨w, s, canonical⟩ := Existence.canonical_of_exact exactOrbit
  obtain ⟨claim, paths, rfl, rfl⟩ := Existence.claim_of_canonical canonical
  exact ⟨⟨edges, claim⟩, verify_iff.mpr ⟨hp, ⟨xs, tree, exactOrbit⟩, paths, canonical⟩⟩

end Canon
