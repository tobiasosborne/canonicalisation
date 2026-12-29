import Canon.Glued.Curvature

/-!
# Canonical order of a single quartic orbit

Read the component size and the complete row of incident multiplicities
at each vertex. Rows together with a deterministic slot wiring specify
a unique literal representative. The search compares all labellings, with
two shortcuts justified below.
-/

namespace Canon.Glued

open QuarticCheck Matching

variable {n : Nat} {M N : Matching n} {g : Move n}

namespace Order

abbrev Vertices (n : Nat) := List (Fin n)
abbrev Code := List (List Nat)
abbrev Matrix (n : Nat) := Vector (Vector Nat n) n

/-- Walks of length at most the supplied bound. -/
def reach (A : Matrix n) : Nat → Vector (Vector Bool n) n
  | 0 => tab fun v => tab fun w => v == w
  | k + 1 =>
    let prev := reach A k
    tab fun v => tab fun w => prev v w ||
      (List.finRange n).any fun u => A v u != 0 && prev u w

structure Data (n : Nat) where
  links : Matrix n
  size : Vector Nat n

def data (M : Matching n) : Data n :=
  let links := (whole M).profile.links
  let connected := reach links n
  ⟨links, tab fun v => ((List.finRange n).filter (connected v)).length⟩

theorem reach_maps {A B : Matrix n}
    (eq : ∀ v w, B (g.on v) (g.on w) = A v w) (k : Nat) (v w : Fin n) :
    reach B k (g.on v) (g.on w) = reach A k v w := by
  induction k generalizing v with
  | zero =>
    simp only [reach, tab_apply]
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact ⟨g.on_inj, congrArg _⟩)
  | succ k ih =>
    simp only [reach, tab_apply, ih]
    rw [← (finRange_perm (f := g.on) (fun _ _ => g.on_inj)).any_eq, List.any_map]
    simp only [Function.comp_def, eq, ih]

theorem links_maps (h : Maps g M N) (v w : Fin n) :
    (data N).links (g.on v) (g.on w) = (data M).links v w := by
  simp only [data, Frame.profile, tab_apply]
  exact Frame.incidence_maps (D := whole M) (E := whole N) h v w

theorem size_maps (h : Maps g M N) (v : Fin n) :
    (data N).size (g.on v) = (data M).size v := by
  simp only [data, tab_apply]
  rw [← ((finRange_perm (f := g.on) (fun _ _ => g.on_inj)).filter _).length_eq,
    List.filter_map, List.length_map]
  congr 2
  exact funext (reach_maps (links_maps h) n v)

def code (D : Data n) (vs : Vertices n) : Code :=
  vs.map fun v => D.size v :: vs.map (D.links v)

theorem code_maps (h : Maps g M N) (vs : Vertices n) :
    code (data N) (vs.map g.on) = code (data M) vs := by
  simp only [code, List.map_map, Function.comp_def, links_maps h, size_maps h]

/-- Recover the flag matching from the vertex rows alone, assigning slots to
neighbours in order. Both incident ends of a loop occurred on the diagonal. -/
def realise (n : Nat) (rows : Code) :=
  wire n <| (pairs n).map fun ⟨v,w⟩ =>
    let d := (((rows[v.val]?).getD [])[w.val + 1]?).getD 0
    if v = w then d / 2 else d

def standard (M : Matching n) := code (data M) (List.finRange n)

end Order

open Order

structure Canonical (M : Matching n) : Prop where
  wired : M.mate = Order.realise n (standard M)
  max : ∀ vs, vs.Perm (List.finRange n) → code (data M) vs ≤ standard M

theorem Canonical.unique (hm : Canonical M) (hn : Canonical N) (path : Maps g M N) : M = N := by
  have bound {K L : Matching n} {t : Move n} (h : Canonical L) (maps : Maps t K L) :
      standard K ≤ standard L := by
    have b := h.max _ (finRange_perm (f := t.on) (fun _ _ => t.on_inj))
    rw [code_maps maps] at b
    exact b
  have eq := List.le_antisymm (bound hn path) (bound hm path.inv)
  exact Matching.ext fun s => by rw [hm.wired, eq, ← hn.wired]

namespace Order

private theorem sorted_max {xs ys : List Nat} (perm : xs.Perm ys)
    (desc : ys.Pairwise (fun a b => a ≥ b)) : xs ≤ ys := by
  induction xs generalizing ys with
  | nil => exact List.nil_le _
  | cons a xs ih =>
    cases ys with
    | nil => exact False.elim (by simpa using perm.length_eq)
    | cons b ys =>
      have mem := perm.mem_iff.mp List.mem_cons_self
      rcases List.mem_cons.mp mem with e | e
      · subst b
        exact List.cons_le_cons_iff.mpr (.inr ⟨rfl, ih perm.cons_inv desc.tail⟩)
      · have ge := List.rel_of_pairwise_cons desc e
        rcases Nat.lt_or_eq_of_le ge with l | rfl
        · exact List.cons_le_cons_iff.mpr (.inl l)
        · exact List.cons_le_cons_iff.mpr (.inr ⟨rfl, ih perm.cons_inv desc.tail⟩)

private def desc (xs : List Nat) := xs.mergeSort fun a b => a ≥ b

private theorem desc_max {xs ys : List Nat} (perm : xs.Perm ys) : xs ≤ desc ys := by
  apply sorted_max (perm.trans (List.mergeSort_perm _ _).symm)
  have ok := List.pairwise_mergeSort (le := fun (a b : Nat) => decide (a ≥ b))
    (by simp; omega) (by simp; omega) ys
  simpa only [decide_eq_true_eq] using ok

private theorem append_le {a b : List Nat} (p : List Nat) (h : a ≤ b) : p ++ a ≤ p ++ b := by
  induction p with
  | nil => exact h
  | cons x xs ih => exact List.cons_le_cons_iff.mpr (.inr ⟨rfl, ih⟩)

private theorem map_le {α : Type} {f g : α → List Nat} (le : ∀ a, f a ≤ g a)
    (xs : List α) : xs.map f ≤ xs.map g := by
  induction xs with
  | nil => exact List.le_refl _
  | cons x xs ih =>
    apply List.cons_le_cons_iff.mpr
    by_cases h : f x < g x
    · exact .inl h
    · exact .inr ⟨List.le_antisymm (le x) h, ih⟩

/-- Independently sort each unknown row suffix in descending order. These
row optima need not be simultaneously attainable. -/
def upper (D : Data n) (p l : Vertices n) : Code :=
  p.map fun v => D.size v :: (p.map (D.links v) ++ desc (l.map (D.links v)))

theorem upper_bounds (D : Data n) (p : Vertices n) {l ys : Vertices n}
    (perm : ys.Perm l) : (code D (p ++ ys)).take p.length ≤ upper D p l := by
  rw [code, ← List.map_take, List.take_left]
  refine map_le (fun v => List.cons_le_cons_iff.mpr (.inr ⟨rfl, ?_⟩)) _
  rw [List.map_append]
  exact append_le _ (desc_max (perm.map _))

private theorem strict_prefix {a b : Code} {i : Nat} (h : a.take i < b.take i) : a < b := by
  induction i generalizing a b with
  | zero => exact False.elim (List.lt_irrefl [] h)
  | succ i ih =>
    cases a with
    | nil =>
      cases b
      · exact False.elim (List.lt_irrefl [] h)
      · exact List.Lex.nil
    | cons x xs =>
      cases b with
      | nil => exact False.elim (List.nil_le _ h)
      | cons y ys =>
        rcases List.cons_lt_cons_iff.mp h with l | ⟨rfl, tail⟩
        · exact List.cons_lt_cons_iff.mpr (.inl l)
        · exact List.cons_lt_cons_iff.mpr (.inr ⟨rfl, ih tail⟩)


/-- Reuse an earlier branch if a supplied symmetry fixes the prefix and
strictly decreases the next vertex. One witness suffices. -/
def reuse (S : List (Move n)) (p : Vertices n) (v : Fin n) : Bool :=
  S.any fun g => g.on v < v && p.all fun u => g.on u == u

def search (D : Data n) (S : List (Move n)) (ref : Code) :
    Nat → Vertices n → Vertices n → Bool
  | 0, p, _ => decide (code D p ≤ ref)
  | fuel + 1, p, l =>
    upper D p l < ref.take p.length ||
      l.all fun v => reuse S p v || search D S ref fuel (p ++ [v]) (l.erase v)

variable {S : List (Move n)} {p l ys : Vertices n} {ref : Code}

private theorem map_tail (g : Move n) (fixed : ∀ u ∈ p, g.on u = u)
    (all : (p ++ l).Perm (List.finRange n)) (perm : ys.Perm l) :
    (ys.map g.on).Perm l ∧ code (data M) (p ++ ys.map g.on) = code (data M) ((p ++ ys).map g.on) := by
  have eq : p.map g.on = p := by
    refine (List.map_congr_left (g := id) fixed).trans (List.map_id _)
  have byMap := ((((perm.append_left p).trans all).map g.on).trans
    (finRange_perm (fun _ _ => g.on_inj))).trans all.symm
  rw [List.map_append, eq] at byMap
  exact ⟨(List.perm_append_left_iff _).mp byMap, by rw [List.map_append, eq]⟩

private theorem skipped (inside : ∀ g ∈ S, Maps g M M)
    (all : (p ++ l).Perm (List.finRange n))
    (ok : ∀ v ∈ l, reuse S p v = false → ∀ zs, (v :: zs).Perm l →
      code (data M) (p ++ v :: zs) ≤ ref) (v : Fin n) (zs : Vertices n)
    (perm : (v :: zs).Perm l) : code (data M) (p ++ v :: zs) ≤ ref := by
  suffices bound : ∀ k (u : Fin n), u.val = k → ∀ tail, (u :: tail).Perm l →
      code (data M) (p ++ u :: tail) ≤ ref from bound _ v rfl zs perm
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro u e tail h
    cases t : reuse S p u with
    | false => exact ok u (h.mem_iff.mp List.mem_cons_self) t tail h
    | true =>
      simp only [reuse, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, beq_iff_eq] at t
      obtain ⟨g, hg, smaller, fixed⟩ := t
      obtain ⟨perm', eq⟩ := map_tail (M := M) g fixed all h
      rw [code_maps (inside g hg)] at eq
      rw [← eq]
      exact ih (g.on u).val (e ▸ Fin.lt_def.mp smaller) (g.on u) rfl (tail.map g.on) perm'

theorem search_sound {fuel : Nat} (inside : ∀ g ∈ S, Maps g M M)
    (len : l.length = fuel) (all : (p ++ l).Perm (List.finRange n))
    (ok : search (data M) S ref fuel p l = true) (perm : ys.Perm l) :
    code (data M) (p ++ ys) ≤ ref := by
  induction fuel generalizing p l ys with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero (perm.length_eq.trans len)
    rw [e, List.append_nil]
    exact of_decide_eq_true ok
  | succ fuel ih =>
    rw [search, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
    rcases ok with prune | step
    · exact List.le_of_lt (strict_prefix (List.lt_of_le_of_lt (upper_bounds _ _ perm) prune))
    cases ys with
    | nil => have := perm.length_eq; simp [len] at this
    | cons v zs =>
      refine skipped inside all ?_ v zs perm
      intro u hu no tail rest
      have sub := step u hu
      rw [no, Bool.false_or] at sub
      have ord := List.perm_cons_erase hu
      have eq := (rest.trans ord).cons_inv
      have complete : (p ++ [u] ++ l.erase u).Perm (List.finRange n) := by
        rw [List.append_assoc, List.singleton_append]
        exact (ord.symm.append_left p).trans all
      have len' : (l.erase u).length = fuel := by rw [List.length_erase_of_mem hu, len]; rfl
      simpa only [List.append_assoc, List.singleton_append] using ih len' complete sub eq

theorem search_complete {fuel : Nat} {D : Data n} (len : l.length = fuel)
    (bound : ∀ ys, ys.Perm l → code D (p ++ ys) ≤ ref) :
    search D S ref fuel p l = true := by
  induction fuel generalizing p l with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero len
    subst l
    rw [search, decide_eq_true_eq]
    simpa only [List.append_nil] using bound [] (List.Perm.refl _)
  | succ fuel ih =>
    rw [search, Bool.or_eq_true, List.all_eq_true]
    refine Or.inr fun v hv => Bool.or_eq_true_iff.mpr (.inr (ih ?_ ?_))
    · rw [List.length_erase_of_mem hv, len]; rfl
    · intro ys perm
      rw [List.append_assoc, List.singleton_append]
      exact bound _ ((perm.cons v).trans (List.perm_cons_erase hv).symm)

end Order

def canonicalCheck (M : Matching n) (S : List (Move n)) : Bool :=
  let D := data M
  let vs := List.finRange n
  let ref := code D vs
  M.mate == Order.realise n ref && search D S ref n [] vs

theorem canonical_sound {S : List (Move n)} (inside : ∀ g ∈ S, Maps g M M)
    (ok : canonicalCheck M S = true) : Canonical M := by
  rw [canonicalCheck, Bool.and_eq_true, beq_iff_eq] at ok
  exact ⟨ok.1, fun _ perm => search_sound inside List.length_finRange
    (p := []) (List.Perm.refl _) ok.2 perm⟩

theorem Canonical.accepts (h : Canonical M) (S : List (Move n)) :
    canonicalCheck M S = true := by
  rw [canonicalCheck, Bool.and_eq_true, beq_iff_eq]
  exact ⟨h.wired, search_complete List.length_finRange h.max⟩

end Canon.Glued
