import Canon.Verify

/-!
Sign ambiguity at the least word is equivalent to an odd stabiliser at the input.
The proof makes no assumption that the generator list contains inverses.
-/

namespace Canon

section
variable {α : Type} {gs : List (α → α)} {x y z : α}

theorem Reach.chain (h : Reach gs x y) (k : Reach gs y z) : Reach gs x z := by
  induction k with
  | refl => exact h
  | step _ hg ih => exact .step ih hg

/-- An injective self-map of a finite list of distinct states hits every state. -/
private theorem onto {xs : List α} {g : α → α} (d : xs.Nodup)
    (into : ∀ a ∈ xs, g a ∈ xs)
    (inj : ∀ a ∈ xs, ∀ b ∈ xs, g a = g b → a = b) (hy : y ∈ xs) :
    ∃ a ∈ xs, g a = y := by
  rw [← List.mem_map]
  apply Classical.byContradiction
  intro absent
  have images : (xs.map g).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun ha hb ne eq => ne (inj _ ha _ hb eq)) d
  have sub : xs.map g ⊆ xs := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact into a ha
  have bound := (List.nodup_cons.mpr ⟨absent, images⟩).length_le_of_subset
    (List.cons_subset.mpr ⟨hy, sub⟩)
  simp at bound
  omega

/-- In a finite closed orbit, every injective move can also be undone by forward moves. -/
theorem Reach.back {xs : List α} (d : xs.Nodup) (ex : ∀ a, a ∈ xs ↔ Reach gs x a)
    (injective : ∀ g ∈ gs, ∀ a ∈ xs, ∀ b ∈ xs, g a = g b → a = b)
    (h : Reach gs x y) : Reach gs y x := by
  classical
  induction h with
  | refl => exact .refl
  | @step u g hu hg ih =>
    let ys := xs.filter (fun a => decide (Reach gs (g u) a))
    have mem (a : α) : a ∈ ys ↔ a ∈ xs ∧ Reach gs (g u) a := by
      simp only [ys, List.mem_filter, decide_eq_true_eq]
    have into (a : α) (ha : a ∈ ys) : g a ∈ ys := by
      obtain ⟨hx, hy⟩ := (mem a).mp ha
      exact (mem _).mpr ⟨(ex _).mpr (.step ((ex _).mp hx) hg), .step hy hg⟩
    have incl : ys ⊆ xs := fun {a} ha => ((mem a).mp ha).1
    have hy := (mem _).mpr ⟨(ex _).mpr (.step hu hg), .refl⟩
    obtain ⟨a, ha, eq⟩ := onto (d.sublist (List.filter_sublist (l := xs)))
      into (fun a ha b hb => injective g hg a (incl ha) b (incl hb)) hy
    have au := injective g hg a (incl ha) u ((ex _).mpr hu) eq
    subst a
    exact ((mem _).mp ha).2.chain ih

end

def twist (b : Bool) (x : State) : State := (x.1, x.2 ^^ b)

def Sign.twistBy (s : Sign) (b : Bool) : Sign :=
  match s, b with
  | .positive, true => .negative
  | .negative, true => .positive
  | _, _ => s

variable {p : Problem} {c : Certificate} {x y : State}

theorem Problem.Valid.reachable (hv : p.Valid) (h : Reach p.steps p.root x) :
    ValidWord p.n p.m x.1 := by
  induction h with
  | refl => exact hv.1
  | step _ hg ih =>
    obtain ⟨g, gm, rfl⟩ := List.mem_map.mp hg
    exact (hv.2 g gm).step_valid ih

theorem Verified.returnPath (v : Verified p c) (h : Reach p.steps p.root x) :
    Reach p.steps x p.root := by
  obtain ⟨xs, tree, ex⟩ := v.coverage
  refine Reach.back tree.nodup ex ?_ h
  intro f hf a ha b hb
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  exact (v.valid.2 g hg).step_injective (v.valid.reachable ((ex a).mp ha))
    (v.valid.reachable ((ex b).mp hb))

theorem Reach.twisted {gs : List Generator} (b : Bool)
    (h : Reach (gs.map Generator.step) x y) :
    Reach (gs.map Generator.step) (twist b x) (twist b y) := by
  induction h with
  | refl => exact .refl
  | @step u f _ hf ih =>
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    have eq : twist b (g.step u) = g.step (twist b u) := by
      refine Prod.ext ?_ ?_
      · rfl
      change ((u.2 ^^ g.negative) ^^ b) = ((u.2 ^^ b) ^^ g.negative)
      cases b <;> cases u.2 <;> cases g.negative <;> rfl
    rw [eq]
    exact .step ih (List.mem_map.mpr ⟨g, hg, rfl⟩)

/-- Resetting a reachable signed state to positive preserves the image, twisting the sign. -/
theorem Verified.reroot (v : Verified p c) {w : Word} {b : Bool}
    (h : Reach p.steps p.root (w, b)) :
    Canonical p.steps (w, false) c.claim.image (c.claim.sign.twistBy b) := by
  have equiv (a : State) : Reach p.steps (w, false) a ↔ Reach p.steps p.root (twist b a) := by
    constructor
    · intro ha
      have ht := Reach.twisted b ha
      have eq : twist b (w, false) = (w, b) := by cases b <;> rfl
      rw [eq] at ht
      exact h.chain ht
    · intro ha
      have ht := Reach.twisted b ((v.returnPath h).chain ha)
      have eq : twist b (w, b) = (w, false) := by cases b <;> rfl
      have inv : twist b (twist b a) = a := by
        rcases a with ⟨_, s⟩
        cases b <;> cases s <;> rfl
      rw [eq, inv] at ht
      exact ht
  refine ⟨fun a ha => v.answer.1 (twist b a) ((equiv _).mp ha), ?_⟩
  intro s
  rw [equiv, twist, v.answer.2]
  cases c.claim.sign <;> cases s <;> cases b <;> rfl

/-- The checked image is a complete invariant for the unsigned orbit.
Sign ambiguity is recorded separately, so a zero keeps its structural image. -/
theorem Verified.same_image_iff {q : Problem} {d : Certificate}
    (v : Verified p c) (u : Verified q d) (same : q.generators = p.generators) :
    c.claim.image = d.claim.image ↔ ∃ b, Reach p.steps p.root (q.input, b) := by
  have steps : q.steps = p.steps := congrArg (List.map Generator.step) same
  constructor
  · intro eq
    obtain ⟨b, hb⟩ := v.answer.attained
    obtain ⟨a, ha⟩ := u.answer.attained
    have back := u.returnPath ha
    rw [steps, ← eq] at back
    have ht := Reach.twisted (a ^^ b) back
    have cancel : twist (a ^^ b) (c.claim.image, a) = (c.claim.image, b) := by
      cases a <;> cases b <;> rfl
    rw [cancel] at ht
    exact ⟨a ^^ b, hb.chain (by simpa [twist, Problem.root, Problem.steps] using ht)⟩
  · rintro ⟨b, hb⟩
    have answer := u.answer
    rw [steps] at answer
    exact ((v.reroot hb).unique answer).1

/-- An accepted zero is equivalent to an actual negative loop, including for empty words. -/
theorem Verified.zero_iff (v : Verified p c) :
    c.claim.sign = .zero ↔ Reach p.steps p.root (p.input, true) := by
  constructor
  · intro hz
    have hp := (v.answer.2 false).mpr (by rw [hz]; rfl)
    have hn := (v.answer.2 true).mpr (by rw [hz]; rfl)
    exact hn.chain (Reach.twisted true (v.returnPath hp))
  · intro loop
    have eq := (v.answer.unique (v.reroot loop)).2
    revert eq
    cases c.claim.sign <;> simp [Sign.twistBy]

/-- Every sign-compatible interpretation without two-torsion vanishes on a certified zero. -/
theorem Verified.zero_value {R : Type} [Neg R] [Zero R] (v : Verified p c)
    (value : State → R)
    (flip : ∀ w, value (w, true) = -value (w, false))
    (compatible : ∀ s, ValidWord p.n p.m s.1 →
      ∀ g ∈ p.generators, value (g.step s) = value s)
    (cancel : ∀ a : R, -a = a → a = 0)
    (zero : c.claim.sign = .zero) : value p.root = 0 := by
  have invariant {s : State} (h : Reach p.steps p.root s) : value s = value p.root := by
    induction h with
    | refl => rfl
    | step hx hg ih =>
      obtain ⟨g, gm, rfl⟩ := List.mem_map.mp hg
      exact (compatible _ (v.valid.reachable hx) g gm).trans ih
  exact cancel _ ((flip _).symm.trans (invariant (v.zero_iff.mp zero)))

end Canon
