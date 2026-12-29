import Canon.QEDCountsConnected

/-!
# Bridges, branches and tadpoles

A cut is `Single` if exactly one edge crosses it, so that this edge is a
bridge of a connected graph. The union of all single cuts that contain a point
and avoid the root is its `branch`.

* `Net.uncross` says that two overlapping single cuts have a single union.
* `Net.branch_single` and `Net.branch_eq` show that the branches are single
  cuts and divide the points outside the block of the root.
* `Net.block_iff` says that no bridge separates the points of that block.
* `Contraction.photon_of_legless` says that a branch without external legs
  hangs on a photon, and `Contraction.no_tadpole` that it does not exist if
  every closed fermion loop is even.
-/

namespace Canon.QEDCounts

open CycleSymmetry (Bij Size)
open QuarticCounts

variable {N E : Type}

/-- A graph with parallel edges. An edge may be listed more than once, and
`twin` relates the entries that stand for the same edge. -/
structure Net (N E : Type) where
  source : E → N
  target : E → N
  twin : Setoid E

namespace Net

variable (g : Net N E)

/-- The ends of an edge are on different sides. -/
def Crosses (S : N → Bool) (e : E) : Prop := S (g.source e) ≠ S (g.target e)

def Connected : Prop := ∀ S : N → Bool, (∀ e, ¬g.Crosses S e) → ∃ b, ∀ n, S n = b

/-- Exactly one edge crosses the cut. -/
def Single (S : N → Bool) : Prop :=
  ∃ e, g.Crosses S e ∧ ∀ e', g.Crosses S e' → g.twin.r e e'

variable {g}

theorem Connected.crosses (conn : g.Connected) {S : N → Bool} {m n : N} (hm : S m = true)
    (hn : S n = false) : ∃ e, g.Crosses S e := by
  apply Classical.byContradiction
  intro none'
  obtain ⟨b, const⟩ := conn S fun e h => none' ⟨e, h⟩
  exact absurd ((hm.symm.trans (const m)).trans ((const n).symm.trans hn)) (by simp)

theorem Single.flip {S : N → Bool} (h : g.Single S) : g.Single fun n => !S n := by
  have same (e : E) : g.Crosses (fun n => !S n) e ↔ g.Crosses S e :=
    not_congr ⟨fun h => by simpa using h, fun h => by simp [h]⟩
  obtain ⟨e, cross, only⟩ := h
  exact ⟨e, (same e).mpr cross, fun e' h => only e' ((same e').mp h)⟩

/-- **Uncrossing.** If two single cuts share a point and both avoid another one,
their union is single. -/
theorem uncross (conn : g.Connected) (twins : ∀ {e e'}, g.twin.r e e' → ∀ S, g.Crosses S e →
    g.Crosses S e') {S T : N → Bool} (hS : g.Single S) (hT : g.Single T) {m r : N}
    (mS : S m = true) (mT : T m = true) (rS : S r = false) (rT : T r = false) :
    g.Single fun n => S n || T n := by
  obtain ⟨e, eS, onlyS⟩ := hS
  obtain ⟨e', eT, onlyT⟩ := hT
  obtain ⟨f, fU⟩ := conn.crosses (S := fun n => S n || T n) (m := m) (n := r) (by simp [mS])
    (by simp [rS, rT])
  obtain ⟨c, cM⟩ := conn.crosses (S := fun n => S n && T n) (m := m) (n := r) (by simp [mS, mT])
    (by simp [rS])
  have either (e : E) (h : g.Crosses (fun n => S n || T n) e) : g.Crosses S e ∨ g.Crosses T e := by
    apply Classical.byContradiction
    intro h'
    simp only [Crosses, ne_eq, not_or, Classical.not_not] at h h'
    exact h (by rw [h'.1, h'.2])
  have common (e : E) (h : g.Crosses (fun n => S n && T n) e) : g.Crosses S e ∨ g.Crosses T e := by
    apply Classical.byContradiction
    intro h'
    simp only [Crosses, ne_eq, not_or, Classical.not_not] at h h'
    exact h (by rw [h'.1, h'.2])
  -- An edge that crosses the union but only one cut does not cross the intersection.
  have split (e : E) (h : g.Crosses (fun n => S n || T n) e)
      (one : ¬(g.Crosses S e ∧ g.Crosses T e)) : ¬g.Crosses (fun n => S n && T n) e := by
    simp only [Crosses, ne_eq] at h one ⊢
    revert h one
    cases S (g.source e) <;> cases S (g.target e) <;> cases T (g.source e) <;>
      cases T (g.target e) <;> simp
  refine ⟨f, fU, fun f' fU' => ?_⟩
  by_cases same : g.twin.r e e'
  · have all (e₁ : E) (h : g.Crosses S e₁ ∨ g.Crosses T e₁) : g.twin.r e e₁ :=
      h.elim (onlyS e₁) fun h => g.twin.trans same (onlyT e₁ h)
    exact g.twin.trans (g.twin.symm (all f (either f fU))) (all f' (either f' fU'))
  · have eT' : ¬g.Crosses T e := fun h => same (g.twin.symm (onlyT e h))
    have eS' : ¬g.Crosses S e' := fun h => same (onlyS e' h)
    -- Otherwise both edges cross the union and nothing crosses the intersection.
    have clash (a b : E) (ha : g.Crosses S a) (hb : g.Crosses T b)
        (aU : g.Crosses (fun n => S n || T n) a) (bU : g.Crosses (fun n => S n || T n) b) : False := by
      have eU := twins (g.twin.symm (onlyS a ha)) _ aU
      have eU' := twins (g.twin.symm (onlyT b hb)) _ bU
      rcases common c cM with h | h
      · exact split e eU (fun h => eT' h.2) (twins (g.twin.symm (onlyS c h)) _ cM)
      · exact split e' eU' (fun h => eS' h.1) (twins (g.twin.symm (onlyT c h)) _ cM)
    rcases either f fU with h | h <;> rcases either f' fU' with h' | h'
    · exact g.twin.trans (g.twin.symm (onlyS f h)) (onlyS f' h')
    · exact (clash f f' h h' fU fU').elim
    · exact (clash f' f h' h fU' fU).elim
    · exact g.twin.trans (g.twin.symm (onlyT f h)) (onlyT f' h')

/-! ## Branches -/

/-- Some bridge separates `n` from the root `r`. -/
def Hangs (g : Net N E) (r n : N) : Prop := ∃ S, g.Single S ∧ S r = false ∧ S n = true

open Classical in
/-- Everything that a bridge can separate from the root together with `n`. -/
noncomputable def branch (g : Net N E) (r n : N) : N → Bool := fun m =>
  decide (∃ S, g.Single S ∧ S r = false ∧ S n = true ∧ S m = true)

open Classical in
theorem mem_branch {r n m : N} :
    g.branch r n m = true ↔ ∃ S, g.Single S ∧ S r = false ∧ S n = true ∧ S m = true :=
  decide_eq_true_iff

/-- A branch is attached by a single edge. -/
theorem branch_single [Listed N] (conn : g.Connected) (twins : ∀ {e e'}, g.twin.r e e' → ∀ S,
    g.Crosses S e → g.Crosses S e') {r n : N} (h : g.Hangs r n) :
    g.Single (g.branch r n) ∧ g.branch r n r = false ∧ g.branch r n n = true := by
  classical
  obtain ⟨l, _, mem⟩ := (inferInstance : Listed (N → Bool)).exists_list
  obtain ⟨S₀, first, avoid, meet⟩ := h
  -- Take the union with one candidate after the other.
  have step : ∀ l : List (N → Bool), ∃ U, (g.Single U ∧ U r = false ∧ U n = true) ∧ ∀ m,
      U m = true ↔ S₀ m = true ∨ ∃ S ∈ l, g.Single S ∧ S r = false ∧ S n = true ∧ S m = true := by
    intro l
    induction l with
    | nil => exact ⟨S₀, ⟨first, avoid, meet⟩, by simp⟩
    | cons S l ih =>
      obtain ⟨U, ⟨single, hr, hn⟩, spec⟩ := ih
      by_cases c : g.Single S ∧ S r = false ∧ S n = true
      · refine ⟨fun m => S m || U m,
          ⟨uncross conn twins c.1 single c.2.2 hn c.2.1 hr, by simp [c.2.1, hr], by simp [hn]⟩,
          fun m => ?_⟩
        rw [Bool.or_eq_true, spec]
        constructor
        · rintro (h | h | ⟨T, hT, h⟩)
          · exact .inr ⟨S, .head _, c.1, c.2.1, c.2.2, h⟩
          · exact .inl h
          · exact .inr ⟨T, .tail _ hT, h⟩
        · rintro (h | ⟨T, hT, h⟩)
          · exact .inr (.inl h)
          · rcases List.mem_cons.mp hT with rfl | hT
            · exact .inl h.2.2.2
            · exact .inr (.inr ⟨T, hT, h⟩)
      · refine ⟨U, ⟨single, hr, hn⟩, fun m => (spec m).trans ?_⟩
        constructor
        · rintro (h | ⟨T, hT, h⟩)
          · exact .inl h
          · exact .inr ⟨T, .tail _ hT, h⟩
        · rintro (h | ⟨T, hT, h⟩)
          · exact .inl h
          · rcases List.mem_cons.mp hT with rfl | hT
            · exact absurd ⟨h.1, h.2.1, h.2.2.1⟩ c
            · exact .inr ⟨T, hT, h⟩
  obtain ⟨U, props, spec⟩ := step l
  have : g.branch r n = U := funext fun m => by
    rw [Bool.eq_iff_iff, mem_branch, spec]
    constructor
    · rintro ⟨S, h⟩
      exact .inr ⟨S, mem S, h⟩
    · rintro (h | ⟨S, _, h⟩)
      · exact ⟨S₀, first, avoid, meet, h⟩
      · exact ⟨S, h⟩
  rwa [this]

/-- Two branches are equal or disjoint. -/
theorem branch_eq [Listed N] (conn : g.Connected) (twins : ∀ {e e'}, g.twin.r e e' → ∀ S,
    g.Crosses S e → g.Crosses S e') {r n m : N} (h : g.branch r n m = true) :
    g.branch r m = g.branch r n := by
  obtain ⟨S, single, avoid, hn, hm⟩ := mem_branch.mp h
  have bn := branch_single conn twins ⟨S, single, avoid, hn⟩
  have bm := branch_single conn twins ⟨S, single, avoid, hm⟩
  have back : g.branch r m n = true := mem_branch.mpr ⟨S, single, avoid, hm, hn⟩
  funext x
  rw [Bool.eq_iff_iff]
  exact ⟨fun hx => mem_branch.mpr ⟨_, bm.1, bm.2.1, back, hx⟩,
    fun hx => mem_branch.mpr ⟨_, bn.1, bn.2.1, h, hx⟩⟩

/-- The points outside every branch are those that no bridge separates from
the root, in either direction. -/
theorem block_iff {r n : N} : ¬g.Hangs r n ↔ ∀ S, g.Single S → S n = S r := by
  constructor
  · intro h S single
    apply Classical.byContradiction
    intro ne
    cases hr : S r with
    | false => exact h ⟨S, single, hr, by simpa [hr] using ne⟩
    | true => exact h ⟨_, single.flip, by simp [hr], by simpa [hr] using ne⟩
  · rintro h ⟨S, single, hr, hn⟩
    exact absurd ((h S single).symm.trans hn) (by simp [hr])

end Net

/-! ## The graph of a contraction -/

variable {A V I O P : Type} {k : Nat}

/-- The node at the incoming end of a fermion edge. -/
def into : V ⊕ O → Node V I O P := Sum.elim (fun v => .inl (.inl v)) fun o => .inr (.inl o)

/-- The node at the end of a photon edge. -/
def tip : V ⊕ P → Node V I O P := Sum.elim (fun v => .inl (.inl v)) fun p => .inr (.inr p)

namespace Contraction

/-- Fermion edges are listed once and photon edges from both ends. -/
def net (d : Contraction k V I O P) : Net (Node V I O P) ((V ⊕ I) ⊕ (V ⊕ P)) where
  source := Sum.elim .inl tip
  target := Sum.elim (fun x => into (d.flow.next x)) fun y => tip (d.mate.mate y)
  twin :=
    { r := fun
        | .inl x, .inl y => x = y
        | .inr x, .inr y => y = x ∨ y = d.mate.mate x
        | _, _ => False
      iseqv :=
        { refl := fun e => by cases e <;> simp
          symm := fun {e f} h => by
            cases e <;> cases f <;> simp only at h ⊢
            · exact h.symm
            · rcases h with rfl | rfl
              · exact .inl rfl
              · exact .inr (d.mate.invol _).symm
          trans := fun {e f g} h h' => by
            cases e <;> cases f <;> cases g <;> simp only at h h' ⊢
            · exact h.trans h'
            · rcases h with rfl | rfl <;> rcases h' with rfl | rfl
              · exact .inl rfl
              · exact .inr rfl
              · exact .inr rfl
              · exact .inl (d.mate.invol _) } }

variable (d : Contraction k V I O P)

theorem net_twin {e e' : (V ⊕ I) ⊕ (V ⊕ P)} (h : d.net.twin.r e e') (S : Node V I O P → Bool)
    (c : d.net.Crosses S e) : d.net.Crosses S e' := by
  match e, e', h with
  | .inl x, .inl _, h => exact (show x = _ from h) ▸ c
  | .inr y, .inr z, h =>
    rcases (show z = y ∨ z = d.mate.mate y from h) with rfl | rfl
    · exact c
    · intro e
      refine c ?_
      show S (tip y) = S (tip (d.mate.mate y))
      have : S (tip (d.mate.mate y)) = S (tip (d.mate.mate (d.mate.mate y))) := e
      rw [this, d.mate.invol]

private theorem side_into (S : Cut V I O P) (x : V ⊕ O) :
    S.side (into x) = Sum.elim S.vertex S.sink x := by cases x <;> rfl

private theorem side_tip (S : Cut V I O P) (y : V ⊕ P) :
    S.side (tip y) = Sum.elim S.vertex S.photon y := by cases y <;> rfl

theorem closed_iff (S : Cut V I O P) : d.Closed S ↔ ∀ e, ¬d.net.Crosses S.side e := by
  constructor
  · rintro ⟨next, mate⟩ (x | y) c
    · exact c ((next x).symm.trans (side_into S _).symm)
    · exact c ((side_tip S y).trans ((mate y).symm.trans (side_tip S _).symm))
  · intro h
    constructor
    · intro x
      rw [← side_into]
      exact (Classical.not_not.mp (h (.inl x))).symm
    · intro y
      rw [← side_tip, ← side_tip]
      exact (Classical.not_not.mp (h (.inr y))).symm

theorem connected_iff : d.Connected ↔ d.net.Connected := by
  constructor
  · intro h S none'
    let T : Cut V I O P := ⟨fun v => S (.inl (.inl v)), fun i => S (.inl (.inr i)),
      fun o => S (.inr (.inl o)), fun p => S (.inr (.inr p))⟩
    have same : T.side = S := funext fun n => by rcases n with (_ | _) | (_ | _) <;> rfl
    obtain ⟨b, const⟩ := h T ((d.closed_iff T).mpr (by rwa [same]))
    exact ⟨b, fun n => by rw [← same]; exact const n⟩
  · intro h S closed
    exact h S.side ((d.closed_iff S).mp closed)

/-! ### Proper diagrams -/

/-- An edge between two vertices. The other edges are external legs. -/
def Internal (e : (V ⊕ I) ⊕ (V ⊕ P)) : Prop :=
  ∃ v w : V, d.net.source e = .inl (.inl v) ∧ d.net.target e = .inl (.inl w)

/-- A proper diagram is connected and no internal edge is a bridge. -/
def Proper : Prop := d.Connected ∧ ∀ S e, d.net.Crosses S e →
  (∀ e', d.net.Crosses S e' → d.net.twin.r e e') → ¬d.Internal e

variable {d}

private theorem ends_twin {e e' : (V ⊕ I) ⊕ (V ⊕ P)} (h : d.net.twin.r e e') :
    (d.net.source e' = d.net.source e ∧ d.net.target e' = d.net.target e) ∨
      (d.net.source e' = d.net.target e ∧ d.net.target e' = d.net.source e) := by
  match e, e', h with
  | .inl x, .inl _, h => exact (show x = _ from h) ▸ .inl ⟨rfl, rfl⟩
  | .inr y, .inr z, h =>
    rcases (show z = y ∨ z = d.mate.mate y from h) with rfl | rfl
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, congrArg tip (d.mate.invol y)⟩

/-- An external leg has one edge. -/
private theorem once {l : Node V I O P} (leg : ∀ v, l ≠ .inl (.inl v)) {e e' : (V ⊕ I) ⊕ (V ⊕ P)}
    (h : d.net.source e = l ∨ d.net.target e = l) (h' : d.net.source e' = l ∨ d.net.target e' = l) :
    d.net.twin.r e e' := by
  have hit {x : V ⊕ I} (h : (.inl x : Node V I O P) = l ∨ into (d.flow.next x) = l) :
      (∃ i, l = .inl (.inr i) ∧ x = .inr i) ∨ ∃ o, l = .inr (.inl o) ∧ d.flow.next x = .inr o := by
    rcases h with h | h
    · rcases x with v | i
      · exact absurd h.symm (leg v)
      · exact .inl ⟨i, h.symm, rfl⟩
    · cases e : d.flow.next x with
      | inl v => rw [e] at h; exact absurd h.symm (leg v)
      | inr o => rw [e] at h; exact .inr ⟨o, h.symm, rfl⟩
  have touch {y : V ⊕ P} (h : tip y = l ∨ tip (d.mate.mate y) = l) :
      ∃ p, l = .inr (.inr p) ∧ (y = .inr p ∨ d.mate.mate y = .inr p) := by
    rcases h with h | h
    · rcases y with v | p
      · exact absurd h.symm (leg v)
      · exact ⟨p, h.symm, .inl rfl⟩
    · cases e : d.mate.mate y with
      | inl v => rw [e] at h; exact absurd h.symm (leg v)
      | inr p => rw [e] at h; exact ⟨p, h.symm, .inr rfl⟩
  match e, e' with
  | .inl x, .inl x' =>
    show x = x'
    rcases hit h with ⟨i, rfl, rfl⟩ | ⟨o, rfl, a⟩ <;> rcases hit h' with ⟨j, b, rfl⟩ | ⟨o', b, c⟩ <;>
      cases b
    · rfl
    · exact d.flow.next.inj (a.trans c.symm)
  | .inl x, .inr y =>
    obtain ⟨p, rfl, _⟩ := touch h'
    rcases hit h with ⟨_, b, _⟩ | ⟨_, b, _⟩ <;> cases b
  | .inr y, .inl x =>
    obtain ⟨p, rfl, _⟩ := touch h
    rcases hit h' with ⟨_, b, _⟩ | ⟨_, b, _⟩ <;> cases b
  | .inr y, .inr z =>
    show z = y ∨ z = d.mate.mate y
    obtain ⟨p, rfl, a⟩ := touch h
    obtain ⟨q, b, c⟩ := touch h'
    cases b
    rcases a with a | a <;> rcases c with c | c
    · exact .inl (c.trans a.symm)
    · exact .inr (by rw [a, ← c, d.mate.invol])
    · exact .inr (c.trans a.symm)
    · exact .inl (d.mate.mate_inj (c.trans a.symm))

/-- If the only crossing edge is an external leg, nothing else is separated. -/
private theorem leg_alone (conn : d.net.Connected) {S : Node V I O P → Bool} {e : (V ⊕ I) ⊕ (V ⊕ P)}
    (cross : d.net.Crosses S e) (only : ∀ e', d.net.Crosses S e' → d.net.twin.r e e')
    (external : ¬d.Internal e) (v w : V) : S (.inl (.inl v)) = S (.inl (.inl w)) := by
  classical
  obtain ⟨l, q, ends, leg⟩ : ∃ l q, ((d.net.source e = l ∧ d.net.target e = q) ∨
      (d.net.source e = q ∧ d.net.target e = l)) ∧ ∀ v, l ≠ .inl (.inl v) := by
    apply Classical.byContradiction
    intro none'
    have vertex (l q) (ends : (d.net.source e = l ∧ d.net.target e = q) ∨
        (d.net.source e = q ∧ d.net.target e = l)) : ∃ v, l = .inl (.inl v) := by
      apply Classical.byContradiction
      exact fun h => none' ⟨l, q, ends, fun v h' => h ⟨v, h'⟩⟩
    obtain ⟨v, hv⟩ := vertex _ _ (.inl ⟨rfl, rfl⟩)
    obtain ⟨w, hw⟩ := vertex _ _ (.inr ⟨rfl, rfl⟩)
    exact external ⟨v, w, hv, hw⟩
  have apart : q ≠ l := by
    rintro rfl
    rcases ends with ⟨h, h'⟩ | ⟨h, h'⟩ <;> exact cross (by rw [h, h'])
  have incident : d.net.source e = l ∨ d.net.target e = l := ends.imp And.left And.right
  -- Move the leg to the side of its neighbour. Then nothing crosses.
  obtain ⟨c, const⟩ := conn (fun n => if n = l then S q else S n) fun e' h => by
    by_cases t : d.net.twin.r e e'
    · refine h ?_
      rcases ends with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases ends_twin t with ⟨a', b'⟩ | ⟨a', b'⟩ <;>
        simp [a, b, a', b', apart]
    · have s : d.net.source e' ≠ l := fun h => t (once leg incident (.inl h))
      have s' : d.net.target e' ≠ l := fun h => t (once leg incident (.inr h))
      simp only [Net.Crosses, ite_eq_right s, ite_eq_right s'] at h
      exact t (only e' h)
  have hv := const (.inl (.inl v))
  have hw := const (.inl (.inl w))
  rw [ite_eq_right (leg v).symm] at hv
  rw [ite_eq_right (leg w).symm] at hw
  rw [hv, hw]

/-- **Proper diagrams.** A connected diagram is proper if no bridge separates any
vertex from a fixed one. -/
theorem proper_iff (conn : d.Connected) (r : V) :
    d.Proper ↔ ∀ v : V, ¬d.net.Hangs (.inl (.inl r)) (.inl (.inl v)) := by
  constructor
  · rintro ⟨_, proper⟩ v ⟨S, ⟨e, cross, only⟩, hr, hv⟩
    have := leg_alone ((d.connected_iff).mp conn) cross only (proper S e cross only) r v
    rw [hr, hv] at this
    cases this
  · intro h
    refine ⟨conn, fun S e cross only ⟨v, w, hv, hw⟩ => ?_⟩
    have same := Net.block_iff.mp (h v) S ⟨e, cross, only⟩
    have same' := Net.block_iff.mp (h w) S ⟨e, cross, only⟩
    exact cross (by rw [hv, hw, same, same'])

/-! ### Branches without external legs -/

/-- No external leg lies on the marked side. -/
def Legless (S : Node V I O P → Bool) : Prop :=
  (∀ i, S (.inl (.inr i)) = false) ∧ ∀ l, S (.inr l) = false

variable [Listed V] [Listed I] [Listed O]

/-- **Charge conservation.** A bridge to a part without external legs is a photon. -/
theorem photon_of_legless {S : Node V I O P → Bool} (legless : Legless S)
    {e : (V ⊕ I) ⊕ (V ⊕ P)} (cross : d.net.Crosses S e)
    (only : ∀ e', d.net.Crosses S e' → d.net.twin.r e e') : ∃ y, e = .inr y := by
  match e with
  | .inr y => exact ⟨y, rfl⟩
  | .inl x =>
    exfalso
    -- As many edges leave the marked vertices as arrive there.
    let out (z : V ⊕ I) : Int := if S (.inl z) = true then 1 else 0
    let arrive (z : V ⊕ O) : Int := if S (into z) = true then 1 else 0
    have balance : total out = total arrive := by
      have a := total_sum out
      have b := total_sum arrive
      have none₁ : (total fun i => out (.inr i)) = 0 :=
        (total_congr fun i => by simp [out, legless.1 i]).trans total_zero
      have none₂ : (total fun o => arrive (.inr o)) = 0 :=
        (total_congr fun o => by simp [arrive, into, legless.2 (.inl o)]).trans total_zero
      rw [a, b, none₁, none₂]
      rfl
    have along : (total fun z => arrive (d.flow.next z)) = total arrive := total_bij d.flow.next arrive
    have one : (total fun z => out z + -1 * arrive (d.flow.next z)) =
        out x + -1 * arrive (d.flow.next x) := total_single x _ fun z ne => by
      have : S (.inl z) = S (into (d.flow.next z)) :=
        Classical.not_not.mp fun c => ne (show x = z from only (.inl z) c).symm
      simp only [out, arrive, this]
      omega
    rw [total_add, total_mul, along, balance] at one
    have : S (.inl x) ≠ S (into (d.flow.next x)) := cross
    simp only [out, arrive] at one
    revert this one
    cases S (.inl x) <;> cases S (into (d.flow.next x)) <;> simp <;> omega

/-- A set with a matching has an even number of members. -/
theorem even_of_matching {n : Nat} [Listed A] (m : Matching A) (size : Size A n) : n % 2 = 0 := by
  have odd (j : Nat) : photons (2 * j + 1) 0 = 0 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega, photons, ih, Int.mul_zero]
  apply Classical.byContradiction
  intro h
  obtain ⟨e⟩ := size
  have zero : photons n 0 = 0 := by
    rw [show n = 2 * (n / 2) + 1 by omega]
    exact odd _
  obtain ⟨f⟩ : Size { m : Matching (Fin n ⊕ Fin 0) // Attached m } 0 :=
    card_size.mp ((photon_card n 0).trans zero)
  have join : Bij A (Fin n ⊕ Fin 0) := e.trans
    ⟨.inl, Sum.elim id (·.elim0), fun _ => rfl, fun x => by
      cases x with
      | inl i => rfl
      | inr i => exact i.elim0⟩
  exact (f ⟨m.map join, fun p => p.elim0⟩).elim0

/-- **Tadpoles.** If every closed fermion loop is even, a bridge cannot split off
a part without external legs. -/
theorem no_tadpole (allowed : d.Allowed .furry) {S : Node V I O P → Bool} (legless : Legless S) :
    ¬d.net.Single S := by
  classical
  rintro ⟨e, cross, only⟩
  obtain ⟨y, rfl⟩ := photon_of_legless legless cross only
  -- Name the end of the bridge on the marked side.
  obtain ⟨v₀, inner, outer, only⟩ : ∃ v₀, S (.inl (.inl v₀)) = true ∧
      S (tip (d.mate.mate (.inl v₀))) = false ∧
        ∀ e', d.net.Crosses S e' → d.net.twin.r (.inr (.inl v₀)) e' := by
    have from' (y : V ⊕ P) (h : S (tip y) = true) (h' : S (tip (d.mate.mate y)) = false)
        (only : ∀ e', d.net.Crosses S e' → d.net.twin.r (.inr y) e') : ∃ v₀, S (.inl (.inl v₀)) = true ∧
          S (tip (d.mate.mate (.inl v₀))) = false ∧
            ∀ e', d.net.Crosses S e' → d.net.twin.r (.inr (.inl v₀)) e' := by
      cases y with
      | inl v => exact ⟨v, h, h', only⟩
      | inr p => exact absurd h (by simp [tip, legless.2 (.inr p)])
    have cross : S (tip y) ≠ S (tip (d.mate.mate y)) := cross
    cases h : S (tip y) with
    | true => exact from' y h (by simpa [h] using cross.symm) only
    | false =>
      refine from' (d.mate.mate y) (by simpa [h] using cross.symm) (by rwa [d.mate.invol]) fun e' c =>
        d.net.twin.trans ?_ (only e' c)
      exact .inr (d.mate.invol y).symm
  obtain ⟨s, alt⟩ := allowed
  let mark (v : V) : Int := if S (.inl (.inl v)) = true then 1 else 0
  let sign (v : V) : Int := if S (.inl (.inl v)) = true then if s v = true then 1 else -1 else 0
  -- Fermion edges stay on the marked side and reverse the sign.
  have signs : total sign = 0 := by
    let out : V ⊕ I → Int := Sum.elim sign fun _ => 0
    let arrive : V ⊕ O → Int := Sum.elim sign fun _ => 0
    have step (z : V ⊕ I) : out z + arrive (d.flow.next z) = 0 := by
      have same : S (.inl z) = S (into (d.flow.next z)) :=
        Classical.not_not.mp fun c => only (.inl z) c
      rcases z with v | i
      · cases h : d.flow.next (.inl v) with
        | inr o =>
          rw [h, show into (.inr o) = (.inr (.inl o) : Node V I O P) from rfl, legless.2] at same
          simp [out, arrive, sign, same]
        | inl w =>
          rw [h, show into (.inl w) = (.inl (.inl w) : Node V I O P) from rfl] at same
          have := alt v w h
          simp only [out, arrive, sign, Sum.elim_inl, same, this]
          cases S (.inl (.inl w)) <;> cases s v <;> simp
      · rw [legless.1] at same
        cases h : d.flow.next (.inr i) with
        | inr o => rfl
        | inl w =>
          rw [h, show into (.inl w) = (.inl (.inl w) : Node V I O P) from rfl] at same
          simp [out, arrive, sign, ← same]
    have zero := (total_congr step).trans total_zero
    rw [total_add, total_bij d.flow.next arrive, total_sum, total_sum] at zero
    have pad (A : Type) [Listed A] : (total fun _ : A => (0 : Int)) = 0 := total_zero
    simp only [out, arrive, Sum.elim_inl, Sum.elim_inr, pad] at zero
    have zero : total sign + 0 + (total sign + 0) = 0 := zero
    omega
  have parity : total mark + -2 * (total fun v => if S (.inl (.inl v)) = true ∧ s v = false then 1 else 0) =
      total sign := by
    rw [← total_mul, ← total_add]
    refine total_congr fun v => ?_
    simp only [mark, sign]
    cases S (.inl (.inl v)) <;> cases s v <;> simp
  -- The photon edges match all marked vertices apart from one.
  let T := { v : V // S (.inl (.inl v)) = true ∧ v ≠ v₀ }
  have closed (t : T) : ∃ u : T, (.inl u.val : V ⊕ P) = d.mate.mate (.inl t.val) := by
    obtain ⟨v, hv, ne⟩ := t
    have same : S (.inl (.inl v)) = S (tip (d.mate.mate (.inl v))) := by
      apply Classical.not_not.mp
      intro c
      rcases (show (.inl v : V ⊕ P) = .inl v₀ ∨ .inl v = d.mate.mate (.inl v₀) from
        only (.inr (.inl v)) c) with h | h
      · exact ne (Sum.inl.inj h)
      · rw [← h] at outer
        exact absurd (hv.symm.trans outer) (by simp)
    cases h : d.mate.mate (.inl v) with
    | inr p =>
      rw [h, show tip (.inr p) = (.inr (.inr p) : Node V I O P) from rfl, legless.2, hv] at same
      cases same
    | inl w =>
      rw [h, show tip (.inl w) = (.inl (.inl w) : Node V I O P) from rfl, hv] at same
      refine ⟨⟨w, same.symm, fun e => ?_⟩, rfl⟩
      rw [← e, mate_back h] at outer
      exact absurd (hv.symm.trans outer) (by simp)
  obtain ⟨n, size⟩ := exists_size T
  have even := even_of_matching (restrict (fun t : T => (.inl t.val : V ⊕ P))
    (fun h => Subtype.ext (Sum.inl.inj h)) d.mate closed) size
  have count : total mark = n + 1 := by
    have one : (total fun v : V => if v = v₀ then (1 : Int) else 0) = 1 :=
      (total_single v₀ _ fun v ne => ite_eq_right ne).trans (ite_eq_left rfl)
    rw [show (n : Int) + 1 = card T + total fun v : V => if v = v₀ then (1 : Int) else 0 by
      rw [one, card_size.mpr size], card_where, ← total_add]
    refine total_congr fun v => ?_
    by_cases h : v = v₀
    · simp [mark, h, inner]
    · simp [mark, h]
  omega

end Contraction

end Canon.QEDCounts
