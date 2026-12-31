import Canon.FlagIncidence.Replay
import Canon.SparseCoverage.Complete

/-!
# Reusing a certificate forces the same caller input

Equality of representatives permits relabelling. Reusing the *entire*
certificate fixes the input numbering, including the colours of all legs.
-/

namespace Canon.FlagIncidence

open QuarticCheck Sparse

variable {n m k f l r : Nat} {w z : Array Nat} {c d e : Coverage.Certificate}

private theorem checkable (D : Diagram k n f) : ∃ c, Coverage.check D.graph c := by
  obtain ⟨c, budget, ok⟩ := Coverage.has_certificate.mp D.closed
  exact ⟨c, (Coverage.within.mp (ok budget (Nat.le_refl _))).2⟩

/-- Existence in the mathematical model is independent of a particular
producer's search budget. -/
theorem quartic_checkable_iff :
    (∃ c, checkQuartic n l w c) ↔ l ≤ n ∧ ∃ M : Matching n, mateWord M = w := by
  constructor
  · rintro ⟨c, ok⟩
    obtain ⟨le, M, eq, _⟩ := checkQuartic_iff.mp ok
    exact ⟨le, M, eq⟩
  · rintro ⟨le, M, eq⟩
    obtain ⟨c, ok⟩ := checkable (quartic M l)
    exact ⟨c, checkQuartic_iff.mpr ⟨le, M, eq, ok⟩⟩

theorem piece_checkable_iff :
    (∃ c d, checkPiece n w c d) ↔ ∃ D, readPiece n w = some D := by
  constructor
  · rintro ⟨c, d, ok⟩
    obtain ⟨D, read, _⟩ := checkPiece_iff.mp ok
    exact ⟨D, read⟩
  · rintro ⟨D, read⟩
    obtain ⟨c, v⟩ := checkable D
    obtain ⟨d, u⟩ := checkable D.pin
    exact ⟨c, d, checkPiece_iff.mpr ⟨D, read, v, u⟩⟩

/-- Every quartic vertex owns a slot, so the slot action is faithful. -/
theorem piece_faithful {D : Diagram 2 n (4 * n)} (read : readPiece n w = some D)
    {t u : Transport D D} (eq : ∀ i, t.flag i = u.flag i) : t = u := by
  refine Transport.ext (fun v => ?_) eq
  have owner : D.owner (slot v 0) = v := by rw [(readPiece_iff.mp read).2.2.1, vertex_slot]
  rw [← owner, ← t.owner, ← u.owner, eq]

private theorem same_degree {D : Diagram 2 n (4 * n)} {E : Diagram 2 m (4 * m)}
    (v : Coverage.Verified D.graph c) (u : Coverage.Verified E.graph c) : n = m := by
  have e := (v.bound_to_input u).size
  rw [D.graph_n, E.graph_n] at e
  omega

/-- This also applies to the free and pinned encodings of a partial word. -/
theorem diagram_bound {D E : Diagram k n f}
    (v : Coverage.Verified D.graph c) (u : Coverage.Verified E.graph c) :
    D.vertexColour = E.vertexColour ∧ D.flagColour = E.flagColour ∧ D.mate = E.mate := by
  obtain ⟨t, h⟩ := iso_iff.mp (v.bound_to_input u)
  have vs (i : Fin n) : t.vertex i = i :=
    Fin.ext ((t.push_vertex i).symm.trans (h _ (by omega)))
  have fs (i : Fin f) : t.flag i = i :=
    Fin.ext (Nat.add_left_cancel ((t.push_flag i).symm.trans (h _ (by omega))))
  refine ⟨funext fun i => by rw [t.vertices, vs], funext fun i => by rw [t.flags, fs], ?_⟩
  funext i
  have mate := t.mate i
  rw [fs] at mate
  simpa only [show t.flag.toFun = id from funext fs, Option.map_id, id_eq] using mate.symm

private theorem cut_le (hl : l ≤ n) (eq : @cut n l = cut r) : l ≤ r := by
  apply Nat.le_of_not_gt
  intro h
  have := congrFun eq ⟨r, Nat.lt_of_lt_of_le h hl⟩
  simp [cut, h] at this

theorem quartic_bound (a : checkQuartic n l w c) (b : checkQuartic m r z c) :
    n = m ∧ l = r ∧ w = z := by
  obtain ⟨hl, M, rfl, v, _⟩ := quartic_exact a
  obtain ⟨hr, N, rfl, u, _⟩ := quartic_exact b
  cases same_degree v u
  obtain ⟨col, _, mates⟩ := diagram_bound v u
  have same : M = N := Matching.ext fun i => Option.some.inj (congrFun mates i)
  exact ⟨rfl, Nat.le_antisymm (cut_le hl col) (cut_le hr col.symm), congrArg mateWord same⟩

private theorem word_bound {D : Diagram 2 n (4 * n)} {E : Diagram 2 m (4 * m)}
    (v : Coverage.Verified D.graph c) (u : Coverage.Verified E.graph c) :
    n = m ∧ pieceWord D = pieceWord E := by
  cases same_degree v u
  exact ⟨rfl, by simp only [pieceWord, (diagram_bound v u).2.2]⟩

/-- Sharing even one of the two proofs fixes the entire partial mate array. -/
theorem piece_bound (a : checkPiece n w c d) (b : checkPiece m z c e ∨ checkPiece m z e d) :
    n = m ∧ w = z := by
  obtain ⟨D, read, v, u, _⟩ := piece_exact a
  rw [← (readPiece_iff.mp read).2.2.2]
  rcases b with b | b
  · obtain ⟨E, rE, vE, _⟩ := piece_exact b
    rw [← (readPiece_iff.mp rE).2.2.2]
    exact word_bound v vE
  · obtain ⟨E, rE, _, uE, _⟩ := piece_exact b
    rw [← (readPiece_iff.mp rE).2.2.2]
    exact word_bound (D := D.pin) (E := E.pin) u uE

/-- A free proof can also serve as a pinned proof exactly in the degenerate
case of no legs. Then the two graphs are identical. -/
theorem swap_iff (a : checkPiece n w c d) {D} (read : readPiece n w = some D) :
    checkPiece n w d c ↔ ∀ i, D.mate i ≠ none := by
  rw [checkPiece, read, Option.any_some, Bool.and_eq_true] at a ⊢
  constructor
  · intro b i hi
    have e := congrFun (diagram_bound (Coverage.sound a.1) (Coverage.sound b.2)).2.1 i
    simp [Diagram.pin, hi, (readPiece_iff.mp read).2.1] at e
    omega
  · intro closed
    have eq : D.pin = D := by
      have col : (fun i => if D.mate i = none then 1 + (D.rank i + (4 * n) * D.flagColour i)
          else D.flagColour i) = D.flagColour := funext fun i => ite_eq_right (closed i)
      unfold Diagram.pin
      rw [col]
    rw [eq] at a ⊢
    exact a.symm

end Canon.FlagIncidence
