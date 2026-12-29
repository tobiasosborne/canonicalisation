import Canon.Primitive

/-!
The quotient checker works over a supplied list of pairs. It does not need
to trust a connected components algorithm. The local period identities
producing these pairs have their own geometric and analytic hypotheses.
-/

namespace Canon.Primitive

structure Route where
  rep : Nat
  depth : Nat
  pointer : Nat
deriving Inhabited

abbrev Forest := Array Route

/-- Reflexive, symmetric and transitive closure on the supplied census rows. -/
inductive Related (links : Array Edge) : Nat → Nat → Prop
  | refl (a : Nat) : Related links a a
  | link {a b : Nat} : (a,b) ∈ links → Related links a b
  | symm {a b : Nat} : Related links a b → Related links b a
  | trans {a b c : Nat} : Related links a b → Related links b c → Related links a c

def row (rs : Forest) (i : Nat) : Route := rs[i]?.getD default

def stepOK (rs : Forest) (links : Array Edge) (i : Nat) : Bool :=
  let r := row rs i
  decide (r.rep ≤ i) &&
    match r.pointer with
    | 0 => r.rep == i && r.depth == 0
    | j+1 =>
      match links[j]? with
      | none => false
      | some (a,b) =>
        (i == a && decide ((row rs b).depth < r.depth)) ||
        (i == b && decide ((row rs a).depth < r.depth))

def forestOK (rs : Forest) (links : Array Edge) : Bool :=
  links.all (fun e => decide (e.1 < rs.size) && decide (e.2 < rs.size) &&
    (row rs e.1).rep == (row rs e.2).rep) &&
  (List.range rs.size).all (stepOK rs links)

variable {rs : Forest} {links : Array Edge} {i j : Nat}

private theorem link_ok (ok : forestOK rs links = true) (ij : (i,j) ∈ links) :
    i < rs.size ∧ j < rs.size ∧ (row rs i).rep = (row rs j).rep := by
  simp [forestOK, Array.all_eq_true, List.all_eq_true, and_assoc] at ok
  obtain ⟨index,h,he⟩ := Array.mem_iff_getElem.mp ij
  simpa only [he] using ok.1 _ h

theorem same_rep (ok : forestOK rs links = true) (reach : Related links i j) :
    (row rs i).rep = (row rs j).rep := by
  induction reach with
  | refl => rfl
  | link h => exact (link_ok ok h).2.2
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

private theorem next_step (ok : forestOK rs links = true) (hi : i < rs.size) :
    (row rs i).rep ≤ i ∧
    ((row rs i).rep = i ∨ ∃ k < rs.size, Related links i k ∧
      (row rs k).depth < (row rs i).depth) := by
  have h := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp ok).2 i (List.mem_range.mpr hi)
  simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  have step := h.2
  cases eq : (row rs i).pointer with
  | zero =>
    simp [eq] at step
    exact .inl step.1
  | succ j =>
    cases hl : links[j]? with
    | none => simp [eq, hl] at step
    | some e =>
      obtain ⟨a,b⟩ := e
      have m : (a,b) ∈ links := Array.mem_of_getElem? hl
      obtain ⟨ha,hb,_⟩ := link_ok ok m
      simp [eq, hl] at step
      rcases step with ⟨rfl,d⟩ | ⟨rfl,d⟩
      · exact .inr ⟨b,hb,.link m,d⟩
      · exact .inr ⟨a,ha,.symm (.link m),d⟩

theorem to_rep {i : Nat} (ok : forestOK rs links = true) (hi : i < rs.size) :
    Related links i (row rs i).rep := by
  rcases (next_step ok hi).2 with r | ⟨k,hk,path,d⟩
  · rw [r]
    exact .refl _
  · rw [same_rep ok path]
    exact .trans path (to_rep ok hk)
termination_by (row rs i).depth

/-- Neither a spurious merger nor a missed path is possible. -/
theorem forest_exact (ok : forestOK rs links = true) (hi : i < rs.size) (hj : j < rs.size) :
    (row rs i).rep = (row rs j).rep ↔ Related links i j := by
  constructor
  · intro eq
    have left := to_rep ok hi
    rw [eq] at left
    exact .trans left (.symm (to_rep ok hj))
  · exact same_rep ok

theorem least_rep (ok : forestOK rs links = true) (hj : j < rs.size)
    (reach : Related links i j) : (row rs i).rep ≤ j := by
  rw [same_rep ok reach]
  exact (next_step ok hj).1

/-! ## Conservation laws for the two local cut operations -/

/-- The only possible repairs in a twist have twice the signed multiplicities
used by the edge-list algorithm. Positive s moves ac to bd, positive t moves
ad to bc. This also proves sufficiency when the transfers exist. -/
theorem twist_balance (a b c d s t : Int) (ab : a+b = 8) (cd : c+d = 8) :
    (a-s-t = 4 ∧ b+s+t = 4 ∧ c-s+t = 4 ∧ d+s-t = 4) ↔
      (2*s = a+c-8 ∧ 2*t = a-c) := by omega

/-- In a three-separation the two interiors use up all twelve free
incidences. No edge can already join two cut vertices. -/
theorem three_cut (a b edges : Nat) (left : 6 ≤ a) (right : 6 ≤ b)
    (total : a+b+2*edges = 12) : a = 6 ∧ b = 6 ∧ edges = 0 := by omega

/-- Adding a terminal to a six-boundary side still leaves a nontrivial
cut. Doing this on each side forces a 2+2 split at that terminal. -/
theorem three_terminal (a b x y : Nat) (balance : a+b = 4)
    (left : x + 2*a = 10) (right : y + 2*b = 10)
    (lx : 4 < x) (ry : 4 < y) : a = 2 ∧ b = 2 := by omega

/-- In an open log-divergent graph with degrees 3, 4 and a single
exceptional d, inversion replaces exactly as many edges as it removes. -/
theorem inversion_count (tri quad d e : Nat)
    (degree_sum : 3*tri+4*quad+d = 2*e)
    (logarithmic : e = 2*(tri+quad)) : tri = d := by omega

/-- For a Fourier split, m=2 is precisely the condition making the
number of internal vertices unchanged under planar duality. Here t
is the interior order, e the ordinary edge count and f includes the
exterior face. The three boundary edges are added before dualising. -/
theorem split_order (t e f : Nat) (sphere : t+3+f = e+3+2) :
    e = 2*t+2 ↔ f = t+4 := by omega

end Canon.Primitive
