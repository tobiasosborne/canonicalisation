import Canon.Covariant.Simulation

/-!
# Factor permutations and signed local turns

The unmatched turn is a marked occurrence among the unplaced factors.
If equal factors occur we may always select the marked occurrence
first. Every remaining permutation is handled by multiset cancellation.
-/
namespace Canon.Covariant.Search

def Rotates (b : Bool) (a c : Factor) :=
  ∀ x ∈ turns a, (x.1 ^^ b, x.2) ∈ turns c

inductive Move (b : Bool) (s t : Placement) : Prop
  | paid (d : s.done = t.done) (r : s.rest.Perm t.rest) (e : t.neg = (s.neg ^^ b))
  | pending (d : s.done = t.done) (e : s.neg = t.neg)
      (a c : Factor) (rest : Word) (l : s.rest.Perm (a :: rest)) (r : t.rest.Perm (c :: rest))
      (turn : Rotates b a c)

theorem erase_head {α : Type} [BEq α] [LawfulBEq α] {l r : List α} {a : α}
    (p : l.Perm (a :: r)) : (l.erase a).Perm r := by
  simpa using p.erase a

theorem move (b : Bool) : Simulation (Move b) b where
  terminal {s t} rel endS := by
    cases rel with
    | paid d r e =>
      have endT : t.rest = [] := List.eq_nil_of_length_eq_zero (by rw [← r.length_eq,endS]; rfl)
      exact ⟨by simp [key,Placement.word,endS,endT,d],e⟩
    | pending _ _ _ _ _ l _ _ =>
      have := l.length_eq
      simp [endS] at this
  step {s t} rel p hp := by
    obtain ⟨a,ha,x,hx,rfl⟩ := mem_next.mp hp
    cases rel with
    | paid d r e =>
      refine ⟨_,mem_next.mpr ⟨a,r.subset ha,x,hx,rfl⟩,by simp [branch,d],.paid ?_ (r.erase a) ?_⟩
      · simp [branch,d]
      · simp [branch,e,Bool.xor_comm,Bool.xor_left_comm]
    | pending d e u v rest l r turn =>
      by_cases marked : a = u
      · subst a
        have hv : v ∈ t.rest := r.symm.subset List.mem_cons_self
        refine ⟨_,mem_next.mpr ⟨v,hv,_,turn x hx,rfl⟩,by simp [branch,d],
          .paid (by simp [branch,d]) ((erase_head l).trans (erase_head r).symm) ?_⟩
        simp [branch,e]
      · have m := (List.mem_cons.mp (l.subset ha)).resolve_left marked
        have ht := r.symm.subset (List.mem_cons_of_mem _ m)
        have l' : (s.rest.erase a).Perm (u :: rest.erase a) :=
          erase_head (l.trans (((List.perm_cons_erase m).cons u).trans (.swap _ _ _)))
        have r' : (t.rest.erase a).Perm (v :: rest.erase a) :=
          erase_head (r.trans (((List.perm_cons_erase m).cons v).trans (.swap _ _ _)))
        exact ⟨_,mem_next.mpr ⟨a,ht,x,hx,rfl⟩,by simp [branch,d],
          .pending (by simp [branch,d]) (by simp [branch,e]) _ _ _ l' r' turn⟩

theorem factors (g : Word → Rat) {w v : Word} (r : w.Perm v) :
    readback g w = readback g v := by
  simpa [sign] using (move false).equivariant g r.symm.length_eq
    (.paid rfl r.symm rfl) (.paid rfl r rfl)

theorem rotate (g : Word → Rat) (l r : Word) {b : Bool} {u v : Factor}
    (h : Rotates b u v) (k : Rotates b v u) :
    readback g (l ++ v :: r) = sign b * readback g (l ++ u :: r) := by
  exact (move b).equivariant g (by simp)
    (.pending rfl rfl _ _ _ List.perm_middle List.perm_middle h)
    (.pending rfl rfl _ _ _ List.perm_middle List.perm_middle k)

theorem skew (a b c d : Nat) (ds : Factor) :
    Rotates true (a::b::c::d::ds) (b::a::c::d::ds) := by
  intro x hx
  simp only [turns, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [turns]

theorem pairs (a b c d : Nat) (ds : Factor) :
    Rotates false (a::b::c::d::ds) (c::d::a::b::ds) := by
  intro x hx
  simp only [turns, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [turns]

end Canon.Covariant.Search
