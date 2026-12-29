import Canon.Covariant.Turns

/-!
# Dummy relabelling and completeness of signed transport

Injectivity is required only on the occurring names. This permits the
first-occurrence normalisation itself as a renaming. Using the same
simulation in reverse needs only an inverse *on these names*.
-/
namespace Canon.Covariant.Search

def InjectiveOn (g : Nat → Nat) (u : Factor) :=
  ∀ i ∈ u, ∀ j ∈ u, g i = g j → i = j

variable {g : Nat → Nat} {u v : Factor}

theorem InjectiveOn.subset (h : InjectiveOn g u) (sub : v ⊆ u) : InjectiveOn g v :=
  fun i hi j hj => h i (sub hi) j (sub hj)

theorem index (inj : InjectiveOn g u) (i : Nat) (hi : i ∈ u) :
    (u.map g).idxOf (g i) = u.idxOf i := by
  induction u with
  | nil => contradiction
  | cons a t ih =>
    simp only [List.map_cons, List.idxOf_cons, beq_iff_eq]
    by_cases e : a = i
    · simp [e]
    · have ne : g a ≠ g i := fun h => e (inj a List.mem_cons_self i hi h)
      rw [ite_eq_right ne, ite_eq_right e, ih (inj.subset (List.subset_cons_of_subset _ (by exact List.Subset.refl _)))
        ((List.mem_cons.mp hi).resolve_left (Ne.symm e))]

theorem same_names {w : Word} (h : InjectiveOn g w.flatten) :
    rename (w.map (List.map g)) = rename w := by
  simp only [rename,← List.map_flatten,List.map_map]
  apply List.map_congr_left
  intro t ht
  simp only [Function.comp_def,List.map_map]
  exact List.map_congr_left fun i hi => index h i (List.mem_flatten.mpr ⟨t,ht,hi⟩)

theorem turn_map (g : Nat → Nat) (a : Factor) {x : Bool × Factor} (hx : x ∈ turns a) :
    (x.1, x.2.map g) ∈ turns (a.map g) ∧ x.2 ⊆ a := by
  match a with
  | [] | [_] | [_,_] | [_,_,_] => contradiction
  | i::j::k::l::t =>
    simp only [turns, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [turns,List.subset_def] <;> grind

def Renamed (s t : Placement) := ∃ g : Nat → Nat,
  InjectiveOn g s.word.flatten ∧ t.done = s.done.map (List.map g) ∧
  t.rest.Perm (s.rest.map (List.map g)) ∧ t.neg = s.neg

theorem relabel : Simulation Renamed false where
  terminal {s t} rel endS := by
    obtain ⟨g,h,d,r,e⟩ := rel
    have endT : t.rest = [] := List.eq_nil_of_length_eq_zero (by rw [r.length_eq,endS]; rfl)
    simp only [Placement.word,endS,List.append_nil] at h
    simp [key,Placement.word,endS,endT,d,e,same_names h]
  step {s t} rel p hp := by
    obtain ⟨g,h,d,r,e⟩ := rel
    obtain ⟨a,ha,x,hx,rfl⟩ := mem_next.mp hp
    obtain ⟨turn,sub⟩ := turn_map g a hx
    have placed := r.trans ((List.perm_cons_erase ha).map (List.map g))
    have ht : a.map g ∈ t.rest := placed.symm.subset (by simp)
    have inj : InjectiveOn g (s.done.flatten ++ x.2) := by
      apply h.subset
      intro i hi
      simp only [Placement.word,List.flatten_append,List.mem_append]
      exact (List.mem_append.mp hi).imp_right fun m => List.mem_flatten.mpr ⟨a,ha,sub m⟩
    refine ⟨_,mem_next.mpr ⟨_,ht,_,turn,rfl⟩,?_,g,?_,?_,erase_head placed,by simp [branch,e]⟩
    · simp only [branch,d,← List.map_flatten,List.length_map,← List.map_append,List.map_map]
      congr 1
      exact List.map_congr_left fun i hi => (index inj i (List.mem_append_right _ hi)).symm
    · apply h.subset
      intro i hi
      simp only [branch,Placement.word,List.flatten_append,List.flatten_singleton,List.mem_append] at *
      rcases hi with (a'|x')|rest
      · exact .inl a'
      · exact .inr (List.mem_flatten.mpr ⟨a,ha,sub x'⟩)
      · obtain ⟨b,hb,hb'⟩ := List.mem_flatten.mp rest
        exact .inr (List.mem_flatten.mpr ⟨b,List.mem_of_mem_erase hb,hb'⟩)
    · simp [branch,d]

theorem reversed {w : Word} (h : InjectiveOn g w.flatten) :
    Renamed ⟨[],w.map (List.map g),false⟩ ⟨[],w,false⟩ := by
  classical
  let back (i : Nat) := if e : ∃ a ∈ w.flatten, g a = i then Classical.choose e else 0
  have inv (a : Nat) (m : a ∈ w.flatten) : back (g a) = a := by
    have e : ∃ x ∈ w.flatten, g x = g a := ⟨a,m,rfl⟩
    rw [show back (g a) = Classical.choose e by unfold back; rw [dite_eq_left e]]
    exact h _ (Classical.choose_spec e).1 _ m (Classical.choose_spec e).2
  have eq : (w.map (List.map g)).map (List.map back) = w := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id w]
    apply List.map_congr_left
    intro t ht
    simp only [Function.comp_def,List.map_map,id_eq]
    conv => rhs; rw [← List.map_id t]
    exact List.map_congr_left fun i hi => inv i (List.mem_flatten.mpr ⟨t,ht,hi⟩)
  refine ⟨back,?_,rfl,by rw [eq],rfl⟩
  simp only [Placement.word,List.nil_append,← List.map_flatten]
  intro a ha b hb
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
  rw [inv u hu,inv v hv]
  exact congrArg g

end Search

open Search

theorem symmetric (g : Word → Rat) : Symmetric (readback g) where
  dummy w f h := by
    simpa [sign] using relabel.equivariant g (List.length_map (f := List.map f) (as := w)).symm
      ⟨f,h,rfl,.refl _,rfl⟩ (reversed h)
  factors := factors g
  skew l r a b c d ds := by
    rw [rotate g l r (skew a b c d ds) (skew b a c d ds), sign]; simp; grind
  pairs l r a b c d ds := by
    simpa [sign] using rotate g l r (pairs a b c d ds) (pairs c d a b ds)

end Canon.Covariant
