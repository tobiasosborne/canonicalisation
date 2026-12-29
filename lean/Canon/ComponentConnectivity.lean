import Canon.ComponentCheck

/-!
# Connected components in the caller's network

No certificate-provided connectivity relation appears in the conclusion.
The ownership squares lift paths from a representative into the original
network. Exact coverage of ports and factors rules out any escaping wire.
-/

namespace Canon.Component

def Network.Adjacent (x : Network) (f g : Nat) : Prop :=
  ∃ i j : Nat, x.owners[i]? = some f ∧ x.word[i]? = some j ∧ j < x.word.size ∧
    x.owners[j]? = some g

def Network.Reachable (x : Network) (f g : Nat) : Prop :=
  ∀ P : Nat → Prop, P f → (∀ a b, P a → x.Adjacent a b → P b) → P g

variable {x : Network} {e : Evidence x}

namespace Member

variable {l : Layout x} {cs : Array (Class x.ctx)} (u : Member l cs)

theorem sizes : u.factors.length = u.rep.form.kinds.length ∧
    u.globals.length = u.rep.form.word.length ∧
    (x.ctx.owners u.rep.form.kinds).size = u.globals.length := by
  have kinds := congrArg List.length (beq_iff_eq.mp (Bool.and_eq_true_iff.mp u.framesOK).1)
  have size := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp u.wiresOK).1).1
  have os := beq_iff_eq.mp (Bool.and_eq_true_iff.mp u.owns).1
  exact ⟨by simpa [factors] using kinds,by simpa [globals] using size,by simpa [globals] using os⟩

theorem ownership_square {i j v : Nat} (global : u.globals[i]? = some j)
    (owner : (x.ctx.owners u.rep.form.kinds)[i]? = some v) :
    ∃ f, u.factors[v]? = some f ∧ x.owners[j]? = some f := by
  have mem : (v,i) ∈ (x.ctx.owners u.rep.form.kinds).toList.zipIdx := by
    apply List.mem_zipIdx_iff_getElem?.mpr
    exact (Array.getElem?_toList ..).trans owner
  obtain ⟨inside,square⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp u.owns).2 _ mem)
  have h : v < u.factors.length := by simpa [factors] using inside
  have eq : (ports l u.rows)[i]? = some j := by simpa [globals] using global
  have hit := beq_iff_eq.mp square
  rw [eq,l.owns,List.getElem?_toArray] at hit
  exact ⟨u.factors[v],List.getElem?_eq_getElem h,hit.trans (List.getElem?_eq_getElem h)⟩

theorem global_owner {j : Nat} (mem : j ∈ u.globals) :
    ∃ f ∈ u.factors, x.owners[j]? = some f := by
  obtain ⟨i,h,e⟩ := List.mem_iff_getElem.mp mem
  have oi : i < (x.ctx.owners u.rep.form.kinds).size := by rw [u.sizes.2.2]; exact h
  obtain ⟨f,hf,ho⟩ := u.ownership_square (List.getElem?_eq_some_iff.mpr ⟨h,e⟩)
    (Array.getElem?_eq_getElem oi)
  exact ⟨f,List.mem_iff_getElem?.mpr ⟨_,hf⟩,ho⟩

theorem closed_ports {i j : Nat} (mem : i ∈ u.globals) (wire : x.word[i]? = some j)
    (internal : j < x.word.size) : j ∈ u.globals := by
  obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp mem
  have ei : (ports l u.rows)[k]? = some i :=
    (Array.getElem?_toList ..).symm.trans (List.getElem?_eq_some_iff.mpr ⟨hk,eq⟩)
  have kw : k < u.rep.form.word.length := by rw [← u.sizes.2.1]; exact hk
  let z := u.rep.form.word[k]
  have ez := List.getElem?_eq_getElem kw
  by_cases hz : z < u.rep.form.word.length
  · obtain ⟨a,b,ea,eb,ha⟩ := u.linked ez hz
    cases Option.some.inj (ea.symm.trans ei)
    cases Option.some.inj (ha.symm.trans wire)
    exact List.mem_iff_getElem?.mpr ⟨_,(Array.getElem?_toList ..).trans eb⟩
  · obtain ⟨a,b,ea,ha,ext⟩ := u.open_port ez (Nat.le_of_not_gt hz)
    cases Option.some.inj (ea.symm.trans ei)
    cases Option.some.inj (ha.symm.trans wire)
    exact absurd internal (Nat.not_lt_of_ge ext)

theorem lift_edge {v w : Nat} (h : (v,w) ∈ u.rep.form.edges x.ctx) :
    ∃ f g, u.factors[v]? = some f ∧ u.factors[w]? = some g ∧ x.Adjacent f g := by
  obtain ⟨⟨j,i⟩,mem,edge⟩ := List.mem_filterMap.mp h
  have wire : u.rep.form.word[i]? = some j := List.mem_zipIdx_iff_getElem?.mp mem
  obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp edge
  obtain ⟨b,hb,rest⟩ := Option.bind_eq_some_iff.mp rest
  have eq : (a,b) = (v,w) := Option.some.inj rest
  cases eq
  have bound : j < u.rep.form.word.length := by
    rw [← u.sizes.2.1, ← u.sizes.2.2]
    exact (Array.getElem?_eq_some_iff.mp hb).choose
  obtain ⟨s,t,hs,ht,st⟩ := u.linked wire bound
  obtain ⟨f,hf,fs⟩ := u.ownership_square ((Array.getElem?_toList ..).trans hs) ha
  obtain ⟨g,hg,gt⟩ := u.ownership_square ((Array.getElem?_toList ..).trans ht) hb
  have valid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp u.wiresOK).1).2
  rw [← Array.all_toList] at valid
  have small := List.all_eq_true.mp valid t
    (List.mem_iff_getElem?.mpr ⟨_,(Array.getElem?_toList ..).trans ht⟩)
  exact ⟨f,g,hf,hg,s,t,fs,st,of_decide_eq_true small,gt⟩

theorem spans : ∃ f ∈ u.factors, ∀ g ∈ u.factors, x.Reachable f g := by
  obtain ⟨pos,connected⟩ := valid_connected u.rep.valid
  have nz : 0 < u.factors.length := u.sizes.1.symm ▸ pos
  let f := u.factors[0]
  have root : u.factors[0]? = some f := List.getElem?_eq_getElem nz
  refine ⟨f,List.getElem_mem nz,?_⟩
  intro g hg P start step
  have all {v : Nat} (path : Path (u.rep.form.edges x.ctx) 0 v) :
      ∀ a, u.factors[v]? = some a → P a := by
    induction path with
    | start =>
      intro a h
      exact Option.some.inj (root.symm.trans h) ▸ start
    | next _ edge ih =>
      intro a h
      obtain ⟨b,c,hb,hc,adj⟩ := u.lift_edge edge
      exact Option.some.inj (hc.symm.trans h) ▸ step b c (ih b hb) adj
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hg
  exact all (connected i (by rw [← u.sizes.1]; exact hi)) g
    (List.getElem?_eq_some_iff.mpr ⟨hi,e⟩)

end Member

private theorem unique_part {α : Type} {xs : List α} {parts : α → Word} {u v : α} {i : Nat}
    (nd : (xs.flatMap parts).Nodup) (hu : u ∈ xs) (hv : v ∈ xs)
    (iu : i ∈ parts u) (iv : i ∈ parts v) : u = v := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.flatMap_cons,List.nodup_append] at nd
    rcases List.mem_cons.mp hu with rfl | uTail <;> rcases List.mem_cons.mp hv with rfl | vTail
    · rfl
    · exact False.elim (nd.2.2 i iu i (List.mem_flatMap.mpr ⟨_,vTail,iv⟩) rfl)
    · exact False.elim (nd.2.2 i iv i (List.mem_flatMap.mpr ⟨_,uTail,iu⟩) rfl)
    · exact ih nd.2.1 uTail vTail

/-- Each block equals the reachability class of one of its occurrences
in the network supplied independently by the caller. -/
theorem Solution.connected (s : Solution e) (u : Member x.layout e.classes)
    (hu : u ∈ e.members) : ∃ f ∈ u.factors, ∀ g, g ∈ u.factors ↔ x.Reachable f g := by
  obtain ⟨f,hf,spans⟩ := u.spans
  refine ⟨f,hf,fun g => ⟨spans g,fun reach => reach (· ∈ u.factors) hf ?_⟩⟩
  rintro a b ha ⟨i,j,hi,wire,small,hj⟩
  have valid : i < x.word.size := (Array.getElem?_eq_some_iff.mp wire).choose
  obtain ⟨v,hv,iv⟩ := List.mem_flatMap.mp (s.ported.mem_iff.mpr (List.mem_range.mpr valid))
  obtain ⟨c,hc,ic⟩ := v.global_owner iv
  cases Option.some.inj (ic.symm.trans hi)
  have nd : (e.members.flatMap Member.factors).Nodup := by
    rw [List.flatMap_def]
    exact s.partitioned.nodup_iff.mpr List.nodup_range
  have eq := unique_part nd hu hv ha hc
  subst v
  obtain ⟨d,hd,jd⟩ := u.global_owner (u.closed_ports iv wire small)
  exact Option.some.inj (jd.symm.trans hj) ▸ hd

end Canon.Component
