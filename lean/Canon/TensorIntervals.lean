import Canon.TensorNormal

/-!
# Placement of written moves in the action

The position offset advances by rank, the hidden label by one. The
placement relation works for any ordering and includes rank zero.
-/

namespace Canon.Tensor

variable {d : Context} {xs ys : List Factor} {a u : Nat} {b : Bool} {r : Rule}

inductive Placed (d : Context) :
    Nat → Nat → List Factor → List Factor → Rule → Prop where
  | slot {a u : Nat} (f : Factor) (gs : List Factor) (g : SlotMove) (move : g ∈ (d.kind f.kind).moves) :
      Placed d a u (f::gs) (f.pull g::gs) (.slot a g)
  | exchange {a u : Nat} (k : Nat) (p q : Word) (gs : List Factor)
      (commute : (d.kind k).ordered = false) :
      Placed d a u (⟨k,p⟩::⟨k,q⟩::gs) (⟨k,q⟩::⟨k,p⟩::gs)
        (.exchange a (d.kind k).slots.length u (d.kind k).odd)
  | head {a u : Nat} {us vs : List Factor} {r : Rule} (x : Factor)
      (tail : Placed d (a + (d.kind x.kind).slots.length) (u+1) us vs r) :
      Placed d a u (x::us) (x::vs) r

theorem Placed.move (h : Placed d a u xs ys r) : LocalMove d xs ys r.negative := by
  induction h with
  | slot _ _ _ m => exact .slot _ _ _ m
  | exchange _ _ _ _ c => exact .exchange _ _ _ _ c
  | head _ _ ih => exact .head _ ih

theorem LocalMove.place (h : LocalMove d xs ys b) (a u : Nat) :
    ∃ r, Placed d a u xs ys r ∧ r.negative = b := by
  induction h generalizing a u with
  | slot _ _ _ m => exact ⟨_,.slot _ _ _ m,rfl⟩
  | exchange _ _ _ _ c => exact ⟨_,.exchange _ _ _ _ c,rfl⟩
  | head x _ ih =>
    obtain ⟨r,h,e⟩ := ih (a + (d.kind x.kind).slots.length) (u+1)
    exact ⟨r,.head _ h,e⟩

private def localRules (d : Context) (a u : Nat) (xs : List Factor) :=
  slots d a (xs.map Factor.kind) ++ exchanges d a u (xs.map Factor.kind)

private theorem local_cons {x : Factor} : r ∈ localRules d a u (x::xs) ↔
    (∃ g ∈ (d.kind x.kind).moves, .slot a g = r) ∨
    (∃ y zs, xs = y::zs ∧ x.kind = y.kind ∧ (d.kind x.kind).ordered = false ∧
        .exchange a (d.kind x.kind).slots.length u (d.kind x.kind).odd = r) ∨
    r ∈ localRules d (a + (d.kind x.kind).slots.length) (u+1) xs := by
  cases xs with
  | nil => simp [localRules,slots,exchanges]
  | cons y ys =>
    simp only [localRules,List.map_cons,slots,List.mem_append,List.mem_map]
    rw [exchanges]
    dsimp only
    split <;> simp only [List.mem_cons,List.cons.injEq,Bool.and_eq_true,beq_iff_eq,
      Bool.not_eq_true'] at * <;> grind

private theorem Placed.mem (h : Placed d a u xs ys r) : r ∈ localRules d a u xs := by
  induction h with
  | slot _ _ _ m => exact local_cons.mpr (.inl ⟨_,m,rfl⟩)
  | exchange _ _ _ _ c => exact local_cons.mpr (.inr (.inl ⟨_,_,rfl,rfl,c,rfl⟩))
  | head _ _ ih => exact local_cons.mpr (.inr (.inr ih))

private theorem place_of_mem (h : r ∈ localRules d a u xs) : ∃ ys, Placed d a u xs ys r := by
  induction xs generalizing a u with
  | nil => simp [localRules,slots,exchanges] at h
  | cons x xs ih =>
    rcases local_cons.mp h with ⟨g,m,rfl⟩ | ⟨y,zs,rfl,eq,c,rfl⟩ | tail
    · exact ⟨_,.slot _ _ _ m⟩
    · obtain ⟨k,p⟩ := x
      obtain ⟨l,q⟩ := y
      change k = l at eq
      subst l
      exact ⟨_,.exchange _ _ _ _ c⟩
    · obtain ⟨ys,hy⟩ := ih tail
      exact ⟨_,.head _ hy⟩

def frameOf (d : Context) (xs : List Factor) : Frame := ⟨d,xs.map Factor.kind⟩

theorem frame_rules : r ∈ (frameOf d xs).rules ↔
    (∃ ys, Placed d 0 d.bound xs ys r) ∨ Dummy d r := by
  have eq : r ∈ localRules d 0 d.bound xs ↔ ∃ ys, Placed d 0 d.bound xs ys r :=
    ⟨place_of_mem,fun ⟨_,p⟩ => p.mem⟩
  rw [← eq, dummy_iff]
  simp only [frameOf,Frame.rules,localRules,List.mem_append,or_assoc]

abbrev flat (xs : List Factor) := xs.flatMap Factor.labels

theorem Valid.width (h : Valid ⟨d,xs⟩) : (frameOf d xs).n = (flat xs).length := by
  rw [frameOf,Frame.n, List.map_map, flat,List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left fun f hf => (h.factors f hf).rank.symm)

theorem Valid.flat_visible (h : Valid ⟨d,xs⟩) {i : Nat} (hi : i ∈ flat xs) : i < d.bound := by
  obtain ⟨f,hf,hit⟩ := List.mem_flatMap.mp hi
  exact (h.factors _ hf).visible hit

private def Pulls (r : Rule) (p q : Word) : Prop :=
  p.length = q.length ∧ ∀ i, i < q.length → p[r.source i]? = q[i]?

private theorem pull_slot (pre post v : Word) (g : SlotMove)
    (perm : g.pull.Perm (List.range v.length)) :
    Pulls (.slot pre.length g) (pre ++ (v ++ post))
      (pre ++ (g.pull.map (fun i => v[i]?.getD 0) ++ post)) := by
  have size := perm.length_eq.trans List.length_range
  constructor
  · simp [size]
  intro i _
  simp only [Rule.source]
  by_cases left : i < pre.length
  · rw [ite_eq_right (by omega),List.getElem?_append_left left,List.getElem?_append_left left]
  by_cases mid : i < pre.length + g.pull.length
  · have j : i - pre.length < g.pull.length := by omega
    have k := List.mem_range.mp (perm.subset (List.getElem_mem j))
    rw [ite_eq_left (by omega),List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem j,Option.getD_some,List.getElem?_append_left k,
      List.getElem?_append_right (by omega),List.getElem?_append_left (by simp; omega),
      List.getElem?_map,List.getElem?_eq_getElem j,Option.map_some,List.getElem?_eq_getElem k]
    rfl
  · rw [ite_eq_right (by omega),List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
        List.getElem?_append_right (by simp; omega),List.length_map,size]

private theorem pull_exchange (pre post v w : Word) (width u : Nat) (odd : Bool)
    (hv : v.length = width) (hw : w.length = width) :
    Pulls (.exchange pre.length width u odd) (pre ++ (v ++ (w ++ post)))
      (pre ++ (w ++ (v ++ post))) := by
  constructor
  · simp [hv,hw]
  intro i _
  simp only [Rule.source,Rule.swapBlocks]
  split
  · rename_i hi
    rw [List.getElem?_append_left hi,List.getElem?_append_left hi]
  split
  · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
      List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),
      List.getElem?_append_left (by omega)]
    congr 1; omega
  split
  · rw [List.getElem?_append_right (by omega),List.getElem?_append_left (by omega),
      List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
      List.getElem?_append_left (by omega)]
    congr 1; omega
  · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),hv,hw]

private theorem Placed.pulls (h : Placed d a u xs ys r)
    (kinds : ∀ k ∈ d.kinds, k.Valid d.spaces.length)
    (factors : ∀ f ∈ xs, f.Valid d) (pre : Word) (len : pre.length = a) :
    Pulls r (pre ++ flat xs) (pre ++ flat ys) := by
  induction h generalizing pre with
  | slot f gs g m =>
    have good := factors f (.head _)
    have k : d.kind f.kind ∈ d.kinds := by
      simp only [Context.kind,List.getElem?_eq_getElem good.1,Option.getD_some]
      exact List.getElem_mem _
    have perm := ((kinds _ k).2 g m).1
    rw [← good.rank] at perm
    subst_vars
    exact pull_slot _ _ _ _ perm
  | exchange k p q gs c =>
    have hv := (factors _ (.head _)).rank
    have hw := (factors _ (.tail _ (.head _))).rank
    subst_vars
    exact pull_exchange _ _ _ _ _ _ _ hv hw
  | head x _ ih =>
    obtain ⟨good,tail⟩ := List.forall_mem_cons.mp factors
    have pull := ih tail (pre ++ x.labels) (by rw [List.length_append,good.rank,len])
    simpa only [flat,List.flatMap_cons,List.append_assoc] using pull

private theorem Placed.fixed (h : Placed d a u xs ys r)
    {i : Nat} (hi : i < u) : r.target i = i := by
  induction h with
  | slot => rfl
  | exchange => exact ite_eq_left hi
  | head _ _ ih => exact ih (by omega)

theorem Placed.step (h : Placed d 0 d.bound xs ys r) (v : Valid ⟨d,xs⟩) (s : Bool) :
    r.step (frameOf d xs).n (flat xs,s) = (flat ys, s ^^ r.negative) := by
  have p : Pulls r (flat xs) (flat ys) := h.pulls v.kinds v.factors [] rfl
  have w := h.move.valid v
  refine Prod.ext ?_ rfl
  simp only [Rule.step,v.width,p.1]
  apply List.ext_getElem (by simp)
  intro i _ hi
  rw [List.getElem_map,List.getElem_range,p.2 i hi,List.getElem?_eq_getElem hi,Option.getD_some]
  exact h.fixed (w.flat_visible (List.getElem_mem hi))

theorem Dummy.step (h : Dummy d r) (v : Valid ⟨d,xs⟩) (s : Bool) :
    r.step (frameOf d xs).n (flat xs,s) =
      (flat (xs.map (Factor.rename r)), s ^^ r.negative) := by
  refine Prod.ext ?_ rfl
  simp only [Rule.step,v.width,h.source,flat,List.flatMap_map,Factor.rename,← List.map_flatMap]
  exact (List.map_map ..).symm.trans (congrArg (List.map r.target) (read_all _))

theorem LocalMove.step (h : LocalMove d xs ys b) (v : Valid ⟨d,xs⟩) (s : Bool) :
    ∃ g ∈ (frameOf d xs).steps, g (flat xs,s) = (flat ys,s ^^ b) := by
  obtain ⟨r,p,rfl⟩ := h.place 0 d.bound
  exact ⟨_,List.mem_map.mpr ⟨r,frame_rules.mpr (.inl ⟨ys,p⟩),rfl⟩,p.step v s⟩

/-- No spurious transition: each interval rule can be performed on the
given list of factors, without first assuming it is sorted. -/
theorem step_written (v : Valid ⟨d,xs⟩) (s : Bool) {g : State → State}
    (mem : g ∈ (frameOf d xs).steps) :
    ∃ ys b, Written d xs ys b ∧ ys.map Factor.kind = xs.map Factor.kind ∧
      g (flat xs,s) = (flat ys,s ^^ b) := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
  rcases frame_rules.mp hr with ⟨ys,p⟩ | h
  · exact ⟨ys,_,.localMove p.move,p.move.kinds,p.step v s⟩
  · exact ⟨_,_,.names xs h,by rw [List.map_map]; rfl,h.step v s⟩

end Canon.Tensor
