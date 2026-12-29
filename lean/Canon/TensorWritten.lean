import Canon.TensorNames

/-!
# Signed moves before layout

A slot operation or an equal-kind exchange may take place at any depth
in the written list. Unequal keys can be interchanged in either direction.
All dummy operations act on every factor at once.
-/

namespace Canon.Tensor

variable {d : Context} {xs ys zs : List Factor} {b c : Bool}

def Factor.pull (f : Factor) (g : SlotMove) : Factor :=
  ⟨f.kind, g.pull.map fun i => f.labels[i]?.getD 0⟩

/-- Elementary operations preserving the written list of kinds. -/
inductive LocalMove (d : Context) : List Factor → List Factor → Bool → Prop where
  | slot (f : Factor) (gs : List Factor) (g : SlotMove) (move : g ∈ (d.kind f.kind).moves) :
      LocalMove d (f::gs) (f.pull g::gs) g.negative
  | exchange (k : Nat) (u v : Word) (gs : List Factor) (commute : (d.kind k).ordered = false) :
      LocalMove d (⟨k,u⟩::⟨k,v⟩::gs) (⟨k,v⟩::⟨k,u⟩::gs) (d.kind k).odd
  | head (x : Factor) {us vs s} : LocalMove d us vs s → LocalMove d (x::us) (x::vs) s

/-- Written derivations use neither the compiled action nor a canonical
ordering. A strict swap in either direction exchanges different keys.
An equal-key exchange is legal precisely in one commuting kind. -/
inductive Written (d : Context) : List Factor → List Factor → Bool → Prop where
  | localMove {us vs s} : LocalMove d us vs s → Written d us vs s
  | sort {us vs s} : SortPath d us vs s → Written d us vs s
  | unsort {us vs s} : SortPath d us vs s → Written d vs us s
  | names (us) {r} : Dummy d r → Written d us (us.map (Factor.rename r)) r.negative
  | trans {us vs ws s t} : Written d us vs s → Written d vs ws t → Written d us ws (s ^^ t)

theorem Written.interchange (pre : List Factor) (x y : Factor) (post : List Factor)
    (legal : (d.kind x.kind).ordered = false ∨ (d.kind y.kind).ordered = false) :
    Written d (pre ++ x::y::post) (pre ++ y::x::post) (crossing d x y) := by
  have prefixPath {us vs s} (h : SortPath d us vs s) :
      SortPath d (pre ++ us) (pre ++ vs) s := by
    induction pre with
    | nil => exact h
    | cons z zs ih => exact .head z ih
  rcases Nat.lt_trichotomy (key d y) (key d x) with lt | eq | gt
  · exact .sort (prefixPath (.swap _ _ _ lt))
  · obtain ⟨i,u⟩ := x
    obtain ⟨j,v⟩ := y
    simp only [key] at eq
    have same : i = j := by grind
    subst j
    have move : LocalMove d (⟨i,u⟩::⟨i,v⟩::post) (⟨i,v⟩::⟨i,u⟩::post) (crossing d ⟨i,u⟩ ⟨i,v⟩) := by
      simp only [crossing, Bool.and_self]
      exact .exchange _ _ _ _ (legal.elim id id)
    apply Written.localMove
    clear prefixPath
    induction pre with
    | nil => exact move
    | cons f fs ih => exact .head f ih
  · have eq : crossing d x y = crossing d y x := Bool.and_comm _ _
    rw [eq]
    exact .unsort (prefixPath (.swap _ _ _ gt))

theorem Valid.permute (h : Valid ⟨d,xs⟩) (p : ys.Perm xs) : Valid ⟨d,ys⟩ :=
  ⟨h.kinds,h.names,fun f hf => h.factors f (p.subset hf),
    ((p.flatMap_right Factor.labels).filter d.required).trans h.usage⟩

theorem Valid.move {f : Factor} {g : SlotMove}
    (h : Valid ⟨d,xs⟩) (hf : f ∈ xs) (move : g ∈ (d.kind f.kind).moves) :
    g.Valid (d.kind f.kind).slots := by
  have i : f.kind < d.kinds.length := (h.factors f hf).1
  have k : d.kind f.kind ∈ d.kinds := by
    simp only [Context.kind,List.getElem?_eq_getElem i,Option.getD_some]
    exact List.getElem_mem i
  exact (h.kinds _ k).2 g move

theorem read_all (x : Word) : (List.range x.length).map (fun i => x[i]?.getD 0) = x := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp [List.getElem?_eq_getElem hi]

theorem Factor.Valid.pull {f : Factor} {g : SlotMove} (h : f.Valid d)
    (v : g.Valid (d.kind f.kind).slots) :
    (f.pull g).Valid d ∧ (f.pull g).labels.Perm f.labels := by
  refine ⟨⟨h.1,?_⟩,?_⟩
  · change (g.pull.map _).map (d.types[·]?) = (d.kind f.kind).slots.map some
    rw [List.map_map,← v.2]
    apply List.map_congr_left
    intro i hi
    have lt := List.mem_range.mp (v.1.subset hi)
    have l : i < f.labels.length := h.rank.symm ▸ lt
    have eq := congrArg (·[i]?) h.2
    simpa [List.getElem?_eq_getElem lt, List.getElem?_eq_getElem l] using eq
  · have p := v.1.map (fun i => f.labels[i]?.getD 0)
    rw [← h.rank,read_all] at p
    exact p

theorem LocalMove.kinds (h : LocalMove d xs ys b) :
    ys.map Factor.kind = xs.map Factor.kind := by
  induction h with
  | slot | exchange => rfl
  | head _ _ ih => rw [List.map_cons,List.map_cons,ih]

theorem LocalMove.valid (h : LocalMove d xs ys b) (v : Valid ⟨d,xs⟩) : Valid ⟨d,ys⟩ := by
  suffices ∀ (us vs : List Factor) (s : Bool), LocalMove d us vs s →
      (∀ f ∈ us, f.Valid d) →
      (∀ f ∈ vs, f.Valid d) ∧ (vs.flatMap Factor.labels).Perm (us.flatMap Factor.labels) by
    obtain ⟨facs,perm⟩ := this _ _ _ h v.factors
    exact ⟨v.kinds,v.names,facs,(perm.filter _).trans v.usage⟩
  intro us vs s move
  induction move with
  | slot f gs g m =>
    intro vf
    have fgood := vf f (.head _)
    have k : d.kind f.kind ∈ d.kinds := by
      simp only [Context.kind,List.getElem?_eq_getElem fgood.1,Option.getD_some]
      exact List.getElem_mem _
    obtain ⟨good,perm⟩ := fgood.pull ((v.kinds _ k).2 _ m)
    exact ⟨List.forall_mem_cons.mpr ⟨good,(List.forall_mem_cons.mp vf).2⟩,
      perm.append_right _⟩
  | exchange k u w fs _ =>
    intro vf
    have p : (⟨k,w⟩::⟨k,u⟩::fs).Perm (⟨k,u⟩::⟨k,w⟩::fs) := .swap _ _ _
    exact ⟨fun f hf => vf f (p.subset hf),p.flatMap_right _⟩
  | head x _ ih =>
    intro vf
    obtain ⟨hx,tail⟩ := List.forall_mem_cons.mp vf
    obtain ⟨good,perm⟩ := ih tail
    exact ⟨List.forall_mem_cons.mpr ⟨hx,good⟩,perm.append_left _⟩

theorem Written.valid (h : Written d xs ys b) (v : Valid ⟨d,xs⟩) : Valid ⟨d,ys⟩ := by
  induction h with
  | localMove move => exact move.valid v
  | sort path => exact v.permute path.perm
  | unsort path => exact v.permute path.perm.symm
  | names _ name => exact name.valid v
  | trans _ _ left right => exact right (left v)

end Canon.Tensor
