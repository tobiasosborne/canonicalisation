import Canon.TensorAction

/-!
# Dummy substitutions on written products

Metric flips and adjacent whole-pair exchanges preserve the label type
table and permute the required names. In particular no hidden occurrence
label can become visible in a written monomial.
-/

namespace Canon.Tensor

variable {d : Context} {r : Rule} {f : Factor}

private theorem length_pairs (d : Context) : d.pairs.length = d.pairCount := by
  simp only [Context.pairs, Context.pairCount, List.length_flatMap, List.length_replicate]
  suffices ∀ (xs : List Space) (i : Nat),
      ((xs.zipIdx i).map (fun p => p.1.pairs)).sum = (xs.map Space.pairs).sum from this _ _
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih => intro i; simp [List.zipIdx_cons, ih]

abbrev PairList := List (Nat × Option Bool)
def alphabet (ps : PairList) := ps.flatMap fun p => [p.1, p.1]

private theorem alphabet_length (ps : PairList) : (alphabet ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [alphabet, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at *
    omega

theorem Context.types_length (d : Context) : d.types.length = d.bound := by
  change (d.names.map Name.typeId ++ alphabet d.pairs).length = _
  rw [List.length_append, List.length_map, alphabet_length, length_pairs, Context.bound]

theorem Factor.Valid.visible (h : f.Valid d) {i : Nat} (hi : i ∈ f.labels) : i < d.bound := by
  have mem :
    d.types[i]? ∈ (d.kind f.kind).slots.map some := by rw [← h.2]; exact List.mem_map_of_mem hi
  obtain ⟨_,_,eq⟩ := List.mem_map.mp mem
  rw [← d.types_length]
  exact (List.getElem?_eq_some_iff.mp eq.symm).choose

/-- Two elementary operations on the dummy names. The length of the
prefix is in *pairs*, and starts after the fixed and free names. -/
inductive Dummy (d : Context) : Rule → Prop where
  | flip (pre post : PairList) (t : Nat) (b : Bool)
      (atPair : d.pairs = pre ++ (t,some b)::post) :
      Dummy d (.metric (d.names.length + 2 * pre.length) b)
  | swap (pre post : PairList) (t : Nat) (a b : Option Bool)
      (adjacent : d.pairs = pre ++ (t,a)::(t,b)::post) :
      Dummy d (.rename (d.names.length + 2 * pre.length))

private theorem mem_metrics (ps : PairList) (a : Nat) : r ∈ metrics a ps ↔
    ∃ (pre post : PairList) (t : Nat) (b : Bool), ps = pre ++ (t,some b)::post ∧
      r = .metric (a + 2 * pre.length) b := by
  induction ps generalizing a with
  | nil => simp [metrics]
  | cons p ps ih =>
    have step : r ∈ metrics a (p::ps) ↔
        (∃ b, p.2 = some b ∧ r = .metric a b) ∨ r ∈ metrics (a+2) ps := by
      cases p with
      | mk t s => cases s <;> simp [metrics]
    rw [step, ih]
    constructor
    · rintro (⟨b,hb,rfl⟩ | ⟨pre,post,t,b,hp,rfl⟩)
      · exact ⟨[],ps,p.1,b,by simp [← hb], by simp⟩
      · exact ⟨p::pre,post,t,b,by simp [hp],by congr 1; simp; omega⟩
    · rintro ⟨pre,post,t,b,hp,rfl⟩
      cases pre with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at hp
        exact .inl ⟨b,by simp [hp.1],by simp⟩
      | cons q qs =>
        exact .inr ⟨qs,post,t,b,(List.cons.inj hp).2,by congr 1; simp; omega⟩

private theorem mem_renames (ps : PairList) (a : Nat) : r ∈ renames a ps ↔
    ∃ (pre post : PairList) (t : Nat) (b c : Option Bool), ps = pre ++ (t,b)::(t,c)::post ∧
      r = .rename (a + 2 * pre.length) := by
  induction ps generalizing a with
  | nil => simp [renames]
  | cons p ps ih =>
    have step : r ∈ renames a (p::ps) ↔
        (∃ q qs, ps = q::qs ∧ p.1 = q.1 ∧ r = .rename a) ∨ r ∈ renames (a+2) ps := by
      cases ps with
      | nil => simp [renames]
      | cons q qs =>
        rw [renames]
        split <;> simp only [List.mem_cons,List.cons.injEq] <;> grind
    rw [step, ih]
    constructor
    · rintro (⟨q,qs,rfl,hq,rfl⟩ | ⟨pre,post,t,b,c,hp,rfl⟩)
      · exact ⟨[],qs,p.1,p.2,q.2,by simp; exact Prod.ext hq.symm rfl, by simp⟩
      · exact ⟨p::pre,post,t,b,c,by simp [hp],by congr 1; simp; omega⟩
    · rintro ⟨pre,post,t,b,c,hp,rfl⟩
      cases pre with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at hp
        exact .inl ⟨(t,c),post,hp.2,by simp [hp.1],by simp⟩
      | cons q qs =>
        exact .inr ⟨qs,post,t,b,c,(List.cons.inj hp).2,by congr 1; simp; omega⟩

theorem dummy_iff : Dummy d r ↔
    r ∈ metrics d.names.length d.pairs ∨ r ∈ renames d.names.length d.pairs := by
  rw [mem_metrics,mem_renames]
  constructor
  · intro h
    cases h with
    | flip pre post t b hp => exact .inl ⟨pre,post,t,b,hp,rfl⟩
    | swap pre post t a b hp => exact .inr ⟨pre,post,t,a,b,hp,rfl⟩
  · rintro (⟨pre,post,t,b,hp,rfl⟩ | ⟨pre,post,t,a,b,hp,rfl⟩)
    · exact .flip pre post t b hp
    · exact .swap pre post t a b hp

theorem Dummy.source (h : Dummy d r) (i : Nat) : r.source i = i := by cases h <;> rfl

private theorem Dummy.interval (h : Dummy d r) :
    ∃ (l p : List Nat) (w t : Nat), d.names.length ≤ l.length ∧
      d.types = l ++ (List.replicate (w+w) t ++ p) ∧ r.target = Rule.swapBlocks l.length w := by
  cases h with
  | flip pre post t b hp =>
    refine ⟨d.names.map Name.typeId ++ alphabet pre, alphabet post,1,t,by simp,?_,?_⟩
    · simp [alphabet,Context.types,hp,List.replicate_succ]
    · rw [List.length_append,List.length_map,alphabet_length]; rfl
  | swap pre post t a b hp =>
    refine ⟨d.names.map Name.typeId ++ alphabet pre, alphabet post,2,t,by simp,?_,?_⟩
    · simp [alphabet,Context.types,hp,List.replicate_succ]
    · rw [List.length_append,List.length_map,alphabet_length]; rfl

theorem Dummy.types (h : Dummy d r) (i : Nat) : d.types[r.target i]? = d.types[i]? := by
  obtain ⟨l,p,w,t,_,eq,hr⟩ := h.interval
  rw [hr]
  have same (j : Nat) (lo : l.length ≤ j) (hi : j < l.length + w + w) :
      d.types[j]? = some t := by
    rw [eq,List.getElem?_append_right lo,List.getElem?_append_left (by simp; omega),
      List.getElem?_replicate,ite_eq_left (by omega)]
  unfold Rule.swapBlocks
  split
  · rfl
  split
  · exact (same _ (by omega) (by omega)).trans (same _ (by omega) (by omega)).symm
  split
  · exact (same _ (by omega) (by omega)).trans (same _ (by omega) (by omega)).symm
  · rfl

theorem Dummy.required (h : Dummy d r) : d.required ∘ r.target = d.required := by
  obtain ⟨l,p,w,t,le,_,hr⟩ := h.interval
  funext i
  simp only [Function.comp_apply, Context.required,hr]
  by_cases small : i < l.length
  · simp only [Rule.swapBlocks,ite_eq_left small]
  have large : d.names.length ≤ Rule.swapBlocks l.length w i := by
    unfold Rule.swapBlocks
    grind
  rw [List.getElem?_eq_none large,List.getElem?_eq_none (by omega : d.names.length ≤ i)]

theorem Dummy.perm (h : Dummy d r) : (d.once.map r.target).Perm d.once := by
  have inv (i : Nat) : r.target (r.target i) = i := by
    obtain ⟨l,p,w,t,_,_,hr⟩ := h.interval
    rw [hr]; unfold Rule.swapBlocks
    grind
  have hit {i : Nat} (hi : i ∈ d.once) : r.target i ∈ d.once := by
    obtain ⟨lt,req⟩ := List.mem_filter.mp hi
    have le := List.mem_range.mp lt
    have l : r.target i < d.bound := by
      obtain ⟨u,p,w,t,_,eq,hr⟩ := h.interval
      have size := d.types_length
      rw [eq, List.length_append,List.length_append,List.length_replicate] at size
      rw [hr]; unfold Rule.swapBlocks
      grind
    exact List.mem_filter.mpr ⟨List.mem_range.mpr l, (congrFun h.required i).trans req⟩
  have nd : d.once.Nodup := List.Pairwise.filter _ List.nodup_range
  have nd' : (d.once.map r.target).Nodup := List.pairwise_map.mpr (nd.imp
    (fun {i j} neq eq => neq ((inv i).symm.trans ((congrArg r.target eq).trans (inv j)))))
  apply (List.perm_ext_iff_of_nodup nd' nd).mpr
  intro i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact hit hj
  · exact fun hi => List.mem_map.mpr ⟨r.target i,hit hi,inv i⟩

def Factor.rename (r : Rule) (f : Factor) : Factor := ⟨f.kind, f.labels.map r.target⟩

theorem Dummy.valid {xs : List Factor} (h : Dummy d r) (v : Valid ⟨d,xs⟩) :
    Valid ⟨d,xs.map (Factor.rename r)⟩ := by
  refine ⟨v.kinds,v.names,?_,?_⟩
  · intro f hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    have mem := v.factors g hg
    refine ⟨mem.1,?_⟩
    change (g.labels.map r.target).map (d.types[·]?) = (d.kind g.kind).slots.map some
    rw [List.map_map,← mem.2]
    exact List.map_congr_left fun i _ => h.types i
  · simp only [Term.labels,List.flatMap_map,Factor.rename,← List.map_flatMap,
      List.filter_map,h.required]
    exact (v.usage.map _).trans h.perm

end Canon.Tensor
