import Canon.SparseOrder

/-!
# The graph actually carried by a checked tensor

Recover vertices from the ordered factors, colours from kind identifiers,
and adjacency from paired labels on the rows. Acceptance proves that the
reported vertex map is an isomorphism of these graphs. The lower bound
thus counts actual automorphisms, with no hypothesis about the generator
of certificates, its proposal tables, or its graph representation.
-/

namespace Canon.Sparse.Incidence
open Tensor Count

def mate (x : Nat) := if x % 2 = 0 then x + 1 else x - 1

def row (xs : List Factor) (i : Nat) : Factor := xs[i]?.getD ⟨0,[]⟩

def Adj (xs : List Factor) (i j : Nat) :=
  ∃ x ∈ (row xs i).labels, mate x ∈ (row xs j).labels

structure Iso (xs ys : List Factor) (p : Nat → Nat) : Prop where
  perm : ((List.range xs.length).map p).Perm (List.range ys.length)
  kinds : ∀ i, i < xs.length → (row xs i).kind = (row ys (p i)).kind
  edges : ∀ i j, i < xs.length → j < xs.length → (Adj xs i j ↔ Adj ys (p i) (p j))

variable {d : Context} {xs ys zs : List Factor} {p q : Nat → Nat}
  {m i : Nat} {ps : List Pair} {x y : Factor} {b : Bool}

theorem Iso.refl (xs : List Factor) : Iso xs xs id :=
  ⟨by simp,fun _ _ => rfl,fun _ _ _ _ => Iff.rfl⟩

theorem Iso.trans (h : Iso xs ys p) (t : Iso ys zs q) : Iso xs zs (q ∘ p) := by
  have inside {i} (hi : i < xs.length) : p i < ys.length :=
    List.mem_range.mp (h.perm.subset (List.mem_map_of_mem (List.mem_range.mpr hi)))
  refine ⟨?_,fun i hi => (h.kinds i hi).trans (t.kinds _ (inside hi)),?_⟩
  · simpa only [List.map_map] using (h.perm.map q).trans t.perm
  · exact fun i j hi hj => (h.edges i j hi hj).trans (t.edges _ _ (inside hi) (inside hj))

private theorem table_perm (h : (ps.map Prod.fst).Perm (List.range m)) :
    (table ps).Perm (List.range (2*m)) := by
  have signs (qs : List Pair) :
      (table qs).Perm (table (qs.map fun z => (z.1,false))) := by
    induction qs with
    | nil => exact .nil
    | cons z qs ih =>
      have block : (ends z).Perm (ends (z.1,false)) := by
        obtain ⟨x,b⟩ := z
        cases b
        · exact .refl _
        · exact .swap _ _ _
      exact block.append ih
  have perm := (h.map fun x => (x,false)).flatMap_right ends
  rw [← identity_table m]
  exact (signs ps).trans (by simpa only [table,List.map_map,Function.comp_def] using perm)

private theorem pair_get (qs : List Pair) (n r : Nat) (lt : r < 2) :
    (table qs)[2*n+r]? = qs[n]?.bind fun z => (ends z)[r]? := by
  induction qs generalizing n with
  | nil => simp [table]
  | cons z qs ih =>
    have len : (ends z).length = 2 := by simp [ends]; split <;> rfl
    change (ends z ++ table qs)[2*n+r]? = _
    cases n with
    | zero => simp [List.getElem?_append_left (show r < (ends z).length by omega)]
    | succ n =>
      rw [List.getElem?_append_right (by omega),len,
        show 2*(n+1)+r-2 = 2*n+r by omega,ih]
      rfl

private theorem mate_lookup (qs : List Pair) (n : Nat) :
    mate (lookup (table qs) n) = lookup (table qs) (mate n) := by
  have pairs (i : Nat) :
      mate (lookup (table qs) (2*i)) = lookup (table qs) (2*i+1) := by
    unfold lookup
    rw [show (table qs)[2*i]? = qs[i]?.bind (fun z => (ends z)[0]?) from pair_get qs i 0 (by decide),
      pair_get qs i 1 (by decide)]
    cases qs[i]? with
    | none => simp [mate]
    | some z =>
      obtain ⟨a,b⟩ := z
      cases b <;> simp [mate,ends] <;> omega
  by_cases even : n % 2 = 0
  · have right : mate n = 2*(n/2)+1 := by simp [mate,even]; omega
    exact (congrArg (fun a => mate (lookup (table qs) a)) (show n = 2*(n/2) by omega)).trans
      ((pairs _).trans (congrArg (lookup (table qs)) right.symm))
  · have inv (x : Nat) : mate (mate x) = x := by unfold mate; split <;> split <;> omega
    have right : mate n = 2*(n/2) := by simp [mate,even]; omega
    have h := pairs (n/2)
    rw [← right,show mate n + 1 = n by simp [mate,even]; omega] at h
    rw [← h,inv]

private theorem pull_perm {steps : List Nat}
    (kinds : ∀ k ∈ d.kinds, k.Valid d.spaces.length) (valid : x.Valid d)
    (ok : runRow d y steps x = some b) :
    x.kind = y.kind ∧ y.labels.Perm x.labels := by
  induction steps generalizing x b with
  | nil =>
    simp [runRow] at ok
    rw [ok.1]
    exact ⟨rfl,.refl _⟩
  | cons i steps ih =>
    rw [runRow] at ok
    split at ok
    · contradiction
    · rename_i g hit
      obtain ⟨_,path,rfl⟩ := Option.map_eq_some_iff.mp ok
      have inside : d.kind x.kind ∈ d.kinds := by
        simp only [Context.kind,List.getElem?_eq_getElem valid.1,Option.getD_some]
        exact List.getElem_mem valid.1
      obtain ⟨well,perm⟩ := valid.pull ((kinds _ inside).2 _ (List.mem_of_getElem? hit))
      obtain ⟨eq,h⟩ := ih well path
      exact ⟨eq,h.trans perm⟩

private theorem rows_perm
    (kinds : ∀ k ∈ d.kinds, k.Valid d.spaces.length)
    (valid : ∀ z ∈ xs, z.Valid d) (ok : rows d xs ys = some b) :
    xs.length = ys.length ∧ ∀ i, i < xs.length →
      (row xs i).kind = (row ys i).kind ∧ (row ys i).labels.Perm (row xs i).labels := by
  induction xs generalizing ys b with
  | nil =>
    cases ys with
    | nil => simp
    | cons => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [rows] at ok
      split at ok
      · contradiction
      · rename_i s hit
        obtain ⟨t,tail,rfl⟩ := Option.map_eq_some_iff.mp ok
        obtain ⟨len,rest⟩ := ih (fun z m => valid z (.tail _ m)) tail
        refine ⟨congrArg Nat.succ len,?_⟩
        rintro (_|i) h
        · exact pull_perm kinds (valid _ (.head _)) hit
        · exact rest i (Nat.lt_of_succ_lt_succ h)

private theorem translate (xs : List Factor) (i : Nat) (hi : i < xs.length) (ps : List Pair) :
    row (rename ps xs) i =
      ⟨(row xs i).kind, (row xs i).labels.map (lookup (table ps))⟩ := by
  simp [row,rename,substitute,List.getElem?_eq_getElem hi,lookup]

private theorem select (ys : List Factor) (u : List Nat) (hi : i < u.length) :
    row (shuffle ys u) i = row ys (act u.toArray i) := by
  simp [row,shuffle,act,List.getElem?_eq_getElem hi]

private theorem whole (u : List Nat) :
    (List.range u.length).map (act u.toArray) = u := by
  apply List.ext_getElem (by simp)
  intro j _ hj
  simp [act,List.getElem?_eq_getElem hj]

theorem accepts_iso {u : List Nat} (valid : Valid ⟨d,xs⟩) (plain : Plain d m)
    (ok : accepts d m xs ys u ps b) : Iso xs ys (act u.toArray) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at ok
  have good := permutes_sound ok.1.1
  have renamed := (rename_written plain good xs).valid valid
  obtain ⟨size,rows⟩ := rows_perm renamed.kinds renamed.factors ok.2
  have len : xs.length = u.length := by simpa [rename,substitute,shuffle] using size
  have read (i : Nat) (hi : i < xs.length) :
      (row xs i).kind = (row ys (act u.toArray i)).kind ∧
      (row ys (act u.toArray i)).labels.Perm ((row xs i).labels.map (lookup (table ps))) := by
    have h := rows i (by simpa [rename,substitute] using hi)
    rwa [translate _ _ hi,select _ _ (by omega)] at h
  have inj {x y : Nat} (eq : lookup (table ps) x = lookup (table ps) y) : x = y := by
    exact act_injective (g := (table ps).toArray) (n := 2*m) (by simpa using table_perm good)
      (by simpa [lookup,act] using eq)
  refine ⟨?_,fun i h => (read i h).1,?_⟩
  · rw [len,whole]
    exact permutes_sound ok.1.2
  · intro i j hi hj
    have atI {z : Nat} := (read i hi).2.mem_iff (a := z)
    have atJ {z : Nat} := (read j hj).2.mem_iff (a := z)
    constructor
    · rintro ⟨z,zi,zj⟩
      refine ⟨_,atI.mpr (List.mem_map_of_mem zi),atJ.mpr ?_⟩
      rw [mate_lookup]
      exact List.mem_map_of_mem zj
    · rintro ⟨z,zi,zj⟩
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (atI.mp zi)
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp (atJ.mp zj)
      rw [mate_lookup] at eq
      exact ⟨x,hx,(inj eq) ▸ hy⟩

variable {t : Term} {w : Witness}

/-- The checked transport and every loop act on exactly the displayed
ordered factors. No assumptions on their reconstruction are needed. -/
theorem checked_iso (ok : check t w) :
    Iso t.ordered (product t w) (act w.transport.image.toArray) ∧
    ∀ g ∈ maps w, Iso t.ordered t.ordered (act g) := by
  simp only [check, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq,
    List.all_eq_true, validate_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨valid,_⟩,names⟩,pairs⟩,_⟩,transport⟩,loops⟩,_⟩ := ok
  have plain : Plain t.ctx t.ctx.pairCount := ⟨names,pairs⟩
  have input : Valid ⟨t.ctx,t.ordered⟩ := valid.permute (layout_path _ _).perm
  refine ⟨accepts_iso input plain transport,?_⟩
  intro g mem
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mem
  exact accepts_iso input plain (loops a ma)

/-- Every distinct product counted by the checker is a colour-preserving
automorphism of the factor adjacency relation. Distinctness is inside
the actual finite vertex set. -/
theorem checked_automorphisms (ok : check t w) :
    ∃ f : Fin (bound w) → Nat → Nat, (∀ a, Iso t.ordered t.ordered (f a)) ∧
      ∀ a b, (∀ i, i < t.ordered.length → f a i = f b i) → a = b := by
  obtain ⟨f,gen,distinct⟩ := checked_bound ok
  have generated {p} (h : Generated (maps w) p) : Iso t.ordered t.ordered p := by
    induction h with
    | one => exact .refl _
    | step _ mem ih => exact ih.trans ((checked_iso ok).2 _ mem)
  refine ⟨f,fun a => generated (gen a),?_⟩
  intro a b eq
  apply distinct
  funext i
  by_cases hi : i < t.ordered.length
  · exact eq i hi
  · have le := Nat.le_of_not_gt hi
    have good := checked_permutations ok
    rw [(gen a).outside good le,(gen b).outside good le]

end Canon.Sparse.Incidence
