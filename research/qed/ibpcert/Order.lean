import Replay

/-! Syntactic coverage of the DAG, independent of all field assumptions. -/
set_option autoImplicit false
namespace Cert

def openAt (m : Table) (i : Node) := ∃ p, m[i]? = some (some p)
def closedAt (m : Table) (i : Node) := m[i]? = some none

structure Retains (m m' : Table) : Prop where
  openSlot : ∀ i, openAt m i → openAt m' i
  closedSlot : ∀ i, closedAt m i → closedAt m' i

def Needed (xs : List Edge) (j : Node) :=
  ∃ x ∈ xs, P.trim x.1 ≠ [] ∧ orient x.2 = j

/-- In reverse flow a row precedes every nonterminal it needs. -/
inductive Ordered : List Node → Prop
  | nil : Ordered []
  | cons {i : Node} {is : List Node} {r : Eqn}
      (nonterminal : master i = false) (fresh : i ∉ is)
      (generated : rule i = some r) (pivot : P.trim r.pivot ≠ [])
      (later : ∀ j, Needed r.rhs j → master j = true ∨ j ∈ is)
      (tail : Ordered is) : Ordered (i :: is)

variable {m m' : Table} {i j : Node}

theorem credit_retains {p : P} (ok : credit m i p = some m') :
    Retains m m' ∧ openAt m' (orient i) := by
  unfold credit at ok
  dsimp only at ok
  split at ok
  · contradiction
  · rename_i q look
    cases ok
    have now : openAt (m.insert (orient i) (some (P.add p q))) (orient i) := by
      exact ⟨P.add p q, by simp⟩
    refine ⟨⟨?_,?_⟩, now⟩
    · intro k old
      by_cases h : orient i = k
      · exact h ▸ now
      · simpa [openAt, Std.TreeMap.getElem?_insert, h] using old
    · intro k old
      by_cases h : orient i = k
      · subst k
        simp [read, show m[orient i]? = some none from old] at look
      · simpa [closedAt, Std.TreeMap.getElem?_insert, h] using old

theorem distribute_retains (t : P) (xs : List Edge) (ok : distribute t xs m = some m') :
    Retains m m' ∧ ∀ j, Needed xs j → openAt m' j := by
  induction xs generalizing m with
  | nil =>
    cases ok
    exact ⟨⟨fun _ h => h, fun _ h => h⟩, by simp [Needed]⟩
  | cons x xs ih =>
    obtain ⟨p,i⟩ := x
    rw [distribute] at ok
    split at ok
    · rename_i z
      obtain ⟨keep,tail⟩ := ih ok
      refine ⟨keep,fun j h => tail j ?_⟩
      obtain ⟨x,hx,nz,rfl⟩ := h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (nz (List.isEmpty_iff.mp z)).elim
      · exact ⟨x,hx,nz,rfl⟩
    · split at ok
      · contradiction
      · rename_i _ cr
        obtain ⟨k₁,here⟩ := credit_retains cr
        obtain ⟨k₂,tail⟩ := ih ok
        refine ⟨⟨fun j h => k₂.openSlot j (k₁.openSlot j h),
          fun j h => k₂.closedSlot j (k₁.closedSlot j h)⟩,?_⟩
        rintro j ⟨x,hx,nz,rfl⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact k₂.openSlot _ here
        · exact tail _ ⟨x,hx,nz,rfl⟩

theorem run_order {is : List Node} (ok : run is m = some m')
    (done : m'.toList.all (fun x => settled x.1 x.2) = true) :
    Ordered is ∧ (∀ j, closedAt m j → j ∉ is) ∧
                 (∀ j, openAt m j → master j = true ∨ j ∈ is) := by
  induction is generalizing m with
  | nil =>
    cases ok
    refine ⟨.nil, by simp, ?_⟩
    rintro j ⟨p,h⟩
    have mem := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h
    have check := List.all_eq_true.mp done _ mem
    exact .inl (Bool.and_eq_true_iff.mp check).1
  | cons i is ih =>
    rw [run] at ok
    split at ok
    · contradiction
    rename_i k st
    obtain ⟨tail,closed,pending⟩ := ih ok
    unfold step at st
    split at st
    · contradiction
    rename_i nm
    split at st
    · rename_i p r lookup use
      dsimp only at st
      split at st
      · rename_i div
        have nz := (Bool.and_eq_true_iff.mp div).1
        simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at nz
        obtain ⟨keep,each⟩ := distribute_retains _ _ st
        have fresh := closed i (keep.closedSlot i (by simp [closedAt]))
        refine ⟨.cons (by simpa using nm) fresh use nz (fun j h => pending _ (each j h)) tail,
          ?_,?_⟩
        · intro j hj
          have ne : i ≠ j := by
            intro eq
            subst j
            unfold closedAt at hj
            simp [lookup] at hj
          have past := closed j (keep.closedSlot j (by
            simpa [closedAt, Std.TreeMap.getElem?_insert, ne] using hj))
          simp [Ne.symm ne, past]
        · intro j hj
          by_cases h : i = j
          · exact .inr (by simp [h])
          · have k := pending j (keep.openSlot j (by
              simpa [openAt, Std.TreeMap.getElem?_insert, h] using hj))
            exact k.imp_right (List.mem_cons_of_mem _)
      · contradiction
    · contradiction

theorem replay_order {scale : P} {steps : List Node} {xs : List Term} {c : Claim}
    (ok : replay scale steps xs c = true) : Ordered steps := by
  unfold replay at ok
  split at ok
  · contradiction
  dsimp only at ok
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · contradiction
  split at ok
  · contradiction
  rename_i _ flowOk
  exact (run_order flowOk ok).1

end Cert
