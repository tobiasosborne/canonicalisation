import Std

/-! Maximal marked intervals factor an open 1PI line into nonempty
blocks. Each block exports zero or one photon label. -/
namespace Forests

variable {α : Type}

def Touch (l r : List α) := ∃ x, x ∈ l ∧ x ∈ r

def Path (line : List α) := ∀ l r, line = l ++ r → l ≠ [] → r ≠ [] → Touch l r

/-- Each cut between blocks is covered by a pair of surviving tokens. -/
def Across (blocks : List (List α)) (port : List α → Option α) :=
  ∀ l r, blocks = l ++ r → l ≠ [] → r ≠ [] → Touch (l.filterMap port) (r.filterMap port)

structure Partition (blocks : List (List α)) (port : List α → Option α) : Prop where
  live : ∀ b ∈ blocks, b ≠ []
  inner : ∀ b ∈ blocks, Path b
  exports : ∀ b ∈ blocks, ∀ x, port b = some x → x ∈ b
  paired : ∀ l r, blocks = l ++ r → ∀ a ∈ l, ∀ b ∈ r,
    ∀ x ∈ a, x ∈ b → port a = some x ∧ port b = some x

private theorem nonempty (l : List (List α)) (a : l ≠ [])
    (live : ∀ b ∈ l, b ≠ []) : l.flatten ≠ [] := by
  obtain ⟨b,t,rfl⟩ := List.exists_cons_of_ne_nil a
  intro h
  exact live b (by simp) ((List.flatten_eq_nil_iff.mp h) b (by simp))

/-- A cut either falls strictly inside a block, or separates two blocks.
The former is covered by the block. The latter sees only exports. -/
theorem flatten_iff (bs : List (List α)) (port : List α → Option α)
    (part : Partition bs port) : Path bs.flatten ↔ Across bs port := by
  constructor
  · intro flat l r eq hl hr
    have split : bs.flatten = l.flatten ++ r.flatten := by rw [eq, List.flatten_append]
    obtain ⟨x,hx,hy⟩ := flat _ _ split
      (nonempty l hl fun b h => part.live b (by rw [eq]; simp [h]))
      (nonempty r hr fun b h => part.live b (by rw [eq]; simp [h]))
    obtain ⟨a,ha,xa⟩ := List.mem_flatten.mp hx
    obtain ⟨b,hb,xb⟩ := List.mem_flatten.mp hy
    obtain ⟨pa,pb⟩ := part.paired l r eq a ha b hb x xa xb
    exact ⟨x,List.mem_filterMap.mpr ⟨a,ha,pa⟩,List.mem_filterMap.mpr ⟨b,hb,pb⟩⟩
  · intro across
    have boundary (l r : List (List α)) (eq : bs = l ++ r)
        (hl : l.flatten ≠ []) (hr : r.flatten ≠ []) : Touch l.flatten r.flatten := by
      obtain ⟨x,hx,hy⟩ := across l r eq (by rintro rfl; exact hl rfl)
        (by rintro rfl; exact hr rfl)
      obtain ⟨a,ha,pa⟩ := List.mem_filterMap.mp hx
      obtain ⟨b,hb,pb⟩ := List.mem_filterMap.mp hy
      exact ⟨x, List.mem_flatten.mpr ⟨a,ha,part.exports a (by rw [eq]; simp [ha]) x pa⟩,
                List.mem_flatten.mpr ⟨b,hb,part.exports b (by rw [eq]; simp [hb]) x pb⟩⟩
    intro u v split hu hv
    rcases List.flatten_eq_append_iff.mp split with
      ⟨l,r,eq,rfl,rfl⟩ | ⟨l,p,x,q,r,eq,rfl,rfl⟩
    · exact boundary l r eq hu hv
    · cases p with
      | nil =>
        simp only [List.append_nil, List.nil_append] at *
        exact boundary l ((x::q)::r) eq hu hv
      | cons y p =>
        obtain ⟨z,left,right⟩ := part.inner ((y::p) ++ x::q)
          (by rw [eq]; simp) (y::p) (x::q) rfl (by simp) (by simp)
        exact ⟨z, List.mem_append_right _ left, List.mem_append_left _ right⟩

/-- There are no self-energy blocks outside the two terminal sites. -/
def InternalGaps (bs : List (List α)) (port : List α → Option α) :=
  (∀ a l, bs = a::l → port a ≠ none) ∧ (∀ r b, bs = r ++ [b] → port b ≠ none)

theorem contract_path (bs : List (List α)) (port : List α → Option α)
    (part : Partition bs port) (proper : 2 ≤ bs.length) :
    Path bs.flatten ↔ Path (bs.filterMap port) ∧ InternalGaps bs port := by
  rw [flatten_iff bs port part]
  constructor
  · intro across
    refine ⟨?_,?_,?_⟩
    · intro u v split hu hv
      obtain ⟨l,r,h,rfl,rfl⟩ := List.filterMap_eq_append_iff.mp split
      exact across l r h (by rintro rfl; exact hu rfl) (by rintro rfl; exact hv rfl)
    · intro a l h miss
      have hl : l ≠ [] := by rintro rfl; simp [h] at proper
      obtain ⟨x,hx,_⟩ := across [a] l h (by simp) hl
      simp [miss] at hx
    · intro r b h miss
      have hr : r ≠ [] := by rintro rfl; simp [h] at proper
      obtain ⟨x,_,hx⟩ := across r [b] h hr (by simp)
      simp [miss] at hx
  · rintro ⟨path,first,last⟩ l r eq hl hr
    apply path _ _ (by rw [eq, List.filterMap_append])
    · obtain ⟨a,t,rfl⟩ := List.exists_cons_of_ne_nil hl
      intro h
      exact first a (t ++ r) eq (List.filterMap_eq_nil_iff.mp h a (by simp))
    · obtain e | ⟨t,b,rfl⟩ := List.eq_nil_or_concat r
      · exact (hr e).elim
      intro h
      exact last (l++t) b (by rw [eq, List.concat_eq_append, List.append_assoc])
        (List.filterMap_eq_nil_iff.mp h b (by simp))

end Forests
