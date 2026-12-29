import Canon.Covariant.Search

/-!
# Transfer a query across the search

A one-step simulation may carry an outstanding sign until the moved
factor is read. A pair of simulations transfers *all* terminal signs,
which makes cancellation invariant. Hence an arbitrary scalar function
on keys extends to a symmetric function on the original words.
-/
namespace Canon.Covariant

def readback (g : Word → Rat) (w : Word) : Rat :=
  match canonical w with
  | none => 0
  | some (k,q) => q * g k

namespace Search

abbrev Relation := Placement → Placement → Prop

structure Simulation (R : Relation) (b : Bool) : Prop where
  step : ∀ {s t}, R s t → ∀ p ∈ next s, ∃ q ∈ next t, p.1 = q.1 ∧ R p.2 q.2
  terminal : ∀ {s t}, R s t → s.rest = [] → key s = key t ∧ t.neg = (s.neg ^^ b)

def Covers (R : Relation) (xs ys : States) :=
  ∀ s ∈ xs, ∃ t ∈ ys, R s t

def Transfers (b : Bool) (xs ys : States) :=
  ∀ s ∈ xs, ∃ t ∈ ys, key s = key t ∧ t.neg = (s.neg ^^ b)

variable {R : Relation} {b : Bool} {xs ys : States}

theorem Simulation.advance (h : Simulation R b) (c : Covers R xs ys) :
    ∀ p ∈ xs.flatMap next, ∃ q ∈ ys.flatMap next, p.1 = q.1 ∧ R p.2 q.2 := by
  intro p hp
  obtain ⟨s,hs,m⟩ := List.mem_flatMap.mp hp
  obtain ⟨t,ht,rel⟩ := c s hs
  obtain ⟨q,hq,out⟩ := h.step rel p m
  exact ⟨q,List.mem_flatMap.mpr ⟨t,ht,hq⟩,out⟩

theorem Simulation.retain (h : Simulation R b) (c : Covers R xs ys) (d : Covers R ys xs) :
    Covers R (retain (xs.flatMap next)) (retain (ys.flatMap next)) := by
  intro s hs
  obtain ⟨p,hp,rfl,lo⟩ := retain_iff.mp hs
  obtain ⟨q,hq,eq,rel⟩ := h.advance c p hp
  refine ⟨q.2,retain_iff.mpr ⟨q,hq,rfl,?_⟩,rel⟩
  intro u hu
  obtain ⟨v,hv,e,_⟩ := h.advance d u hu
  rw [← eq, e]
  exact lo v hv

theorem remaining {n : Nat} (h : ∀ s ∈ xs, s.rest.length = n + 1) :
    ∀ t ∈ retain (xs.flatMap next), t.rest.length = n := by
  intro t ht
  obtain ⟨p,hp,rfl⟩ := retained ht
  obtain ⟨s,hs,m⟩ := List.mem_flatMap.mp hp
  rw [(branch_code m).2,h s hs]; rfl

theorem Simulation.transfer (h : Simulation R b) (c : Covers R xs ys) (d : Covers R ys xs)
    {n : Nat} (len : ∀ s ∈ xs, s.rest.length = n) :
    Transfers b (search n xs) (search n ys) := by
  induction n generalizing xs ys with
  | zero =>
    intro s hs
    obtain ⟨t,ht,m⟩ := c s hs
    exact ⟨t,ht,h.terminal m (List.eq_nil_of_length_eq_zero (len s hs))⟩
  | succ n ih =>
    rw [search,search]
    exact ih (h.retain c d) (h.retain d c) (remaining len)

variable {s : Placement} {w v : Word}

def Same (xs : States) (s : Placement) := ∀ t ∈ xs, t.neg = s.neg

open Classical in
theorem read (g : Word → Rat) (hs : s ∈ finals w) :
    readback g w = if Same (finals w) s then sign s.neg * g (key s) else 0 := by
  have good := common w
  unfold readback canonical
  change (match (match finals w with
    | [] => none
    | u :: us =>
      if us.any (fun t => t.neg != u.neg && key t == key u)
      then some (key u, (0 : Rat)) else some (key u, sign u.neg)) with
    | none => 0
    | some (k,q) => q * g k) = _
  cases he : finals w with
  | nil => rw [he] at hs; contradiction
  | cons u us =>
    rw [he] at good hs
    dsimp only
    by_cases opposed : us.any (fun t => t.neg != u.neg && key t == key u) = true
    · rw [ite_eq_left opposed]
      obtain ⟨t,ht,ne⟩ := List.any_eq_true.mp opposed
      have diff : ¬ Same (u :: us) s := by
        intro same
        have a := same u List.mem_cons_self
        have b := same t (List.mem_cons_of_mem _ ht)
        simp [a,b] at ne
      simp [diff]
    · rw [ite_eq_right opposed]
      have same : Same (u :: us) u := by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | m
        · rfl
        · apply Classical.byContradiction
          intro ne
          apply opposed
          refine List.any_eq_true.mpr ⟨t,m,?_⟩
          simp [ne,good t (List.mem_cons_of_mem _ m) u List.mem_cons_self]
      have ok : Same (u :: us) s := fun t ht => (same t ht).trans (same s hs).symm
      simp only [ok, ↓reduceIte,same s hs,good s hs u List.mem_cons_self]

theorem Transfers.same {t : Placement} (h : Transfers b xs ys) (d : Transfers b ys xs)
    (e : t.neg = (s.neg ^^ b)) : Same xs s ↔ Same ys t := by
  constructor
  · intro hx u hu
    obtain ⟨v,hv,_,eq⟩ := d u hu
    have := hx v hv
    grind
  · intro hy u hu
    obtain ⟨v,hv,_,eq⟩ := h u hu
    have := hy v hv
    cases b <;> simp_all

theorem Simulation.equivariant (h : Simulation R b) (g : Word → Rat) (len : w.length = v.length)
    (c : R ⟨[],w,false⟩ ⟨[],v,false⟩) (d : R ⟨[],v,false⟩ ⟨[],w,false⟩) :
    readback g v = sign b * readback g w := by
  have cv : Covers R (start w) (start v) := by simpa [Covers,start]
  have cw : Covers R (start v) (start w) := by simpa [Covers,start]
  have f : Transfers b (finals w) (finals v) := by
    unfold finals
    rw [← len]; exact h.transfer cv cw (by simp [start])
  have r : Transfers b (finals v) (finals w) := by
    unfold finals
    rw [len]; exact h.transfer cw cv (by simp [start])
  by_cases z : finals w = []
  · have zv : finals v = [] := by
      cases ev : finals v with
      | nil => rfl
      | cons t ts =>
        rw [ev,z] at r
        obtain ⟨u,hu,_⟩ := r t List.mem_cons_self
        contradiction
    simp [readback,canonical,
      show search w.length [⟨[],w,false⟩] = [] from z,
      show search v.length [⟨[],v,false⟩] = [] from zv]
  · obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ z
    obtain ⟨t,ht,e,neg⟩ := f s hs
    rw [read g ht,read g hs]
    by_cases same : Same (finals w) s
    · rw [ite_eq_left ((f.same r neg).mp same), ite_eq_left same,neg,sign_mul,e]
      grind
    · rw [ite_eq_right (mt (f.same r neg).mpr same), ite_eq_right same,Rat.mul_zero]

end Search
end Canon.Covariant
