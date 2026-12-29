import Canon.Covariant.Words

/-!
# Tied placements and the signed output of the search

A simulation matches individual choices with the same code. Two
simulations in opposite directions suffice, even when stabilisers make
the multiplicities of paths irrelevant. Every final placement has the
same key, but both signs may occur.
-/
namespace Canon.Covariant.Search

abbrev Choice := Factor × Placement
abbrev States := List Placement

def branch (s : Placement) (a : Factor) (x : Bool × Factor) : Choice :=
  let slots := s.done.flatten ++ x.2
  (x.2.length :: x.2.map (fun i => slots.idxOf i),
   ⟨s.done ++ [x.2], s.rest.erase a, s.neg ^^ x.1⟩)

variable {s t : Placement} {a : Factor} {x : Bool × Factor} {xs ys : States}

theorem mem_next {p : Choice} : p ∈ next s ↔
    ∃ a ∈ s.rest, ∃ x ∈ turns a, branch s a x = p := by
  simp only [next, branch, List.mem_flatMap, List.mem_map]

def best (k : Factor) (ps : List Choice) :=
  ps.foldl (fun key x => if compare x.1 key == .lt then x.1 else key) k

theorem best_lower (ps : List Choice) (k : Factor) :
    best k ps ≤ k ∧ ∀ p ∈ ps, best k ps ≤ p.1 := by
  induction ps generalizing k with
  | nil => simp [best]
  | cons p ps ih =>
    let z := if compare p.1 k == .lt then p.1 else k
    have e : best k (p :: ps) = best z ps := rfl
    have h : z ≤ k ∧ z ≤ p.1 := by
      simp only [z, beq_iff_eq, Std.compare_eq_lt]
      split <;> grind
    rw [e]
    have low := ih z
    refine ⟨by grind, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | m
    · grind
    · exact low.2 q m

theorem best_member (ps : List Choice) (k : Factor) :
    best k ps = k ∨ ∃ p ∈ ps, best k ps = p.1 := by
  induction ps generalizing k with
  | nil => exact .inl rfl
  | cons p ps ih =>
    let z := if compare p.1 k == .lt then p.1 else k
    have e : best k (p :: ps) = best z ps := rfl
    rw [e]
    rcases ih z with eq|⟨q,hq,eq⟩
    · rw [eq]; unfold z; split
      · exact .inr ⟨p,List.mem_cons_self,rfl⟩
      · exact .inl rfl
    · exact .inr ⟨q,List.mem_cons_of_mem _ hq,eq⟩

theorem retain_iff {ps : List Choice} : s ∈ retain ps ↔
    ∃ p ∈ ps, s = p.2 ∧ ∀ q ∈ ps, p.1 ≤ q.1 := by
  cases ps with
  | nil => simp [retain]
  | cons p ps =>
    have low := best_lower ps p.1
    have good : ∀ q ∈ p :: ps, best p.1 ps ≤ q.1 := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | h
      · exact low.1
      · exact low.2 q h
    change s ∈ ((p :: ps).filter (fun x => x.1 == best p.1 ps)).map Prod.snd ↔ _
    constructor
    · intro h
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      obtain ⟨m,e⟩ := List.mem_filter.mp hq
      exact ⟨q,m,rfl,by rw [eq_of_beq e]; exact good⟩
    · rintro ⟨q,m,rfl,l⟩
      refine List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨m, beq_iff_eq.mpr ?_⟩,rfl⟩
      have upper := good q m
      have lower : q.1 ≤ best p.1 ps := by
        rcases best_member ps p.1 with h|⟨r,hr,h⟩
        · rw [h]; exact l p List.mem_cons_self
        · rw [h]; exact l r (List.mem_cons_of_mem _ hr)
      grind

/-- Prepending a previous prefix never changes the first occurrences
already recorded there. -/
theorem idx_append {i : Nat} {u : Factor} (h : i ∈ u) (v : Factor) :
    (u ++ v).idxOf i = u.idxOf i := by
  induction u with
  | nil => contradiction
  | cons j u ih =>
    simp only [List.cons_append, List.idxOf_cons]
    split
    · rfl
    · rename_i ne
      rw [ih ((List.mem_cons.mp h).resolve_left (by grind))]

theorem add_code (w : Word) (u : Factor) :
    rename (w ++ [u]) =
      rename w ++ [u.map (fun i => (w.flatten ++ u).idxOf i)] := by
  simp only [rename, List.flatten_append, List.flatten_singleton, List.map_append,
    List.map_singleton]
  congr 1
  apply List.map_congr_left
  intro t ht
  apply List.map_congr_left
  intro i hi
  exact idx_append (List.mem_flatten.mpr ⟨t,ht,hi⟩) _

def Uniform (n : Nat) (xs : States) :=
  (∀ s ∈ xs, s.rest.length = n) ∧ (∀ s ∈ xs, ∀ t ∈ xs, rename s.done = rename t.done)

theorem branch_code {p : Choice} (hp : p ∈ next s) :
    rename p.2.done = rename s.done ++ [p.1.tail] ∧ p.2.rest.length = s.rest.length - 1 := by
  obtain ⟨a,ha,x,_,rfl⟩ := mem_next.mp hp
  exact ⟨add_code s.done x.2, List.length_erase_of_mem ha⟩

theorem uniform {n : Nat} (h : Uniform n xs) :
    ∀ s ∈ search n xs, ∀ t ∈ search n xs, key s = key t := by
  induction n generalizing xs with
  | zero =>
    intro s hs t ht
    have a := List.eq_nil_of_length_eq_zero (h.1 s hs)
    have b := List.eq_nil_of_length_eq_zero (h.1 t ht)
    simpa [key,Placement.word,a,b] using h.2 s hs t ht
  | succ n ih =>
    rw [search]
    apply ih
    constructor
    · intro s hs
      obtain ⟨p,hp,rfl⟩ := retained hs
      obtain ⟨s,hs,m⟩ := List.mem_flatMap.mp hp
      rw [(branch_code m).2, h.1 s hs]; rfl
    · intro s hs t ht
      obtain ⟨p,hp,rfl,lo⟩ := retain_iff.mp hs
      obtain ⟨q,hq,rfl,hi⟩ := retain_iff.mp ht
      have pq := lo q hq
      have qp := hi p hp
      have eq : p.1 = q.1 := by grind
      obtain ⟨u,hu,m⟩ := List.mem_flatMap.mp hp
      obtain ⟨v,hv,m'⟩ := List.mem_flatMap.mp hq
      rw [(branch_code m).1,(branch_code m').1,h.2 u hu v hv,eq]

def start (w : Word) : States := [⟨[],w,false⟩]
def finals (w : Word) : States := search w.length (start w)

theorem common (w : Word) : ∀ s ∈ finals w, ∀ t ∈ finals w, key s = key t := by
  apply uniform
  simp [Uniform,start]

end Canon.Covariant.Search
