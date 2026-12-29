import Canon.Quartic.Index
import Canon.Quartic.Complete

/-! Independent verification of ranked binary directories. The stream
contains only a packed key and the cumulative end, with no supplied
automorphism order or explicit basis. -/
namespace Canon.Quartic.Directory

open Canon.QuarticCheck Matching

/-- The CLI splits one byte into two endpoint digits. -/
structure Cell where
  digits : List Nat
  stop : Nat
  deriving DecidableEq, Repr

def encode (n : Nat) (edges : List Nat) : List Nat :=
  ((pairs n).zip edges).flatMap fun (p,k) => List.replicate k p.2.val

def layout (n start : Nat) : List Row → List Cell
  | [] => []
  | r :: rs => ⟨encode n r.edges, start+r.dim⟩ :: layout n (start+r.dim) rs

def arrive (n : Nat) (digits : List Nat) : Option (List Nat) := do
  let edges ← Index.decode n (fun _ => 4) digits
  return (pairs n).map fun p => edges.count (p.1.val,p.2.val)

/-- The input omits the stabiliser order. Infer it using the checked
symmetry search. The resulting entry is the ordinary graph checker's. -/
def deriveRow (n : Nat) (edges : List Nat) (d : Nat) : Option (Compact.Claim × Entry) :=
  match realise n edges with
  | none => none
  | some M =>
    let profile := strong (ends M.val)
    match symmetries M.val profile with
    | none => none
    | some (s,k) =>
      let ts := s.map fun g => table g.val
      let l := label ts
      let basis := Compact.elements (n % 2 == 1) l
      if consistent ts l ∧ countFin (2 ^ n) (alive l) = d ∧ basis.length = d then
        some (⟨⟨n,edges,k,d⟩,basis⟩, ⟨total profile,k,d⟩)
      else none

theorem deriveRow_sound {n d : Nat} {edges : List Nat} {r : Compact.Claim} {e : Entry}
    (h : deriveRow n edges d = some (r,e)) :
    r.graph.edges = edges ∧ r.graph.dim = d ∧ Compact.checkRow n r = some e := by
  unfold deriveRow at h
  split at h
  · contradiction
  · rename_i M hm
    dsimp only at h
    split at h
    · contradiction
    · rename_i s k hs
      split at h
      · rename_i hd
        cases h
        simpa [Compact.checkRow, hm, hs] using hd
      · contradiction

def follows (prev : Option (List Nat)) (key : List Nat) : Prop :=
  ∀ p ∈ prev.toList, p < key

instance (prev : Option (List Nat)) (key : List Nat) : Decidable (follows prev key) := by
  unfold follows
  infer_instance

/-- One step, with only the previous key and offset as input state. -/
def step (n start : Nat) (prev : Option (List Nat)) (c : Cell) : Option (Compact.Claim × Entry) := do
  guard (c.digits.length = 2*n ∧ start ≤ c.stop ∧ follows prev c.digits)
  let edges ← arrive n c.digits
  guard (encode n edges = c.digits)
  deriveRow n edges (c.stop-start)

theorem step_sound {n start : Nat} {prev : Option (List Nat)} {c : Cell} {r : Compact.Claim} {e : Entry}
    (h : step n start prev c = some (r,e)) :
    follows prev c.digits ∧ encode n r.graph.edges = c.digits ∧ start+r.graph.dim = c.stop ∧
    Compact.checkRow n r = some e := by
  simp only [step, guard, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, a, edges, _, _, b, row⟩ := h
  split at a <;> try contradiction
  split at b <;> try contradiction
  obtain ⟨he,hd,hc⟩ := deriveRow_sound row
  exact ⟨by grind, by rw [he]; assumption, by omega, hc⟩

def scan (n start : Nat) (prev : Option (List Nat)) : List Cell → Option (List Entry)
  | [] => some []
  | c :: cs => do
    let (_,e) ← step n start prev c
    let es ← scan n c.stop (some c.digits) cs
    return e :: es

/-- Acceptance binds each stored key and cumulative end to the sorted
graph atlas, in particular even when some successive ends coincide. -/
theorem scan_sound {n start : Nat} {prev : Option (List Nat)} {cs : List Cell} {es : List Entry}
    (h : scan n start prev cs = some es) :
    (prev.toList ++ cs.map Cell.digits).Pairwise (· < ·) ∧
      ∃ rs, layout n start (rs.map Compact.Claim.graph) = cs ∧ Compact.checkRows n rs = some es := by
  induction cs generalizing start prev es with
  | nil =>
    cases h
    exact ⟨by cases prev <;> simp, [], rfl, rfl⟩
  | cons c cs ih =>
    simp only [scan, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨⟨r,e⟩, row, tail, rest, rfl⟩ := h
    obtain ⟨later,digits,stop,ok⟩ := step_sound row
    obtain ⟨ord, rs, size, rows⟩ := ih rest
    refine ⟨?_, r::rs, by simp only [List.map_cons, layout, digits, stop, size],
      by simp [Compact.checkRows, ok, rows]⟩
    cases prev with
    | none => exact ord
    | some prev =>
      have lt : prev < c.digits := later prev (by simp)
      refine List.pairwise_cons.mpr ⟨?_, ord⟩
      intro key hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact lt
      · exact List.lt_trans lt ((List.pairwise_cons.mp ord).1 _ hk)

theorem certified {n : Nat} {cs : List Cell} {es : List Entry}
    (h : scan n 0 none cs = some es) (ok : complete n es) :
    (cs.map Cell.digits).Pairwise (· < ·) ∧
    ∃ (claims : List Compact.Claim) (M : Fin claims.length → Matching n),
      layout n 0 (claims.map Compact.Claim.graph) = cs ∧
      Compact.Complete claims M ∧
      Compact.Coordinates (Compact.Curved (n := n)) (Compact.element M) ∧
      HasDim (Compact.Curved (F := Rat) (n := n)) (es.map Entry.dim).sum := by
  obtain ⟨sorted,claims,same,checked⟩ := scan_sound h
  obtain ⟨M,a⟩ := Compact.complete_sound checked ok
  refine ⟨sorted,claims,M,same,a,a.basis,?_⟩
  rw [checkRows_dims (Compact.checkRows_sound checked).1, List.map_map]
  exact a.dimension

theorem double_loop :
    (scan 1 0 none [⟨[0,0],1⟩]).isSome := by
  decide +kernel

theorem changed_width : scan 1 0 none [⟨[0,0],2⟩] = none := by decide +kernel


/-- The actual exclusive end at a given scalar rank. -/
theorem layout_at {rs : List Row} {r : Row} {i : Nat} (h : rs[i]? = some r)
    (n start : Nat) :
    (layout n start rs)[i]? = some ⟨encode n r.edges,
      start + ((rs.map Row.dim).take i).sum + r.dim⟩ := by
  induction rs generalizing i start with
  | nil => simp at h
  | cons x rs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      simp [layout,h]
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      simp [layout, ih h, Nat.add_assoc]

/-- Every in-range global rank resolves to an actual element of the
certified local basis, bound to the corresponding key and stop. -/
theorem resolve {n k : Nat} {cs : List Cell} {es : List Entry}
    (h : scan n 0 none cs = some es) (ok : complete n es)
    (lt : k < (es.map Entry.dim).sum) :
    ∃ (i j : Nat) (c : Compact.Claim) (m : Matching n) (d : Compact.Element),
      Index.select (es.map Entry.dim) k = some (i,j) ∧
      cs[i]? = some ⟨encode n c.graph.edges, k-j+c.graph.dim⟩ ∧
      c.Holds m ∧ c.basis[j]? = some d := by
  obtain ⟨_,claims,same,ck⟩ := scan_sound h
  have rows := (Compact.checkRows_sound ck).1
  obtain ⟨M,atlas⟩ := Compact.complete_sound ck ok
  obtain ⟨⟨i,j⟩,sel⟩ := Option.isSome_iff_exists.mp ((Index.domain _ _).mpr lt)
  have hk := (Index.at_offset _ _ _ _).mp ((Index.inverse _ _ _ _).mp sel)
  rw [checkRows_dims rows] at hk
  have bound : i < claims.length := by
    apply Classical.byContradiction
    intro ge
    have hi : ((claims.map Compact.Claim.graph).map Row.dim).length ≤ i := by
      simpa using Nat.le_of_not_gt ge
    rw [List.getElem?_eq_none hi] at hk
    exact Nat.not_lt_zero _ hk.1
  let c := claims[i]
  have good : c.Holds (M ⟨i,bound⟩) := atlas.holds ⟨i,bound⟩
  have he : (claims.map Compact.Claim.graph)[i]? = some c.graph := by
    simp [List.getElem?_eq_getElem bound,c]
  have sub : j < c.graph.dim := by
    simpa [List.getElem?_map, List.getElem?_eq_getElem bound,c] using hk.1
  have hj : j < c.basis.length := good.length.symm ▸ sub
  refine ⟨i,j,c,M ⟨i,bound⟩,c.basis[j],sel,?_,good,List.getElem?_eq_getElem hj⟩
  rw [← same, layout_at he]
  have off : k-j = (((claims.map Compact.Claim.graph).map Row.dim).take i).sum := by
    rw [hk.2, Nat.add_sub_cancel]
  rw [off, Nat.zero_add]

end Canon.Quartic.Directory
