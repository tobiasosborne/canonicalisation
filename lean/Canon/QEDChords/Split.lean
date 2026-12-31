import Canon.QEDChords.Enumerate

/-!
# Forgetting fixed external labels

Keep every internal tip and its mate in arrow order. With exactly four
tips, the three linear patterns give two cyclic skeletons.
-/

namespace Canon.QEDChords
open QEDGraph

variable {n p : Nat} {α β : Type}

private def entry (d : Decoration n p) (v : Fin n) : Option (Fin n × Fin n) :=
  match d.val.mate (.inl v) with
  | .inl w => some (v,w)
  | .inr _ => none

/-- Internal tips and their mates in arrow order, with gaps at named contacts. -/
def endpoints (d : Decoration n p) : List (Fin n × Fin n) :=
  (List.finRange n).filterMap (entry d)

theorem mem_endpoints (d : Decoration n p) (v w : Fin n) :
    (v,w) ∈ endpoints d ↔ d.val.mate (.inl v) = .inl w := by
  have eq (i : Fin n) : entry d i = some (v,w) ↔ i = v ∧ d.val.mate (.inl i) = .inl w := by
    unfold entry
    cases d.val.mate (.inl i) <;> simp
  simp [endpoints, eq]

private theorem sorted (d : Decoration n p) :
    (endpoints d).Pairwise (fun a b => a.1 < b.1) := by
  refine (List.pairwise_lt_finRange n).filterMap _ fun v w lt a ha b hb => ?_
  unfold entry at ha hb
  split at ha <;> split at hb <;> simp_all
  subst a b; exact lt

private theorem eq_sorted {xs ys : List (Fin n × Fin n)}
    (a : xs.Pairwise (fun a b => a.1 < b.1)) (b : ys.Pairwise (fun a b => a.1 < b.1))
    (iff : ∀ v w, (v,w) ∈ xs ↔ (v,w) ∈ ys) : xs = ys := by
  have nd {xs : List (Fin n × Fin n)} (h : xs.Pairwise (fun a b => a.1 < b.1)) :
      xs.Nodup := h.imp fun lt eq => by rw [eq] at lt; exact (Nat.lt_irrefl _ lt)
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h k => by omega) a b
    ((List.perm_ext_iff_of_nodup (nd a) (nd b)).mpr fun x => iff x.1 x.2)

/-- Deleting all external contacts commutes with adding another named photon. -/
theorem endpoints_addLabel (i : Fin (n+1)) (d : Decoration n p) :
    endpoints (addLabel i d) = (endpoints d).map (Prod.map (skip i) (skip i)) := by
  refine eq_sorted (sorted _) ?_ fun v w => ?_
  · rw [List.pairwise_map]
    exact (sorted d).imp fun lt => (skip_lt i).mpr lt
  rw [mem_endpoints, List.mem_map]
  constructor
  · intro eq
    rcases skip_cases i v with rfl | ⟨x, rfl⟩
    · rw [addLabel_at] at eq; contradiction
    rw [addLabel_mate] at eq
    cases h : d.val.mate (.inl x) with
    | inl y =>
      rw [h] at eq
      exact ⟨(x,y), (mem_endpoints ..).mpr h, Prod.ext rfl (Sum.inl.inj eq)⟩
    | inr j => rw [h] at eq; contradiction
  · rintro ⟨⟨x,y⟩, h, eq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    rw [addLabel_mate, (mem_endpoints ..).mp h]; rfl

/-- Each named photon deletes exactly one contact. -/
theorem endpoints_size (d : Decoration n p) : (endpoints d).length + p = n := by
  induction p generalizing n with
  | zero =>
    let f := fun v : Fin n => (v, (d.val.mate (.inl v)).elim id Fin.elim0)
    have all : entry d = some ∘ f := by
      funext v
      simp only [entry, Function.comp_apply, f]
      cases d.val.mate (.inl v) with
      | inl w => rfl
      | inr j => exact j.elim0
    rw [endpoints, all, List.filterMap_eq_map, List.length_map, List.length_finRange, Nat.add_zero]
  | succ p ih =>
    have h := mem_decorations d
    cases n with
    | zero => simp [decorations] at h
    | succ n =>
      rw [decorations, insertAll, List.mem_flatMap] at h
      obtain ⟨i, _, he⟩ := h
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp he
      rw [endpoints_addLabel, List.length_map, Nat.add_succ, ih e]

inductive Skeleton
  | alternating
  | adjacent
  deriving Repr, DecidableEq

/-- Compare the first mate with the third vertex of the four. -/
def readFour [DecidableEq α] : List (α × α) → Option Skeleton
  | [(_,b), _, (c,_), _] => some (if b = c then .alternating else .adjacent)
  | _ => none

def split (d : Decoration n p) : Option Skeleton := readFour (endpoints d)

/-- The three possible pairings, including both cuts of the adjacent skeleton. -/
inductive Pattern : List (α × α) → Skeleton → Prop
  | alternating (a b c d : α) (nd : [a,b,c,d].Nodup) :
      Pattern [(a,c),(b,d),(c,a),(d,b)] .alternating
  | separate (a b c d : α) (nd : [a,b,c,d].Nodup) :
      Pattern [(a,b),(b,a),(c,d),(d,c)] .adjacent
  | nested (a b c d : α) (nd : [a,b,c,d].Nodup) :
      Pattern [(a,d),(b,c),(c,b),(d,a)] .adjacent

namespace Pattern
variable {xs : List (α × α)} {s t : Skeleton}

theorem read [DecidableEq α] (h : Pattern xs s) : readFour xs = some s := by
  cases h with
  | alternating => simp [readFour]
  | separate a b c d nd =>
    have ne : b ≠ c := by simp at nd; exact nd.2.1.1
    simp [readFour, ne]
  | nested a b c d nd =>
    have ne : d ≠ c := by simp at nd; exact Ne.symm nd.2.2
    simp [readFour, ne]

theorem unique [DecidableEq α] (h : Pattern xs s) (k : Pattern xs t) : s = t :=
  Option.some.inj (h.read.symm.trans k.read)

theorem map (h : Pattern xs s) (f : α → β) (inj : ∀ {x y}, f x = f y → x = y) :
    Pattern (xs.map (Prod.map f f)) s := by
  have keep {a b c d : α} (nd : [a,b,c,d].Nodup) : [f a,f b,f c,f d].Nodup := by
    change ([a,b,c,d].map f).Nodup
    rw [List.Nodup, List.pairwise_map]
    exact nd.imp fun ne eq => ne (inj eq)
  cases h with
  | alternating _ _ _ _ nd => exact .alternating _ _ _ _ (keep nd)
  | separate _ _ _ _ nd => exact .separate _ _ _ _ (keep nd)
  | nested _ _ _ _ nd => exact .nested _ _ _ _ (keep nd)

/-- Moving the cut past one chord tip exchanges the two adjacent patterns. -/
theorem rotate {x : α × α} (h : Pattern (x :: xs) s) : Pattern (xs ++ [x]) s := by
  have rot {a b c d : α} (nd : [a,b,c,d].Nodup) : [b,c,d,a].Nodup :=
    List.perm_append_comm (l₁ := [a]) (l₂ := [b,c,d]) |>.nodup_iff.mp nd
  cases h with
  | alternating _ _ _ _ nd => exact .alternating _ _ _ _ (rot nd)
  | separate _ _ _ _ nd => exact .nested _ _ _ _ (rot nd)
  | nested _ _ _ _ nd => exact .separate _ _ _ _ (rot nd)

end Pattern

/-- Base case with no free external names. These are precisely the ordered
mate lists generated by choosing each possible partner of the last vertex. -/
theorem four_tips : (decorations 4 0).map endpoints =
    [[(0,3),(1,2),(2,1),(3,0)], [(0,2),(1,3),(2,0),(3,1)], [(0,1),(1,0),(2,3),(3,2)]] := by
  decide +kernel

theorem two_chords (d : Decoration (4+p) p) : ∃ s, Pattern (endpoints d) s := by
  induction p with
  | zero =>
    have h := List.mem_map_of_mem (f := endpoints) (mem_decorations d)
    rw [four_tips] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h <;> rw [h]
    · exact ⟨_, .nested _ _ _ _ (by decide)⟩
    · exact ⟨_, .alternating _ _ _ _ (by decide)⟩
    · exact ⟨_, .separate _ _ _ _ (by decide)⟩
  | succ p ih =>
    have h := mem_decorations d
    change d ∈ decorations (4+p+1) (p+1) at h
    rw [decorations, insertAll, List.mem_flatMap] at h
    obtain ⟨i, _, he⟩ := h
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp he
    obtain ⟨s, pat⟩ := ih e
    rw [endpoints_addLabel]
    exact ⟨s, pat.map _ (skip_inj i)⟩

theorem split_iff (d : Decoration (4+p) p) (s : Skeleton) :
    split d = some s ↔ Pattern (endpoints d) s := by
  obtain ⟨t, h⟩ := two_chords d
  exact ⟨fun eq => Option.some.inj (h.read.symm.trans eq) ▸ h, fun pat => pat.read⟩

theorem split_some_iff (d : Decoration n p) : (∃ s, split d = some s) ↔ n = 4+p := by
  constructor
  · rintro ⟨s, eq⟩
    have size := endpoints_size d
    unfold split readFour at eq
    split at eq
    · rename_i h
      rw [h] at size
      exact size.symm
    · contradiction
  · rintro rfl
    obtain ⟨s, pat⟩ := two_chords d
    exact ⟨s, pat.read⟩

theorem split_addLabel (i : Fin (4+p+1)) (d : Decoration (4+p) p) :
    split (addLabel i d) = split d := by
  obtain ⟨_, pat⟩ := two_chords d
  rw [split, endpoints_addLabel, (pat.map _ (skip_inj i)).read]
  exact pat.read.symm

/-- Count a skeleton by filtering the actual list of decorations. -/
def part (p : Nat) (s : Skeleton) : List (Decoration (4+p) p) :=
  (decorations (4+p) p).filter fun d => decide (split d = some s)

theorem part_succ (p : Nat) (s : Skeleton) :
    (part (p+1) s).length = (4+p+1) * (part p s).length := by
  unfold part
  change ((decorations (4+p+1) (p+1)).filter _).length = _
  rw [decorations, ← length_insertAll (f := @addLabel (4+p) p)]
  simp [insertAll, List.filter_flatMap, List.filter_map, Function.comp_def, split_addLabel]

def multiplicity : Skeleton → Nat
  | .alternating => 1
  | .adjacent => 2

theorem part_ratio (p : Nat) (s : Skeleton) :
    (part p s).length * 3 = (decorations (4+p) p).length * multiplicity s := by
  induction p with
  | zero => cases s <;> decide +kernel
  | succ p ih =>
    rw [part_succ, show 4+(p+1) = 4+p+1 from rfl, decorations, length_insertAll, Nat.mul_assoc, ih, Nat.mul_assoc]

/-- Every named contact multiplies both counts by the same number of positions. -/
theorem part_count (p : Nat) (s : Skeleton) :
    (part p s).length = CycleSymmetry.factorial (4+p) / 8 * multiplicity s / 3 := by
  have count : (decorations (4+p) p).length = CycleSymmetry.factorial (4+p) / 8 := count_closed 2 p
  rw [← count, ← part_ratio, Nat.mul_div_cancel _ (by decide : 0 < 3)]

theorem four_photons_split :
    (part 3 .alternating).length = 210 ∧ (part 3 .adjacent).length = 420 := by
  rw [part_count, part_count]; decide +kernel

theorem six_photons_split :
    (part 5 .alternating).length = 15120 ∧ (part 5 .adjacent).length = 30240 := by
  rw [part_count, part_count]; decide +kernel

/-- Test the original tables, without renumbering or generating a list. -/
def checkRooted (n p : Nat) (g : Graph) : Bool :=
  valid g && decide (g = ring n g.photon) && decide (g.mate 0 = g.size) &&
    decide (g.externalPhotons.length = p+1)

theorem checkRooted_iff (n p : Nat) (g : Graph) :
    checkRooted n p g = true ↔ Rooted g n p := by
  simp only [checkRooted, Bool.and_eq_true, valid_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨a, e⟩, root⟩, labels⟩
    exact ⟨a, e.symm ▸ ring_circle n g.photon, root, labels⟩
  · intro r
    exact ⟨⟨⟨r.toValid, r.eq_ring⟩, r.root⟩, r.labels_count⟩

theorem checkRooted_exact (n p : Nat) (g : Graph) :
    checkRooted n p g = true ↔ ∃ d : Decoration n p, encode d = g :=
  (checkRooted_iff ..).trans ⟨fun r => ⟨_, encode_decode r⟩, fun ⟨d, e⟩ => e ▸ encode_rooted d⟩

/-- Classification on the canonical table. The dimension check requires four tips. -/
def readRooted (n p : Nat) (g : Graph) : Option Skeleton :=
  if h : checkRooted n p g = true ∧ n = 4+p then split (decode ((checkRooted_iff ..).mp h.1))
  else none

def graphSplit (g : Graph) : Option Skeleton :=
  let k := least g
  if diagram g then readRooted (k.size-1) (k.externalPhotons.length-1) k else none

theorem graphSplit_invariant {g h : Graph} (a : Diagram g) (same : Same g h) :
    graphSplit g = graphSplit h := by
  obtain ⟨_, iso⟩ := same
  have b := iso.diagram a
  simp only [graphSplit, (diagram_iff _).mpr a, (diagram_iff _).mpr b,
    (least_eq_iff a b).mpr ⟨_, iso⟩]

theorem graphSplit_encode (d : Decoration n p) : graphSplit (encode d) = split d := by
  have r := encode_rooted d
  simp only [graphSplit, (diagram_iff _).mpr r.single.diagram, ite_true, r.least_eq, r.size,
    r.labels_count, Nat.add_sub_cancel]
  by_cases h : n = 4+p
  · rw [readRooted, dite_eq_left ⟨(checkRooted_iff ..).mpr r, h⟩, decode_encode]
  rw [readRooted, dite_eq_right (fun k => h k.2)]
  cases eq : split d with
  | none => rfl
  | some s => exact absurd ((split_some_iff d).mp ⟨_, eq⟩) h

/-- The same count for the filtered list of ordinary graph tables. -/
theorem graph_part_count (p : Nat) (s : Skeleton) :
    ((tables (4+p) p).filter fun g => decide (graphSplit g = some s)).length =
      CycleSymmetry.factorial (4+p) / 8 * multiplicity s / 3 := by
  rw [← part_count, tables, List.filter_map, List.length_map]
  simp only [part, Function.comp_def, graphSplit_encode]

theorem Single.split_exact {g : Graph} (a : Single g) (size : g.size = 4+p+1)
    (names : g.externalPhotons.length = p+1) :
    ∃ d : Decoration (4+p) p, Same g (encode d) ∧
      ∃ s, graphSplit g = some s ∧ Pattern (endpoints d) s ∧
        ∀ t, Pattern (endpoints d) t → t = s := by
  obtain ⟨d, iso, _⟩ := a.unique_decoration size names
  obtain ⟨s, pat⟩ := two_chords d
  refine ⟨d, ⟨_, iso⟩, s, ?_, pat, fun _ k => k.unique pat⟩
  rw [graphSplit_invariant a.diagram ⟨_, iso⟩, graphSplit_encode]
  exact pat.read

end Canon.QEDChords
