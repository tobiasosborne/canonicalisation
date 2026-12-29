import Canon.Glued.Chain

/-!
# Vertex and flag bounds for partial quartic matchings

A free leg is a fixed point of the wiring. Vertex colours and individually
pinned slots let the same verifier check closed diagrams, marked diagrams,
pieces and kernels.
-/

namespace Canon.Glued

open Composition Chain QuarticCheck
open Schreier

variable {n : Nat}

structure Frame (n : Nat) where
  wire : Slot n → Slot n
  twice : ∀ s, wire (wire s) = s
  colour : Fin n → Nat
  pin : Slot n → Bool

namespace Frame

variable (D : Frame n)

/-- An actual legal symmetry. -/
structure Fix (g : Move n) : Prop where
  wire : ∀ s, D.wire (g s) = g (D.wire s)
  colour : ∀ v, D.colour (g.on v) = D.colour v
  pin : ∀ s, D.pin s = true → g s = s

theorem subgroup : IsSubgroup (moves n) D.Fix where
  one := ⟨fun s => by simp [moves], fun v => by simp [moves], fun s _ => by simp [moves]⟩
  mul := by
    intro g h hg hh
    change D.Fix (h.mul g)
    exact ⟨fun s => by rw [Move.mul_apply, hh.wire, hg.wire, Move.mul_apply],
      fun v => by rw [Move.on_mul, hh.colour, hg.colour],
      fun s e => by rw [Move.mul_apply, hg.pin s e, hh.pin s e]⟩
  inv := by
    intro g hg
    change D.Fix g.inv
    refine ⟨fun s => g.inj ?_, fun v => ?_, fun s h => g.inj ?_⟩
    · rw [← hg.wire, Move.apply_inv_apply, Move.apply_inv_apply]
    · rw [← hg.colour (g.inv.on v), Move.on_on_inv]
    · rw [Move.apply_inv_apply, hg.pin s h]

def accepts (g : Move n) : Bool :=
  (List.finRange n).all (fun v => D.colour (g.on v) == D.colour v) &&
  (List.finRange (4 * n)).all fun s =>
    D.wire (g s) == g (D.wire s) && (!D.pin s || g s == s)

theorem accepts_iff (g : Move n) : D.accepts g = true ↔ D.Fix g := by
  simp only [accepts, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const,
    beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h
    exact ⟨fun s => (h.2 s).1, h.1, fun s hs => (h.2 s).2.resolve_left (by simp [hs])⟩
  · intro h
    exact ⟨h.colour, fun s => ⟨h.wire s, by cases e : D.pin s <;> simp [h.pin, e]⟩⟩

/-- Count incident ends of nontrivial wires. This counts a loop twice. -/
def incidence (v w : Fin n) : Nat :=
  ((List.finRange 4).filter fun i =>
    D.wire (slot v i) != slot v i && vertex (D.wire (slot v i)) == w).length

theorem incidence_maps {D E : Frame n} {g : Move n}
    (h : ∀ s, E.wire (g s) = g (D.wire s)) (v w : Fin n) :
    E.incidence (g.on v) (g.on w) = D.incidence v w := by
  rw [incidence, incidence, ← ((finRange_perm (g.inside_inj v)).filter _).length_eq,
    List.filter_map, List.length_map]
  congr 2
  funext i
  simp only [Function.comp_apply, ← g.apply_slot, h, Move.vertex_apply]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  exact and_congr (not_congr ⟨g.inj, congrArg _⟩) ⟨g.on_inj, congrArg _⟩

end Frame

/-- A necessary condition for a vertex permutation to lift. -/
structure Profile (n : Nat) where
  colour : Vector Nat n
  links : Vector (Vector Nat n) n

def Frame.profile (D : Frame n) : Profile n :=
  ⟨tab D.colour, tab (fun v => tab (D.incidence v))⟩

namespace Profile

variable (P : Profile n)

def respects (g : Move n) : Prop :=
  (∀ v, P.colour (g.on v) = P.colour v) ∧
  ∀ v w, P.links (g.on v) (g.on w) = P.links v w

def compatible (p : List (Fin n × Fin n)) (v w : Fin n) : Bool :=
  P.colour v == P.colour w && P.links v v == P.links w w &&
  p.all fun q => w != q.2 && P.links v q.1 == P.links w q.2

def extend : List (Fin n) → List (Fin n × Fin n) → Bool
  | [], _ => true
  | v :: vs, p => (List.finRange n).any fun w =>
    P.compatible p v w && extend vs ((v, w) :: p)

/-- The prefix is already fixed. Test a new image and look for a compatible
extension on the remaining vertices. No positive result is trusted alone. -/
def possible (p : List (Fin n)) (v : Fin n) : List (Fin n) :=
  if v ∈ p then [v] else
    let known := p.map fun u => (u, u)
    let rest := (List.finRange n).filter fun u => !(v :: p).contains u
    (List.finRange n).filter fun w =>
      P.compatible known v w && P.extend rest ((v, w) :: known)

variable {P} {g : Move n}

theorem compatible_ok (h : P.respects g) {p : List (Fin n × Fin n)}
    (hp : ∀ q ∈ p, g.on q.1 = q.2) (v : Fin n) (fresh : ∀ q ∈ p, v ≠ q.1) :
    P.compatible p v (g.on v) = true := by
  rw [compatible, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨beq_iff_eq.mpr (h.1 v).symm, beq_iff_eq.mpr (h.2 v v).symm⟩, fun q hq => ?_⟩
  rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, ← hp q hq]
  exact ⟨fun e => fresh q hq (g.on_inj e), (h.2 v q.1).symm⟩

theorem extend_ok (h : P.respects g) {vs : List (Fin n)} (nd : vs.Nodup)
    {p : List (Fin n × Fin n)} (hp : ∀ q ∈ p, g.on q.1 = q.2)
    (fresh : ∀ v ∈ vs, ∀ q ∈ p, v ≠ q.1) : P.extend vs p = true := by
  induction vs generalizing p with
  | nil => rfl
  | cons v vs ih =>
    rw [extend, List.any_eq_true]
    obtain ⟨new, nd⟩ := List.nodup_cons.mp nd
    refine ⟨_, List.mem_finRange _, Bool.and_eq_true_iff.mpr ⟨compatible_ok h hp v
      (fresh v List.mem_cons_self), ih nd ?_ ?_⟩⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · rfl
      · exact hp q hq
    · intro u hu q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact fun e => new ((show u = v from e) ▸ hu)
      · exact fresh _ (List.mem_cons_of_mem _ hu) _ hq

theorem possible_nodup (P : Profile n) (p : List (Fin n)) (v : Fin n) :
    (P.possible p v).Nodup := by
  rw [possible]
  split
  · simp
  · exact (List.nodup_finRange _).filter _

theorem possible_ok (h : P.respects g) {p : List (Fin n)} (hp : ∀ u ∈ p, g.on u = u)
    (v : Fin n) : g.on v ∈ P.possible p v := by
  rw [possible]
  split
  · rename_i mem
    exact List.mem_singleton.mpr (hp _ mem)
  · rename_i fresh
    let known := p.map fun u => (u, u)
    have mem (q : Fin n × Fin n) (hq : q ∈ known) : q.1 ∈ p ∧ g.on q.1 = q.2 := by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
      exact ⟨hu, hp u hu⟩
    refine List.mem_filter.mpr ⟨List.mem_finRange _, Bool.and_eq_true_iff.mpr ⟨compatible_ok h
        (fun q hq => (mem q hq).2) v (fun q hq e => fresh (e ▸ (mem q hq).1)),
      extend_ok h ((List.nodup_finRange n).filter _) ?_ ?_⟩⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · rfl
      · exact (mem _ hq).2
    · intro u hu q hq eq
      have outside : ¬ (u = v ∨ u ∈ p) := by
        intro bad
        have e := List.contains_iff_mem.mpr (List.mem_cons.mpr bad)
        have ex := (List.mem_filter.mp hu).2
        rw [e] at ex
        cases ex
      rcases List.mem_cons.mp hq with rfl | hq
      · exact outside (Or.inl eq)
      · exact outside (Or.inr (eq ▸ (mem q hq).1))

end Profile

namespace Frame

variable (D : Frame n)

/-- A pinned or previously fixed slot also fixes the other end of its wire. -/
def locked (p : List (Slot n)) (s : Slot n) : Bool :=
  D.pin s || p.contains s || D.pin (D.wire s) || p.contains (D.wire s)

/-- After the vertices are fixed the only possibilities are free slots at
the same vertex, loop ends, or ends of parallel edges. -/
def alternatives (p : List (Slot n)) (s : Slot n) : List (Slot n) :=
  if D.locked p s then [s] else
    (List.finRange (4 * n)).filter fun t =>
      !D.locked p t && vertex t == vertex s &&
      vertex (D.wire t) == vertex (D.wire s) &&
      (D.wire t == t) == (D.wire s == s)

theorem alt_nodup (p : List (Slot n)) (s : Slot n) : (D.alternatives p s).Nodup := by
  rw [alternatives]
  split
  · simp
  · exact (List.nodup_finRange _).filter _

theorem locked_fixed {g : Move n} (hg : D.Fix g) {p : List (Slot n)}
    (hp : ∀ s ∈ p, g s = s) {s : Slot n} (h : D.locked p s = true) : g s = s := by
  simp only [locked, Bool.or_eq_true, List.contains_iff_mem] at h
  have far (e : g (D.wire s) = D.wire s) : g s = s := by
    have := hg.wire (D.wire s)
    rwa [D.twice, e, D.twice, eq_comm] at this
  rcases h with ((pin | mem) | pin) | mem
  · exact hg.pin _ pin
  · exact hp _ mem
  · exact far (hg.pin _ pin)
  · exact far (hp _ mem)

theorem alt_ok {g : Move n} (hg : D.Fix g) (vertices : ∀ v, g.on v = v)
    {p : List (Slot n)} (hp : ∀ s ∈ p, g s = s) (s : Slot n) :
    g s ∈ D.alternatives p s := by
  rw [alternatives]
  split
  · rename_i h
    exact List.mem_singleton.mpr (D.locked_fixed hg hp h)
  · rename_i free
    have target : D.locked p (g s) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      exact free ((g.inj (D.locked_fixed hg hp h)) ▸ h)
    refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
    rw [target, hg.wire, Move.vertex_apply, Move.vertex_apply, vertices, vertices]
    have eq : (g (D.wire s) == g s) = (D.wire s == s) := by
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq, beq_iff_eq]
      exact ⟨g.inj, congrArg _⟩
    simp [eq]

/-- First count the edge kernel, then lift the vertex action over it.
The supplied bases need not use the caller's labelling. -/
def check (vs : List (Fin n)) (fs : List (Slot n)) (S : List (Move n)) : Option Nat :=
  if S.all D.accepts then
    let T := S.filter fun g => vs.all fun v => g.on v == v
    match count (onSlots n) T D.alternatives 1 [] fs with
    | none => none
    | some k => count (onVertices n) S D.profile.possible k [] vs
  else none

/-- Proof of generation and order on the specified wiring, colours and pins. -/
theorem check_exact {vs : List (Fin n)} {fs : List (Slot n)}
    (allV : ∀ v, v ∈ vs) (allF : ∀ s, s ∈ fs)
    {S : List (Move n)} {k : Nat} (ok : D.check vs fs S = some k) :
    Exact (moves n) D.Fix S k := by
  rw [check] at ok
  split at ok
  · rename_i good
    have inside (g) (hg : g ∈ S) : D.Fix g := (D.accepts_iff g).mp (List.all_eq_true.mp good _ hg)
    let T := S.filter fun g => vs.all fun v => g.on v == v
    let J := fixes (onVertices n) D.Fix vs
    have sub : IsSubgroup (moves n) J := fixes_subgroup _ D.subgroup _
    have member (g) (hg : g ∈ T) : J g := by
      obtain ⟨hs, fixed⟩ := List.mem_filter.mp hg
      exact ⟨inside _ hs, fun v hv => beq_iff_eq.mp (List.all_eq_true.mp fixed _ hv)⟩
    have terminal (g) (h : fixes (onSlots n) J ([] ++ fs) g) : g = (moves n).one :=
      Move.ext fun s => (h.2 s (allF s)).trans (Move.one_apply _).symm
    have base : Covered (moves n) T (fixes (onSlots n) J ([] ++ fs)) 1 :=
      ⟨fun g h => (terminal _ h).symm ▸ Schreier.Closure.one,
        (fixes_subgroup _ sub _).order_one terminal⟩
    dsimp only at ok
    split at ok
    · cases ok
    · rename_i size hs
      have edge := count_sound (onSlots n) sub member D.alt_nodup
        (fun _ s g hg => D.alt_ok hg.1.1 (fun v => hg.1.2 v (allV v)) hg.2 s) base hs
      rw [fixes_empty] at edge
      have edge' : Covered (moves n) S (fixes (onVertices n) D.Fix ([] ++ vs)) size := by
        refine ⟨fun g hg => ?_, edge.size⟩
        exact (edge.spans g hg).lift fun _ h => .gen (List.mem_filter.mp h).1
      have upper (p : List (Fin n)) (v : Fin n) (g : Move n)
          (hg : fixes (onVertices n) D.Fix p g) :
          (onVertices n).act v g ∈ D.profile.possible p v := by
        have profile : D.profile.respects g := by
          simp only [Profile.respects, Frame.profile, tab_apply]
          exact ⟨hg.1.colour, incidence_maps hg.1.wire⟩
        exact Profile.possible_ok profile hg.2 v
      have result := count_sound (onVertices n) D.subgroup inside D.profile.possible_nodup
        upper edge' ok
      rw [fixes_empty] at result
      exact ⟨inside, result.spans, result.size⟩
  · cases ok

end Frame
end Canon.Glued
