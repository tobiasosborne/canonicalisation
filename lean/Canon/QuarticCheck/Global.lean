import Canon.QuarticCheck.Curvature

/-!
# All diagrams together

An invariant of the whole formal contraction space assigns a number to every
matching and every choice of splits. It obeys the first Bianchi identity at
each vertex and does not change when slots are relabelled. Restriction to
representatives of the matchings turns it into one curvature invariant per
diagram. The dimensions therefore add.
-/

namespace Canon.QuarticCheck

open Lean.Grind
open Matching

variable {n : Nat} {F : Type} [Field F]

/-- Numbers for all complete contractions, constant on the orbits of all moves. -/
structure Invariant (n : Nat) (f : Matching n × (Fin n → Fin 3) → F) : Prop where
  bianchi : ∀ N, Bianchi fun x => f (N, x)
  symm : ∀ (g : Move n) N x, f (act g N, g.carry x) = f (N, x)

theorem invariant_subspace (n : Nat) : Subspace (Invariant (F := F) n) where
  zero := ⟨fun _ _ _ => by grind, fun _ _ _ => rfl⟩
  add hf hg := ⟨fun N v x => by have := hf.bianchi N v x; have := hg.bianchi N v x; grind,
    fun g N x => by rw [hf.symm, hg.symm]⟩
  smul a _ hf := ⟨fun N v x => by have := hf.bianchi N v x; grind, fun g N x => by rw [hf.symm]⟩

/-- The value at a diagram determines the value at its images. -/
theorem Invariant.along {f : Matching n × (Fin n → Fin 3) → F} (hf : Invariant n f)
    {g : Move n} {M N : Matching n} (h : Maps g M N) (x : Fin n → Fin 3) :
    f (N, x) = f (M, g.inv.carry x) := by
  have := hf.symm g.inv N x
  rw [maps_iff.mp h.inv] at this
  exact this.symm

/-- Restriction to one diagram. -/
theorem Invariant.restrict {f : Matching n × (Fin n → Fin 3) → F} (hf : Invariant n f)
    (M : Matching n) : Curvature M fun x => f (M, x) where
  bianchi := hf.bianchi M
  symm g x := by
    have := hf.symm g.val M x
    rwa [maps_iff.mp g.property] at this

/-- Changing one choice before a move changes one choice after it. -/
theorem Move.carry_put (g : Move n) (x : Fin n → Fin 3) (v : Fin n) (a : Fin 3) :
    g.carry (put x v a) = put (g.carry x) (g.on v) (g.turn v a) := funext fun w => by
  rw [← g.on_on_inv w]
  generalize g.inv.on w = u
  rw [carry_on, put, put]
  by_cases h : u = v
  · rw [h, ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right h, ite_eq_right (fun e => h (g.on_inj e)), carry_on]

/-- The Bianchi identity does not depend on how slots are labelled. -/
theorem Bianchi.carry {f : (Fin n → Fin 3) → F} (hf : Bianchi f) (g : Move n) :
    Bianchi fun x => f (g.carry x) := fun v x => by
  have b := hf (g.on v) (g.carry x)
  dsimp only
  rw [Move.carry_put, Move.carry_put, Move.carry_put, g.turn_affine v 1, g.turn_affine v 2]
  generalize g.turn v 0 = t at *
  generalize put (g.carry x) (g.on v) = p at *
  cases g.odd v <;> simp only [signed, Bool.false_eq_true, ite_true, ite_false] <;>
    match t with
    | 0 | 1 | 2 =>
      simp only [show (1 : Fin 3) + 0 = 1 from rfl, show (2 : Fin 3) + 0 = 2 from rfl,
        show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
        show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
        show -(1 : Fin 3) + 0 = 2 from rfl, show -(2 : Fin 3) + 0 = 1 from rfl,
        show -(1 : Fin 3) + 1 = 0 from rfl, show -(2 : Fin 3) + 1 = 2 from rfl,
        show -(1 : Fin 3) + 2 = 1 from rfl, show -(2 : Fin 3) + 2 = 0 from rfl]
      grind

open Classical in
/-- Extend an invariant of one diagram along its orbit, and by zero elsewhere. -/
noncomputable def extend (M : Matching n) (h : (Fin n → Fin 3) → F)
    (p : Matching n × (Fin n → Fin 3)) : F :=
  if s : Same M p.1 then h ((Classical.choose s).inv.carry p.2) else 0

theorem extend_along {M N : Matching n} {h : (Fin n → Fin 3) → F} (hh : Curvature M h)
    {g : Move n} (hg : Maps g M N) (x : Fin n → Fin 3) :
    extend M h (N, x) = h (g.inv.carry x) := by
  have s : Same M N := ⟨g, hg⟩
  rw [extend, dite_eq_left s]
  have hc : Maps (Classical.choose s) M N := Classical.choose_spec s
  generalize Classical.choose s = c at hc
  have := hh.symm ⟨c.inv.mul g, hc.inv.mul hg⟩ (g.inv.carry x)
  rw [← this, Move.carry_mul, ← Move.carry_mul g,
    show g.mul g.inv = Move.one n from Move.ext fun s => by simp, Move.carry_one]

theorem extend_off {M N : Matching n} (h : (Fin n → Fin 3) → F) (s : ¬ Same M N)
    (x : Fin n → Fin 3) : extend M h (N, x) = 0 := by rw [extend, dite_eq_right s]

theorem extend_self {M : Matching n} {h : (Fin n → Fin 3) → F} (hh : Curvature M h)
    (x : Fin n → Fin 3) : extend M h (M, x) = h x := by
  rw [extend_along hh (Maps.one M)]
  exact congrArg h (by
    rw [show (Move.one n).inv = Move.one n from Move.ext fun s => by rfl, Move.carry_one])

theorem extend_invariant {M : Matching n} {h : (Fin n → Fin 3) → F} (hh : Curvature M h) :
    Invariant n (extend M h) where
  bianchi N := by
    by_cases s : Same M N
    · obtain ⟨g, hg⟩ := s
      have e : (fun x => extend M h (N, x)) = fun x => h (g.inv.carry x) :=
        funext (extend_along hh hg)
      rw [e]
      exact hh.bianchi.carry g.inv
    · have e : (fun x => extend M h (N, x)) = fun _ => 0 := funext (extend_off h s)
      rw [e]
      intro _ _
      grind
  symm g N x := by
    by_cases s : Same M N
    · obtain ⟨c, hc⟩ := s
      rw [extend_along hh hc, extend_along hh ((maps_act g N).mul hc)]
      refine congrArg h ?_
      rw [show (g.mul c).inv = c.inv.mul g.inv from Move.ext fun s => by rfl, Move.carry_mul,
        Move.carry_inv]
    · rw [extend_off h s, extend_off h fun t => s (t.trans (Same.symm ⟨g, maps_act g N⟩))]

/-- Representatives of all orbits, each with a basis of its own invariants. -/
theorem invariant_dim {k : Nat} {M : Fin k → Matching n} {d : Fin k → Nat}
    (unique : ∀ N, ∃ i, Same (M i) N ∧ ∀ j, Same (M j) N → j = i)
    (dim : ∀ i, HasDim (Curvature (F := F) (M i)) (d i)) :
    HasDim (Invariant (F := F) n) ((List.finRange k).map d).sum := by
  let β (i : Fin k) : Fin (d i) → (Fin n → Fin 3) → F := Classical.choose (dim i)
  have hβ (i : Fin k) := Classical.choose_spec (dim i)
  have inside (i : Fin k) (m : Fin (d i)) : Curvature (M i) (β i m) := (hβ i).1 m
  let l : List (Σ i, Fin (d i)) :=
    (List.finRange k).flatMap fun i => (List.finRange (d i)).map fun m => ⟨i, m⟩
  have len : l.length = ((List.finRange k).map d).sum := by
    rw [List.length_flatMap]
    congr 1
    exact List.map_congr_left fun i _ => by rw [List.length_map, List.length_finRange]
  have nd : l.Nodup := by
    rw [List.Nodup, List.pairwise_flatMap]
    refine ⟨fun i _ => ?_, (List.nodup_finRange _).imp fun {i j} ne x hx y hy e => ?_⟩
    · rw [List.pairwise_map]
      exact (List.nodup_finRange _).imp fun ne e => ne (by cases e; rfl)
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      exact ne (congrArg Sigma.fst e)
  have sum (f : (Σ i, Fin (d i)) → F) : lsum l f =
      lsum (List.finRange k) fun i => lsum (List.finRange (d i)) fun m => f ⟨i, m⟩ := by
    simp only [l]
    generalize List.finRange k = r
    induction r with
    | nil => rfl
    | cons i r ih => rw [List.flatMap_cons, lsum_append, ih, lsum_map]; rfl
  -- Only the class of the matching contributes to a combination.
  have only (a : (Σ i, Fin (d i)) → F) {i : Fin k} {g : Move n} {N : Matching n}
      (hg : Maps g (M i) N) (x : Fin n → Fin 3) :
      (lsum l fun p => a p * extend (M p.1) (β p.1 p.2) (N, x)) =
        comb (fun m => a ⟨i, m⟩) (β i) (g.inv.carry x) := by
    rw [sum, lsum_single (List.nodup_finRange k) (List.mem_finRange i) fun j _ ne => ?_]
    · exact lsum_congr fun m _ => by rw [extend_along (inside i m) hg]
    · refine lsum_eq_zero fun m _ => ?_
      have off : ¬ Same (M j) N := fun s => by
        obtain ⟨r, _, hr⟩ := unique N
        exact ne ((hr j s).trans (hr i ⟨g, hg⟩).symm)
      rw [extend_off _ off]
      grind
  rw [← len]
  refine HasDim.of_list nd (fun p => extend (M p.1) (β p.1 p.2))
    (fun p _ => extend_invariant (inside p.1 p.2)) (fun f hf => ?_) (fun a zero p _ => ?_)
  · have coord (i : Fin k) := (hβ i).2 _ (hf.restrict (M i))
    refine ⟨fun p => Classical.choose (coord p.1) p.2, fun ⟨N, x⟩ => ?_⟩
    obtain ⟨i, ⟨g, hg⟩, _⟩ := unique N
    rw [only _ hg, hf.along hg]
    exact (Classical.choose_spec (coord i)).1 _
  · obtain ⟨i, m⟩ := p
    have still : (Move.one n).inv = Move.one n := Move.ext fun s => by rfl
    have vanish (x : Fin n → Fin 3) : 0 = comb (fun m => a ⟨i, m⟩) (β i) x := by
      have := zero (M i, x)
      rw [only a (Maps.one (M i)), still, Move.carry_one] at this
      exact this.symm
    obtain ⟨c, _, uniq⟩ := (hβ i).2 (fun _ => 0) (curvature_subspace (M i)).zero
    have h1 := uniq _ vanish
    have h2 := uniq (fun _ => 0) fun x => (comb_zero _ x).symm
    exact congrFun (h1.trans h2.symm) m

end Canon.QuarticCheck
