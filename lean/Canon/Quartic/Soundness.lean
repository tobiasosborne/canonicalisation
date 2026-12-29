import Canon.Quartic.Element

/-!
# Accepted compact rows are bases

Each accepted element list is a basis of the contractions along the diagram of
its row, modulo antisymmetry in each pair, pair exchange, the first Bianchi
identity and renaming. The proof uses the diagram, generators and labels that
the checker computed for this row, and no other choice of representative.
-/

namespace Canon.Quartic.Compact

open Lean.Grind Canon.QuarticCheck
open Matching
open Eis (ofRat omega)

variable {n : Nat}

/-- If all listed elements vanish on a signed function then so does every
coefficient. The proof is by induction on the root. -/
theorem elements_free {M : Matching n} {S : List (Aut M)}
    (ok : consistent (S.map fun g => table g.val) (label (S.map fun g => table g.val)) = true)
    {f : (Fin n → Fin 3) → Rat} (hf : Riemann M f)
    (zero : ∀ d ∈ elements (n % 2 == 1) (label (S.map fun g => table g.val)), d.value n f = 0)
    (x : Fin n → Fin 3) : f x = 0 := by
  have hw : Root omega := ⟨Eis.omega_spec, Eis.three_ne_zero⟩
  have sound := signed_sound hw S (spectrum_riemann hf).1
  generalize hL : label (S.map fun g => table g.val) = L at *
  have untwist {e : Nat} (h : twist n (spectrum n f) e = 0) : spectrum n f e = 0 :=
    flip_inj (h.trans (flip_zero _).symm)
  have dies {e : Fin (2 ^ n)} {r : Nat} (h : L.lab e / 3 = r) (z : spectrum n f r = 0) :
      spectrum n f e.val = 0 := untwist (by
    rw [sound.seen e (label_bound ok e), h, twist, z, flip_zero]
    grind)
  have roots (k : Nat) : ∀ r : Fin (2 ^ n), r.val = k → L.lab r = 3 * r.val →
      spectrum n f r.val = 0 := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro r hr hroot
      by_cases dead : L.dead r = true
      · exact untwist (sound.dead r dead)
      have live : alive L r = true := by simp [alive, hroot, dead]
      let e : Fin (2 ^ n) := ⟨2 ^ n - 1 - r.val, by omega⟩
      have hc : spectrum n f e.val = conj (spectrum n f r.val) := spectrum_conj f r.isLt
      obtain ⟨p, hp, hproot⟩ := root_of ok e
      have listed (d : Element) (hd : d ∈ block (n % 2 == 1) L r) :
          trace (d.scalar * spectrum n f d.root) = 0 :=
        value_zero (zero d (mem_elements.mpr ⟨r, live, hd⟩))
      rw [show block (n % 2 == 1) L r = _ from block_eq _ L r e rfl] at listed
      split at listed
      · rename_i lt
        have := dies hp.symm (ih p.val (by omega) p rfl hproot)
        rw [hc] at this
        exact conj_eq_zero this
      · split at listed
        · rename_i _ same
          have h1 := listed _ List.mem_cons_self
          refine multiplier_free (n % 2 == 1) (L.lab e % 3) (Nat.mod_lt _ (by decide)) ?_ h1
          have h2 := sound.seen e (label_bound ok e)
          rw [same, twist, twist, hc, digits_complement r.isLt, ← flip_flip, ← flip_mul] at h2
          rw [pow3_mod]
          have h3 := congrArg (flip (n % 2 == 1)) (flip_inj h2)
          rwa [flip_flip, Bool.xor_self, flip_false] at h3
        · exact pair_free (listed _ List.mem_cons_self)
            (listed _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine spectrum_zero hf (fun e he => ?_) x
  obtain ⟨r, hr, hroot⟩ := root_of ok ⟨e, he⟩
  exact dies (e := ⟨e, he⟩) hr.symm (roots r.val r rfl hroot)

/-- The values of the listed elements may be prescribed and determine a signed
invariant function. Equivalently the elements are a basis of the rational
combinations of contractions along `M` modulo the curvature relations. -/
def Basis (M : Matching n) (ds : List Element) : Prop :=
  Coordinates (Riemann (F := Rat) M) fun i : Fin ds.length => ds[i].value n

theorem elements_basis {M : Matching n} {S : List (Aut M)} (gen : ∀ g : Aut M, Gen S g)
    {ds : List Element}
    (ok : consistent (S.map fun g => table g.val) (label (S.map fun g => table g.val)) = true)
    (count : countFin (2 ^ n) (alive (label (S.map fun g => table g.val))) = ds.length)
    (eq : ds = elements (n % 2 == 1) (label (S.map fun g => table g.val))) : Basis M ds := by
  have dim : dimension S = some ds.length := by
    rw [dimension]
    exact (ite_eq_left ok).trans (congrArg some count)
  have := riemann_rational (dimension_eis ⟨Eis.omega_spec, Eis.three_ne_zero⟩ gen dim)
  refine coordinates (riemann_subspace M) this (fun i => value_linear _) fun f hf zero => ?_
  refine elements_free ok hf fun d hd => ?_
  rw [← eq] at hd
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  exact zero ⟨i, hi⟩

/-! ## Accepted rows -/

/-- `M` is the diagram that the checker wires up from the edge counts of the
claim, and the listed elements are a basis along `M`. -/
structure Claim.Holds (c : Claim) (M : Matching n) : Prop where
  wired : (realise n c.graph.edges).map Subtype.val = some M
  graph : c.graph.Describes M
  length : c.basis.length = c.graph.dim
  basis : Basis M c.basis

/-- An accepted claim is an accepted graph row, and its elements are a basis
for the diagram of that row. -/
theorem checkRow_sound {c : Claim} {e : Entry} (h : checkRow n c = some e) :
    QuarticCheck.checkRow n c.graph = some e ∧ ∃ M : Matching n, c.Holds M := by
  rw [checkRow] at h
  split at h
  · rename_i hn
    split at h
    · cases h
    · rename_i M hM
      dsimp only at h
      split at h
      · cases h
      · rename_i S k hs
        split at h
        · rename_i ok
          obtain ⟨order, good, count, len, eq⟩ := ok
          have dim : dimension S = some c.graph.dim := by
            rw [dimension]
            exact (ite_eq_left good).trans (congrArg some count)
          have gen := symmetries_exact hs
          refine ⟨?_, M.val, by rw [hM]; rfl,
            ⟨hn, M.property.symm, order ▸ gen.2, dimension_exact gen.1 dim⟩, len,
            elements_basis gen.1 good (count.trans len.symm) eq⟩
          rw [QuarticCheck.checkRow, ite_eq_left hn, hM]
          dsimp only
          rw [hs]
          dsimp only
          rw [ite_eq_left ⟨order, dim⟩]
          exact h
        · cases h
  · cases h

theorem checkRows_sound {cs : List Claim} {es : List Entry} (h : checkRows n cs = some es) :
    QuarticCheck.checkRows n (cs.map Claim.graph) = some es ∧
      ∀ c ∈ cs, ∃ M : Matching n, c.Holds M := by
  induction cs generalizing es with
  | nil => exact ⟨h, fun _ h => nomatch h⟩
  | cons c cs ih =>
    rw [checkRows] at h
    split at h
    · cases h
    · rename_i e he
      split at h
      · cases h
      · rename_i es' hes
        cases h
        obtain ⟨graph, basis⟩ := checkRow_sound he
        obtain ⟨graphs, bases⟩ := ih hes
        refine ⟨by rw [List.map_cons, QuarticCheck.checkRows, graph]; dsimp only; rw [graphs],
          fun c' hc => ?_⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · exact basis
        · exact bases c' hc

/-- Checking can be split into batches. -/
theorem checkRows_append {cs more : List Claim} {es fs : List Entry}
    (h : checkRows n cs = some es) (h' : checkRows n more = some fs) :
    checkRows n (cs ++ more) = some (es ++ fs) := by
  induction cs generalizing es with
  | nil => cases h; exact h'
  | cons c cs ih =>
    rw [List.cons_append, checkRows]
    rw [checkRows] at h
    split at h
    · cases h
    · rename_i e he
      split at h
      · cases h
      · rename_i es' hes
        cases h
        rw [ih hes]
        rfl

end Canon.Quartic.Compact
