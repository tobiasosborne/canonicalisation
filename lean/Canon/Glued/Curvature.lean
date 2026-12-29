import Canon.Glued.Signs
import Canon.Glued.Spectrum

/-!
# An exact reduction of the supplied contraction

Conjugate the checked input generators into the representative. These
supply the Fourier labels used for both independence and the proposed
coordinate identity.
-/

namespace Canon.Glued

open Lean.Grind Schreier QuarticCheck Matching Quartic.Compact
open Quartic.Ordinary (point)

variable {n : Nat} {M N : Matching n} {S : List (Move n)} {k : Nat} {t : Move n}

def conjugate (t g : Move n) := t.mul (g.mul t.inv)

private theorem gen_inv {A : List (Aut M)} {g : Aut M} (h : Gen A g) : Gen A g.inv := by
  induction h with
  | one =>
    rw [show (Aut.one M).inv = Aut.one M from Aut.ext fun _ => rfl]
    exact .one
  | @step a b ha _ ih =>
    rw [show (a.mul b).inv = b.inv.mul (a.inv.mul (Aut.one M)) from Aut.ext fun s => by
      rw [Aut.mul_apply, Aut.mul_apply, Aut.one_apply]
      change (tab _) s = _
      rw [tab_apply]
      rfl]
    exact ih.mul (.back ha .one)
  | @back a b ha _ ih =>
    rw [show (a.inv.mul b).inv = b.inv.mul (a.mul (Aut.one M)) from Aut.ext fun s => by
      rw [Aut.mul_apply, Aut.mul_apply, Aut.one_apply]
      change (tab _) s = _
      rw [tab_apply]
      rfl]
    exact ih.mul (.step ha .one)

theorem representative_group (full : Exact (moves n) (whole M).Fix S k) (path : Maps t M N) :
    ∃ A : List (Aut N), A.map Subtype.val = S.map (conjugate t) ∧ ∀ a : Aut N, Gen A a := by
  let wrap (g : {a // a ∈ S}) : Aut N :=
    ⟨conjugate t g.val, path.mul ((whole_iff.mp (full.inside _ g.property)).mul path.inv)⟩
  let A := S.attach.map wrap
  refine ⟨A, ?_, fun a => ?_⟩
  · rw [show A = S.attach.map wrap from rfl, List.map_map]
    exact List.attach_map_val (f := conjugate t)
  · have generated {g} (e : Generated (moves n) S g) :
        ∃ b : Aut N, Gen A b ∧ b.val = conjugate t g := by
      induction e with
      | one => exact ⟨_, .one, Move.ext fun _ => by simp [moves, conjugate]⟩
      | @gen g hg =>
        let a := wrap ⟨g, hg⟩
        have mem : a ∈ A := List.mem_map.mpr ⟨⟨g, hg⟩, List.mem_attach _ _, rfl⟩
        exact ⟨_, .step mem .one, Move.ext fun s => by rw [Aut.mul_apply, Aut.one_apply]⟩
      | @mul g h _ _ ih ij =>
        obtain ⟨a, ha, ea⟩ := ih
        obtain ⟨b, hb, eb⟩ := ij
        refine ⟨_, hb.mul ha, Move.ext fun s => ?_⟩
        rw [Aut.mul_apply, ea, eb]
        simp [moves, conjugate]
      | @inv g _ ih =>
        obtain ⟨a, ha, ea⟩ := ih
        refine ⟨_, gen_inv ha, ?_⟩
        change a.val.inv = conjugate t g.inv
        rw [ea]
        exact Move.ext fun s => by simp [conjugate, Move.inv, Move.mul]
    have b := full.spans _ (whole_iff.mpr (path.inv.mul (a.property.mul path)))
    obtain ⟨c, hc, ec⟩ := generated b
    have same : c = a := Aut.ext fun s => by rw [ec]; simp [conjugate]
    exact same ▸ hc

/-- Each row specifies one ordinary contraction and its coefficient. -/
abbrev Terms := List (Nat × Rat)

def value (ts : Terms) (f : Choice n → Rat) : Rat :=
  lsum ts fun z => z.2 * f (point n z.1)

/-- The residual of a proposed coordinate identity. Ignore zero entries only
after recording the entire claimed basis for the independence check. -/
def residual (t : Move n) (ts : Terms) (f : Choice n → Eis) : Eis :=
  flip (parity t) (f (t.carry fun _ => 0)) +
    -(lsum (ts.filter fun z => z.2 != 0) fun z => Eis.ofRat z.2 * f (point n z.1))

theorem residual_eq (t : Move n) (ts : Terms) (f : Choice n → Eis) :
    residual t ts f = flip (parity t) (f (t.carry fun _ => 0)) +
      -(lsum ts fun z => Eis.ofRat z.2 * f (point n z.1)) := by
  rw [residual]
  congr 2
  induction ts with
  | nil => rfl
  | cons z ts ih =>
    rw [List.filter_cons, lsum_cons]
    split
    · rw [lsum_cons, ih]
    · rename_i h
      have zero : z.2 = 0 := by simpa using h
      rw [ih, zero, show Eis.ofRat 0 = 0 from rfl]
      grind

theorem residual_linear (t : Move n) (ts : Terms) : Linear (residual t ts) := by
  have sums := linear_sum ts (fun z => Eis.ofRat z.2) (fun z => point n z.1)
  constructor
  · intro f g
    simp only [residual_eq, flip_add]
    rw [sums.add f g]
    grind
  · intro a f
    simp only [residual_eq]
    rw [sums.smul a f, ← mul_flip]
    grind

/-- Equality in the quotient of the signed pairing choices at the representative. -/
def Reduction (N : Matching n) (t : Move n) (ts : Terms) : Prop :=
  ∀ f, Riemann N f → flip (parity t) (f (t.carry fun _ => 0)) = value ts f

private theorem flip_re (b : Bool) (x : Eis) : (flip b x).re = flip b x.re := by cases b <;> rfl
private theorem flip_im (b : Bool) (x : Eis) : (flip b x).im = flip b x.im := by cases b <;> rfl

theorem residual_iff (N : Matching n) (t : Move n) (ts : Terms) :
    (∀ f, Riemann N f → residual t ts f = 0) ↔ Reduction N t ts := by
  have re (f : Choice n → Eis) :
      (residual t ts f).re = flip (parity t) (f (t.carry fun _ => 0)).re +
        -value ts (fun x => (f x).re) := by
    rw [residual_eq, Eis.re_add, Eis.re_neg, Eis.lsum_re, flip_re, value]
    congr 2
    exact lsum_congr fun _ _ => by simp [Eis.ofRat]; grind
  have im (f : Choice n → Eis) :
      (residual t ts f).im = flip (parity t) (f (t.carry fun _ => 0)).im +
        -value ts (fun x => (f x).im) := by
    rw [residual_eq, Eis.im_add, Eis.im_neg, Eis.lsum_im, flip_im, value]
    congr 2
    exact lsum_congr fun _ _ => by simp [Eis.ofRat]; grind
  constructor
  · intro h f hf
    let F (x : Choice n) := Eis.ofRat (f x)
    have big : Riemann N F := (riemann_split N _).mpr ⟨hf, (riemann_subspace N).zero⟩
    have e := re F
    rw [h _ big, Eis.re_zero] at e
    change 0 = flip (parity t) (f (t.carry fun _ => 0)) + -value ts f at e
    grind
  · intro h f hf
    obtain ⟨hr, hi⟩ := (riemann_split N _).mp hf
    apply Eis.ext
    · rw [re, Eis.re_zero, ← h _ hr]; grind
    · rw [im, Eis.im_zero, ← h _ hi]; grind

variable {ts : Terms}

/-- A single label pass serves the dimension, the binary independence
test, and the proof of the particular rational identity. -/
def curvatureCheck (S : List (Move n)) (t : Move n) (ts : Terms) : Bool :=
  let tables := (S.map (conjugate t)).map table
  let L := label tables
  consistent tables L && countFin (2 ^ n) (alive L) == ts.length &&
    Quartic.Ordinary.independent n L (ts.map Prod.fst) && probes L (residual t ts)

/-- The terms form a basis, and the submitted coordinates give the value
of the original ordered quartets in every allowed functional. -/
theorem curvature_sound (full : Exact (moves n) (whole M).Fix S k) (path : Maps t M N)
    (ok : curvatureCheck S t ts = true) :
    Quartic.Ordinary.Basis N (ts.map Prod.fst) ∧ Reduction N t ts := by
  obtain ⟨A, eq, gen⟩ := representative_group full path
  have maps : (S.map (conjugate t)).map table = A.map fun g => table g.val := by
    rw [← eq, List.map_map]; rfl
  rw [curvatureCheck, maps] at ok
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨consistent, count⟩, independent⟩, solved⟩ := ok
  have dim : dimension A = some (ts.map Prod.fst).length := by
    rw [dimension, ite_eq_left consistent, List.length_map, count]
  have hw : Root Eis.omega := ⟨Eis.omega_spec, Eis.three_ne_zero⟩
  exact ⟨Quartic.Ordinary.independent_basis gen consistent
      (riemann_rational (dimension_eis hw gen dim)) independent,
    (residual_iff N t ts).mp ((probes_iff gen consistent (residual_linear t ts)).mp solved)⟩

/-- Literal relation on raw matchings. The right side contains only the
claimed ordinary contractions on the reported representative. -/
theorem Reduction.literal (h : Reduction N t ts) (path : Maps t M N)
    (f : Matching n → Rat) (hf : Curved f) :
    f M = lsum ts fun z => z.2 * f (Quartic.Ordinary.contraction N z.1) := by
  have inv : t.inv.inv = t := Move.ext fun _ => rfl
  rw [hf.transport path.inv, parity_inv, inv]
  exact h _ (hf.riemann N)

/-- Re-index the output rows by positions, with no loss of multiplicity. -/
theorem indexed (ts : Terms) (f : Choice n → Rat) :
    value ts f = lsum (List.finRange ts.length) fun i => ts[i].2 * f (point n ts[i].1) := by
  have eq : (List.finRange ts.length).map (fun i : Fin ts.length => ts[i]) = ts := by
    apply List.ext_getElem <;> simp
  rw [value]
  conv => lhs; rw [← eq]
  rw [lsum_map]

theorem basis_indexed (basis : Quartic.Ordinary.Basis N (ts.map Prod.fst)) :
    Coordinates (Riemann (F := Rat) N)
      (fun (i : Fin ts.length) f => f (point n ts[i].1)) := by
  let back (i : Fin (ts.map Prod.fst).length) : Fin ts.length := i.cast (List.length_map _)
  have pick (i : Fin (ts.map Prod.fst).length) : (ts.map Prod.fst)[i] = ts[back i].1 := by
    simp [back]
  intro q
  obtain ⟨f, hf, vals, only⟩ := basis fun i => q (back i)
  refine ⟨f, hf, fun i => ?_, fun g hg eg => only g hg fun j => ?_⟩
  · have e := vals (i.cast (List.length_map _).symm)
    dsimp only at e
    rw [pick] at e
    exact e
  · dsimp only
    rw [pick]
    exact eg (back j)

/-- Any second vector satisfying the same signed pairing identity agrees
coefficient by coefficient, even if the dimension is zero. -/
theorem Reduction.unique (h : Reduction N t ts)
    (basis : Quartic.Ordinary.Basis N (ts.map Prod.fst)) (a : Fin ts.length → Rat)
    (ha : ∀ f, Riemann N f → flip (parity t) (f (t.carry fun _ => 0)) =
      lsum (List.finRange ts.length) fun i => a i * f (point n ts[i].1)) :
    a = fun i => ts[i].2 := by
  obtain ⟨b, hb, delta⟩ := (basis_indexed basis).dual
  funext i
  have eq := h _ (hb i)
  rw [ha _ (hb i), indexed] at eq
  have single (c : Fin ts.length → Rat) :
      (lsum (List.finRange ts.length) fun j => c j * b i (point n ts[j].1)) = c i := by
    rw [lsum_single (List.nodup_finRange _) (List.mem_finRange i)
      (fun j _ ne => by rw [delta, ite_eq_right ne]; grind), delta, ite_eq_left rfl]
    grind
  exact (single a).symm.trans (eq.trans (single fun j => ts[j].2))

end Canon.Glued
