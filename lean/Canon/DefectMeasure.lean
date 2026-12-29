import Canon.DefectBraid

/-!
Postselection on any two distinct strands. We use twice the projector
to avoid division. The two branches then have identical nonzero mass
when one measured endpoint is stabilised by another partner. Neither
nonvanishing nor the sign of the newly paired endpoints is assumed.
-/
universe u v

namespace Canon.Defect
open Crossed

variable {A : Type u} [Lean.Grind.CommRing A] (w : Root A)

/-- A wave is live when it has a nonzero component. -/
def Live (v : Wave A) : Prop := ∃ b, v b ≠ 0

def zeroWave : Wave A := fun _ => 0

theorem live_iff {v : Wave A} : Live v ↔ v ≠ zeroWave := by
  constructor
  · rintro ⟨b,h⟩ rfl
    exact h rfl
  · intro h
    apply Classical.byContradiction
    intro hn
    simp [Live] at hn
    exact h (funext hn)

theorem twice_nonzero (w : Root A) {x : A} (h : x ≠ 0) : 2 * x ≠ 0 := by
  intro he
  have e := congrArg (fun y => y * (w.invRoot * w.invRoot)) he
  have t := congrArg (fun y => y * x) (twice_inverse w)
  apply h
  grind

theorem rotate_live {v : Wave A} (h : Live v) (r : Bool) (i : Nat) :
    Live (rotate w r i v) := by
  obtain ⟨b,hb⟩ := h
  rw [live_iff]
  intro hz
  have z : rotate w (!r) i zeroWave = zeroWave := by
    funext t
    simp only [rotate, add, scale, gamma, zeroWave]
    grind
  have h := rotate_inverse w r i v
  rw [hz, z] at h
  exact twice_nonzero w hb (congrFun h.symm b)

theorem probe_zero (i j : Nat) : probe w i j zeroWave = zeroWave := by
  funext b
  simp only [probe, scale, gamma, zeroWave]
  grind

/-- Twice the signed projector. -/
def post (i j : Nat) (o : Bool) (v : Wave A) : Wave A :=
  add v (scale (sign o) (probe w i j v))

theorem post_eigen {i j : Nat} (h : i ≠ j) (o : Bool) (v : Wave A) :
    Eigen w i j o (post w i j o v) := by
  unfold Eigen post
  rw [probe_add, probe_scale, probe_sq w h]
  funext b
  have := sign_sq (A := A) o
  simp only [scale, add]
  grind

theorem definite {i j : Nat} {s : Bool} {v : Wave A} (e : Eigen w i j s v) :
    post w i j s v = scale 2 v ∧ post w i j (!s) v = zeroWave := by
  unfold Eigen at e
  unfold post
  rw [e]
  have := sign_sq (A := A) s
  constructor <;> funext b <;> simp only [sign_not, scale, add, zeroWave] <;> grind

theorem gamma_probe {i j k : Nat} (ki : k ≠ i) (kj : k ≠ j) (v : Wave A) :
    gamma w k (probe w i j v) = probe w i j (gamma w k v) := by
  unfold probe
  rw [gamma_scale, gamma_anti w ki, gamma_anti w kj, gamma_scale]
  funext b
  simp only [scale]
  grind

theorem disjoint {i j k l : Nat} (ki : k ≠ i) (kj : k ≠ j) (li : l ≠ i) (lj : l ≠ j)
    (v : Wave A) : probe w k l (probe w i j v) = probe w i j (probe w k l v) := by
  change scale _ (gamma w k (gamma w l (probe w i j v))) = probe w i j (scale _ (gamma w k (gamma w l v)))
  rw [gamma_probe w li lj, gamma_probe w ki kj, probe_scale]

theorem unchanged {i j k l : Nat} {o : Bool} {v : Wave A}
    (ki : k ≠ i) (kj : k ≠ j) (li : l ≠ i) (lj : l ≠ j)
    (e : Eigen w k l o v) (m : Bool) : Eigen w k l o (post w i j m v) := by
  unfold Eigen at *
  unfold post
  rw [probe_add, probe_scale, disjoint w ki kj li lj, e, probe_scale]
  funext b
  simp only [scale, add]
  grind

/-- Anticommuting parity checks swap the two outcome subspaces. -/
theorem incident {i j k : Nat} (ik : i ≠ k) (ij : i ≠ j) (kj : k ≠ j)
    (v : Wave A) :
    probe w i k (probe w i j v) = scale (-1) (probe w i j (probe w i k v)) := by
  simp only [probe, gamma_scale]
  rw [gamma_anti w ik.symm, gamma_anti w ij.symm, gamma_scale, gamma_scale,
    gamma_sq, gamma_sq, gamma_anti w kj]
  funext b
  simp only [scale]
  grind

/-- Changing partners multiplies the three oriented signs along k → i → j → l. -/
theorem repair {i j k l : Nat} {p q : Bool} {v : Wave A}
    (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) (li : l ≠ i) (lj : l ≠ j)
    (e : Eigen w i k p v) (f : Eigen w j l q v) (m : Bool) :
    Eigen w k l ((!p) ^^ m ^^ q) (post w i j m v) := by
  have paired : probe w i k (probe w j l v) =
      scale (-1) (probe w i j (probe w k l v)) := by
    simp only [probe, gamma_scale]
    rw [gamma_anti w kj, gamma_scale]
    funext b
    simp only [scale]
    grind
  unfold Eigen at *
  rw [f, probe_scale, e] at paired
  have h := congrArg (probe w i j) paired
  simp only [probe_scale, probe_sq w ij] at h
  unfold post
  rw [probe_add, probe_scale, disjoint w ki kj li lj]
  funext b
  have h1 := congrFun h b
  have h2 := congrFun paired b
  have hs := sign_sq (A := A) m
  simp only [scale, sign_mul, sign_not, add] at h1 h2 ⊢
  grind

theorem branches {i j k : Nat} {p : Bool} {v : Wave A}
    (ij : i ≠ j) (ik : i ≠ k) (kj : k ≠ j)
    (e : Eigen w i k p v) (m : Bool) :
    probe w i k (post w i j m v) = scale (sign p) (post w i j (!m) v) := by
  unfold Eigen at e
  unfold post
  rw [probe_add, probe_scale, incident w ik ij kj, e, probe_scale]
  funext b
  simp only [scale, sign_not, add]
  grind

theorem post_live {i j k : Nat} {p : Bool} {v : Wave A}
    (ij : i ≠ j) (ik : i ≠ k) (kj : k ≠ j)
    (e : Eigen w i k p v) (hv : Live v) (m : Bool) : Live (post w i j m v) := by
  rw [live_iff]
  intro hz
  have eq := branches w ij ik kj e m
  rw [hz, probe_zero] at eq
  obtain ⟨b, hb⟩ := hv
  have h1 := congrFun hz b
  have h2 := congrFun eq b
  have hs := sign_sq (A := A) p
  apply twice_nonzero w hb
  simp only [post, add, scale, zeroWave, sign_not] at h1 h2
  grind

/-- A model of squared norm. Over the complex numbers take the sum
of squared moduli over a finite register. Probes are signed permutations. -/
structure Mass (n : Nat) (B : Type v) [Lean.Grind.CommRing B] where
  value : Wave A → B
  half : B
  twice : 2 * half = 1
  signed : ∀ s v, value (scale (sign s) v) = value v
  probe_preserves : ∀ i j, i < n → j < n → ∀ v, value (probe w i j v) = value v
  parallelogram : ∀ v u, value (add v u) + value (add v (scale (-1) u)) = 2 * (value v + value u)

/-- For each requested outcome, twice its projection has twice the mass.
Dividing by four gives probability exactly one half. -/
theorem half_mass {B : Type v} [Lean.Grind.CommRing B] {n : Nat} (norm : Mass w n B)
    {i j k : Nat} {p : Bool} {v : Wave A}
    (hi : i < n) (hj : j < n) (hk : k < n)
    (ij : i ≠ j) (ik : i ≠ k) (kj : k ≠ j)
    (e : Eigen w i k p v) (m : Bool) :
    norm.value (post w i j m v) = 2 * norm.value v := by
  have inv := congrArg norm.value (branches w ij ik kj e m)
  rw [norm.probe_preserves _ _ hi hk, norm.signed] at inv
  have h := norm.parallelogram v (scale (sign m) (probe w i j v))
  rw [norm.signed, norm.probe_preserves _ _ hi hj, scale_scale,
    show (-1 : A) * sign m = sign (!m) by rw [sign_not]; grind] at h
  unfold post at *
  rw [← inv] at h
  have := norm.twice
  have aux (a b : B) (eq : a+a = 2*(b+b)) : a = 2*b := by
    have e := congrArg (fun y => y * norm.half) eq
    have e' := congrArg (fun y => y * (a - 2*b)) norm.twice
    grind
  exact aux _ _ h

end Canon.Defect
