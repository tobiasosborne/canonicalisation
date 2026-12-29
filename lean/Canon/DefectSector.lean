import Canon.DefectTrace
import Canon.DefectPower

/-!
Projective equality on a total-charge sector. A linear operator preserving
the register and commuting with every fermion bilinear is scalar on each
sector. We prove this entry by entry using the pair coordinates, with no
appeal to irreducibility of a spin representation.
-/
universe u

namespace Canon.Defect
open Crossed

def Bounded (n : Nat) (b : Bits) : Prop := ∀ j, n ≤ j → b j = false

def Supported {A : Type u} [Zero A] (n : Nat) (q : Bool) (v : Wave A) : Prop :=
  ∀ b, ¬ Register n q b → v b = 0

def Within {A : Type u} [Zero A] (n : Nat) (v : Wave A) : Prop :=
  ∀ b, ¬ Bounded n b → v b = 0

theorem bounded_toggle {n j : Nat} (h : j < n) (b : Bits) :
    Bounded n (toggle j b) ↔ Bounded n b := by
  have he (k : Nat) (hk : n ≤ k) : toggle j b k = b k := by
    simp [toggle, show k ≠ j by omega]
  exact ⟨fun f k hk => (he k hk).symm.trans (f k hk),
    fun f k hk => (he k hk).trans (f k hk)⟩

/-- Pair flips connect exactly the words of a given parity, with a common tail. -/
theorem connected {B : Type u} (φ : Bits → B) (n : Nat) (b c : Bits)
    (tail : ∀ j, n ≤ j → b j = c j) (same : pref b n = pref c n)
    (fixed : ∀ j, 0 < j → j < n → ∀ t, φ t = φ (toggle 0 (toggle j t))) : φ b = φ c := by
  induction n generalizing b c with
  | zero => rw [show b = c from funext (fun j => tail j (Nat.zero_le _))]
  | succ n ih =>
    rw [pref,pref] at same
    have inner := fun j (hj : 0 < j) (hk : j < n) => fixed j hj (by omega)
    by_cases h : b n = c n
    · refine ih b c ?_ ?_ inner
      · intro j hj
        by_cases e : j = n
        · exact e.symm ▸ h
        exact tail j (by omega)
      · rw [h] at same
        cases hc : c n <;> simp [hc] at same <;> exact same
    have hn : 0 < n := by
      by_cases z : n = 0
      · subst n; simp [pref] at same; contradiction
      omega
    rw [fixed n hn (by omega) b]
    refine ih _ c ?_ ?_ inner
    · intro j hj
      by_cases e : j = n
      · subst j
        simp [toggle, show n ≠ 0 by omega]
        cases he : b n <;> cases hf : c n <;> simp [he,hf] at h ⊢
      · simp [toggle, e, show j ≠ 0 by omega, tail j (by omega)]
    · simp [pref_toggle,hn]
      cases he : b n <;> cases hf : c n <;> simp [he,hf] at h same ⊢ <;> simp_all

section Scalar
variable {A : Type u} [Lean.Grind.CommRing A] (w : Root A)

/-- A homogeneous additive operation with no leakage. -/
structure Linear (n : Nat) (U : Wave A → Wave A) : Prop where
  homogeneous : ∀ a v, U (scale a v) = scale a (U v)
  additive : ∀ v t, U (add v t) = add (U v) (U t)
  sector : ∀ q v, Supported n q v → Supported n q (U v)

/-- All unordered pairs are allowed. The commuting relation is on the
full wave functions so it can also be used on coordinate masks. -/
def Commutes (n : Nat) (U : Wave A → Wave A) : Prop :=
  ∀ i j, i < 2*n → j < 2*n → ∀ v, U (probe w i j v) = probe w i j (U v)

def mask (j : Nat) (s : Bool) (v : Wave A) : Wave A :=
  fun b => if b j = s then v b else 0

def truncate (b : Bits) (v : Wave A) : Nat → Wave A
  | 0 => v
  | n+1 => mask n (b n) (truncate b v n)

theorem truncate_at (b : Bits) (v : Wave A) (n : Nat) : truncate b v n b = v b := by
  induction n <;> simp_all [truncate, mask]

theorem truncate_eq {b : Bits} {v : Wave A} {n : Nat} (hb : Bounded n b)
    (hv : Within n v) : truncate b v n = scale (v b) (ket b) := by
  have zero (t) (k) (j) (hj : j < k) (ne : t j ≠ b j) : truncate b v k t = 0 := by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [truncate,mask]
      split
      · exact ih (by by_cases z : j = k; subst j; contradiction; omega)
      · rfl
  have orig (t) (k) (e : v t = 0) : truncate b v k t = 0 := by
    induction k <;> simp_all [truncate, mask]
  funext t
  by_cases eq : t = b
  · subst t
    rw [truncate_at]
    simp [scale,ket]
    grind
  have z : truncate b v n t = 0 := by
    by_cases ht : Bounded n t
    · apply Classical.byContradiction
      intro hn
      apply eq
      funext j
      by_cases hj : j < n
      · exact Classical.byContradiction fun ne => hn (zero t n j hj ne)
      · rw [ht j (by omega),hb j (by omega)]
    exact orig t n (hv t ht)
  rw [z]
  simp [scale,ket,eq]
  grind

theorem mask_eq (j : Nat) (s : Bool) (v : Wave A) :
    scale 2 (mask j s v) = add v (scale (sign s) (probe w (2*j) (2*j+1) v)) := by
  funext b
  simp only [scale,add,mask,probe_even]
  cases s <;> cases b j <;> simp [sign] <;> grind

variable {n : Nat} {U : Wave A → Wave A}

theorem diagonal_at (lin : Linear n U) (comm : Commutes w n U)
    (b : Bits) (hb : Bounded n b) (v : Wave A) (hv : Within n v) :
    U v b = v b * U (ket b) b := by
  have hm (j : Nat) (hj : j < n) (t : Wave A) (s : Bool) :
      U (mask j s t) = mask j s (U t) := by
    have he := congrArg U (mask_eq w j s t)
    rw [lin.homogeneous, lin.additive, lin.homogeneous, comm _ _ (by omega) (by omega),
      ← mask_eq] at he
    funext a
    have ee := congrFun he a
    simp only [scale] at ee
    apply Classical.byContradiction
    intro ne
    apply twice_nonzero w (x := U (mask j s t) a - mask j s (U t) a) (by grind)
    grind
  have ht (k : Nat) (hk : k ≤ n) : U (truncate b v k) = truncate b (U v) k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [truncate, hm _ (by omega), ih (by omega), truncate]
  have result := congrFun (ht n (Nat.le_refl n)) b
  rw [truncate_at, truncate_eq hb hv, lin.homogeneous] at result
  exact result.symm

theorem across_diagonal (lin : Linear n U) (comm : Commutes w n U) (j : Nat)
    (pos : 0 < j) (hj : j < n) (b : Bits) (hb : Bounded n b) :
    U (ket b) b = U (ket (toggle 0 (toggle j b))) (toggle 0 (toggle j b)) := by
  let t := toggle 0 (toggle j b)
  let P := probe w (2*j) 0
  have ht : Bounded n t :=
    (bounded_toggle (by omega : 0 < n) _).mpr ((bounded_toggle hj _).mpr hb)
  have sup : Within n (P (ket b)) := by
    intro c hc
    have ne : toggle 0 (toggle j c) ≠ b := by
      intro eq
      have h := hb
      rw [← eq, bounded_toggle (by omega : 0 < n), bounded_toggle hj] at h
      contradiction
    simp [P,probe,scale,gamma,show 2*j/2 = j by omega,ket,ne]
    grind
  have eq := diagonal_at w lin comm t ht (P (ket b)) sup
  have inv (v : Wave A) : P (P v) = v := probe_sq w (by omega : 2*j ≠ 0) v
  have acted (v : Wave A) :
      P v b = (-imaginary w * phase w (2*j) b * phase w 0 (toggle j b)) * v t := by
    simp only [P,probe,scale,gamma,t,show 2*j / 2 = j by omega,show 0/2 = 0 from rfl]
    grind
  have hc : U (P (ket b)) = P (U (ket b)) := comm _ _ (by omega) (by omega) _
  rw [hc] at eq
  have result := congrArg (fun z => (-imaginary w * phase w (2*j) b *
    phase w 0 (toggle j b)) * z) eq
  rw [← acted, ← Lean.Grind.Semiring.mul_assoc, ← acted, inv, inv] at result
  rw [show ket (A := A) b b = 1 by simp [ket], Lean.Grind.Semiring.one_mul] at result
  exact result

theorem scalar (lin : Linear n U) (comm : Commutes w n U) (q : Bool) :
    ∃ c : A, ∀ v, Supported n q v → U v = scale c v := by
  classical
  by_cases has : ∃ x, Register n q x
  · obtain ⟨x,hx⟩ := has
    let φ := fun b => if Bounded n b then U (ket b) b else 0
    have fixed (j) (pos : 0 < j) (hj : j < n) (b) : φ b = φ (toggle 0 (toggle j b)) := by
      unfold φ
      simp only [bounded_toggle hj, bounded_toggle (Nat.lt_trans pos hj)]
      split
      · exact across_diagonal w lin comm j pos hj b (by assumption)
      · rfl
    refine ⟨φ x, fun v hv => ?_⟩
    funext b
    by_cases h : Register n q b
    · have bounded : Bounded n b := h.2
      have tail (j) (hj : n ≤ j) : b j = x j := (h.2 j hj).trans (hx.2 j hj).symm
      have within : Within n v := fun t ht => hv t (fun z => ht z.2)
      have eq := connected φ n b x tail (h.1.trans hx.1.symm) fixed
      rw [diagonal_at w lin comm b bounded v within, scale, ← eq]
      simp only [φ,bounded,ite_true]
      grind
    · rw [lin.sector q v hv b h, scale, hv b h]
      grind
  · refine ⟨1, fun v hv => ?_⟩
    funext b
    have out : ¬Register n q b := fun h => has ⟨b,h⟩
    rw [lin.sector q v hv b out, scale, hv b out]
    grind

theorem Linear.comp {V : Wave A → Wave A} (f : Linear n U) (g : Linear n V) :
    Linear n (V ∘ U) := by
  refine ⟨?_,?_,fun q v h => g.sector q _ (f.sector q v h)⟩
  · intro a v; simp [f.homogeneous,g.homogeneous]
  · intro v u; simp [f.additive,g.additive]

theorem Linear.identity (n : Nat) : Linear (A := A) n id :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h⟩

theorem linear_exchange (s : Signs) (d : Bool) {i : Nat} (hi : i+1 < 2*n) :
    Linear n (exchange w s d i) := by
  refine ⟨(Motion.tracked_exchange w s d i).linear,?_,fun _ _ h => exchange_closed w hi h s⟩
  intro v t
  unfold exchange
  rw [rotate_add]
  funext b
  simp only [scale, add]
  grind

/-- A positive braid cannot annihilate a nonzero state. -/
theorem live_exchange (s : Signs) (d : Bool) (i : Nat) {v : Wave A} (h : Live v) :
    Live (exchange w s d i v) := by
  obtain ⟨c,hc⟩ := diagonal_unit w s d
  obtain ⟨b,hb⟩ := rotate_live w h (d ^^ s.fermion) i
  refine ⟨b, fun z => hb ?_⟩
  change w.value (diagonal s d) * rotate w (d ^^ s.fermion) i v b = 0 at z
  have := congrArg (fun y => c*y) z
  grind

open Motion

theorem linear_sweep (s : Signs) (d : Bool) {m : Nat} (hm : m < 2*n) :
    Linear n (sweepOp w s d m) := by
  induction m with
  | zero => exact Linear.identity n
  | succ m ih => exact Linear.comp (linear_exchange w s d hm) (ih (by omega))

theorem linear_times (lin : Linear n U) (m : Nat) : Linear n (times U m) := by
  induction m with
  | zero => exact Linear.identity n
  | succ m ih => exact Linear.comp ih lin

/-- A full twist is one scalar on the *entire* fixed-total space, not
just diagonal on a chosen basis. This theorem leaves that scalar symbolic. -/
theorem million_scalar (s : Signs) (d q : Bool) :
    ∃ c : A, ∀ v, Supported 500000 q v →
      Motion.times (Motion.sweepOp w s d 999999) 1000000 v = scale c v := by
  have lin := linear_sweep w s d (n := 500000) (m := 999999) (by decide)
  exact scalar w (linear_times lin 1000000) (million_channel w s d) q

theorem sweep_live (s : Signs) (d : Bool) (m : Nat) (v : Wave A) (hv : Live v) :
    Live (sweepOp w s d m v) := by
  induction m generalizing v with
  | zero => exact hv
  | succ m ih => exact ih _ (live_exchange w s d m hv)

theorem power_live (s : Signs) (d : Bool) (m k : Nat) {v : Wave A} (hv : Live v) :
    Live (Motion.times (sweepOp w s d m) k v) := by
  induction k with
  | zero => exact hv
  | succ k ih => exact sweep_live w s d m _ ih

theorem million_live (s : Signs) (d : Bool) {v : Wave A} (hv : Live v) :
    Live (Motion.times (sweepOp w s d 999999) 1000000 v) :=
  power_live w s d 999999 1000000 hv

theorem post_supported {v : Wave A} {q : Bool} (hv : Supported n q v) {i j : Nat}
    (hi : i < 2*n) (hj : j < 2*n) (s : Bool) : Supported n q (post w i j s v) := by
  intro b h
  have bi : i/2 < n := by omega
  have bj : j/2 < n := by omega
  have out : ¬Register n q (toggle (j/2) (toggle (i/2) b)) := by
    change ¬(_ ∧ Bounded n _)
    rw [bounded_toggle bj, bounded_toggle bi]
    simp only [pref_toggle, bi, bj, decide_true, Bool.true_xor, Bool.not_not]
    exact h
  simp only [post, add, scale, probe, gamma, hv b h, hv _ out]
  grind

/-- Each prefix of the replay acts within the declared total charge. -/
theorem stay_in_sector {ops : List Op} {r q : Bool} {v : Wave A}
    (ok : Allowed w (2*n) r v ops) (hv : Supported n q v) :
    Supported n q (ops.foldl (applyOp w r) v) := by
  induction ops generalizing v with
  | nil => exact hv
  | cons op ops ih =>
    obtain ⟨_,good,tail⟩ := ok
    apply ih tail
    cases op with
    | braid i inv =>
      have hi : i+1 < 2*n := good
      obtain ⟨j,rfl|rfl⟩ : ∃ j, i = 2*j ∨ i = 2*j+1 := ⟨i/2, by omega⟩
      · intro b out
        rw [applyOp, rotate_as_probe, probe_even, hv b out]; grind
      · intro b out
        have h := mt (adjacent_closed (n := n) (j := j) (q := q) (by omega) b).mp out
        rw [applyOp, rotate_as_probe, probe_odd, hv b out, hv _ h]; grind
    | measure i j m fair =>
      obtain ⟨ij,hj,_⟩ := good
      cases fair
      · exact hv
      · exact post_supported w hv (Nat.lt_trans ij hj) hj m

theorem trace_charge (hne : (1 : A) ≠ 0) {t : Trace} (ok : check t) :
    let b := initialBits t.channels
    Supported t.channels.size (pref b t.channels.size)
      (t.ops.foldl (applyOp w t.reverse) (ket b)) := by
  dsimp only
  apply stay_in_sector w (check_sound w hne ok).2.1
  intro c hc
  have ne : c ≠ initialBits t.channels := by
    intro eq
    apply hc
    rw [eq]
    refine ⟨rfl,fun j hj => ?_⟩
    simp [initialBits, getElem?_neg t.channels j (Nat.not_lt.mpr hj)]
  simp [ket,ne]

end Scalar
end Canon.Defect
