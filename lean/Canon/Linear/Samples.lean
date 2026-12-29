import Canon.Linear.Check

/-!
# Certifying independence by evaluation on samples

The matrix comes from an external evaluator, as residues of evaluations
after clearing denominators. A dependence over the rationals would have
to vanish on *every* sample. We eliminate the samples, preserving that
property, then use triangular descent on the transpose.
-/
namespace Canon.Linear.Samples
open QuarticCheck Residues

variable {d : Nat} {m : Int} {x : Fin d → Rat} {v u : Vec} {a b : Echelon}

def Agrees (x : Fin d → Rat) (m : Int) (v : Vec) : Prop :=
  ∃ z : Fin d → Int, (∀ i, z i % m = entry v i.val % m) ∧
    lsum (List.finRange d) (fun i => x i * (z i : Rat)) = 0

theorem Agrees.add (h : Agrees x m v) (k : Agrees x m u) : Agrees x m (add m v u) := by
  obtain ⟨z,hz,h⟩ := h
  obtain ⟨w,hw,k⟩ := k
  refine ⟨fun i => z i + w i, fun i => ?_, ?_⟩
  · rw [entry_add]
    exact plus (hz i) (hw i)
  · simp only [Rat.intCast_add,Rat.mul_add,lsum_add,h,k,Rat.add_zero]

theorem Agrees.mul (q : Int) (h : Agrees x m v) : Agrees x m (mul m q v) := by
  obtain ⟨z,hz,h⟩ := h
  refine ⟨fun i => q * z i, fun i => ?_, ?_⟩
  · rw [entry_mul]
    exact times _ (hz i)
  · rw [← show (q : Rat) * lsum (List.finRange d) (fun i => x i * (z i : Rat)) = 0 by
        rw [h,Rat.mul_zero],← lsum_mul]
    exact lsum_congr fun _ _ => by rw [Rat.intCast_mul]; grind

def Holds (x : Fin d → Rat) (m : Int) (a : Echelon) :=
  ∀ i w, a[i]? = some w → Agrees x m w ∧ leading i w

theorem Holds.eliminate (h : Holds x m a) (hv : Agrees x m v) (k : Nat) :
    Agrees x m (Residues.eliminate m a k v) := by
  induction k generalizing v with
  | zero => exact hv
  | succ k ih =>
    cases v with
    | nil => exact hv
    | cons t ts =>
      rw [Residues.eliminate]
      split
      · exact hv
      · rename_i p e
        exact ih (hv.add ((h _ _ e).1.mul _))

/-- The order of samples is a hint. Every accepted row has leading one,
so a failed inverse proposal merely loses an opportunity to certify. -/
def append (m : Int) (a : Echelon) (v : Vec) : Option Echelon := do
  let t :: ts := eliminate m a a.size v | none
  let w := mul m (inverseAux m.toNat t.2.toNat 0 1) (t :: ts)
  if leading a.size w then some (a.push w) else none

theorem Holds.append (h : Holds x m a) (hv : Agrees x m v) (ok : append m a v = some b) :
    Holds x m b := by
  have res := h.eliminate hv a.size
  cases e : Residues.eliminate m a a.size v with
  | nil => rw [Samples.append,e] at ok; contradiction
  | cons t ts =>
    rw [Samples.append,e] at ok
    rw [e] at res
    let w := mul m (inverseAux m.toNat t.2.toNat 0 1) (t :: ts)
    change (if leading a.size w then some (a.push w) else none) = some b at ok
    split at ok
    · rename_i lead
      obtain rfl := Option.some.inj ok
      intro i u eq
      rw [Array.getElem?_push] at eq
      split at eq
      · rename_i hi
        subst i
        obtain rfl := Option.some.inj eq
        exact ⟨res.mul _,lead⟩
      · exact h _ _ eq
    · contradiction

theorem Holds.independent (h : Holds x m a) (hm : 1 < m) (count : a.size = d) : ∀ i, x i = 0 := by
  let v (i : Fin d) : Vec := a[i.val]'(by omega)
  have at_i (i : Fin d) := h i.val (v i) (Array.getElem?_eq_some_iff.mpr ⟨by omega,rfl⟩)
  let z (i : Fin d) := Classical.choose (at_i i).1
  have hz (i : Fin d) := Classical.choose_spec (at_i i).1
  refine Quartic.Ordinary.triangular_free (s := Fin.val) (V := fun i j => z j i)
    hm (fun _ _ => Fin.ext) ?_ ?_ (fun j => (hz j).2)
  · intro i
    apply Int.dvd_iff_emod_eq_zero.mpr
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
    rw [(hz i).1, leading_entry (at_i i).2 (Nat.le_refl _), ite_eq_left rfl]
  · intro i j lt
    apply Int.dvd_iff_emod_eq_zero.mpr
    rw [(hz j).1, leading_entry (at_i j).2 (Nat.le_of_lt lt), ite_eq_right (Nat.ne_of_lt lt),
      Int.zero_emod]

def test (m : Int) (d : Nat) (rows : List Vec) : Bool :=
  if 1 < m then
    match rows.foldlM (append m) #[] with
    | some a => a.size == d
    | none => false
  else false

theorem independent {rows : List Vec} (ok : test m d rows)
    (all : ∀ v ∈ rows, Agrees x m v) : ∀ i, x i = 0 := by
  unfold test at ok
  split at ok
  · rename_i hm
    split at ok
    · rename_i a ha
      apply Holds.independent (a := a) _ hm (eq_of_beq ok)
      suffices built : ∀ b, Holds x m b → rows.foldlM (append m) b = some a → Holds x m a from
        built #[] (by intro i w e; simp at e) ha
      clear ha ok
      induction rows with
      | nil =>
        intro b hb e
        obtain rfl := Option.some.inj e
        exact hb
      | cons v vs ih =>
        intro b hb e
        rw [List.foldlM_cons] at e
        obtain ⟨c,hc,rest⟩ := Option.bind_eq_some_iff.mp e
        exact ih (fun u hu => all u (List.mem_cons_of_mem _ hu)) c
          (hb.append (all _ List.mem_cons_self) hc) rest
    · contradiction
  · contradiction

end Canon.Linear.Samples
