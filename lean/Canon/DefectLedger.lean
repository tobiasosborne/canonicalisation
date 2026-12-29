import Canon.DefectMeasure

/-!
A perfect matching stored at both endpoints. A transition reads and replaces at
most four slots. Every matching obtained by these transitions is witnessed by
a nonzero wave with precisely the listed eigenvalues. Endpoint indices use
unbounded naturals, and checks are performed before updating the state.
-/
universe u

namespace Canon.Defect
open Crossed

structure Slot where
  mate : Nat
  neg : Bool
  deriving DecidableEq, BEq, Repr, Inhabited

abbrev Ledger := Array Slot

def read (L : Ledger) (k : Nat) : Slot := L[k]?.getD default

def initialBits (xs : Array Bool) : Bits := fun j => xs[j]?.getD false

def initial (xs : Array Bool) : Ledger :=
  Array.ofFn fun k : Fin (2*xs.size) =>
    let j := k.val / 2
    let o := initialBits xs j
    if k.val % 2 = 0 then ⟨k.val+1,o⟩ else ⟨k.val-1,!o⟩

@[simp] theorem initial_size (xs : Array Bool) : (initial xs).size = 2*xs.size := by
  simp [initial]

private theorem initial_even {j : Nat} {xs : Array Bool} (h : j < xs.size) :
    read (initial xs) (2*j) = ⟨2*j+1, initialBits xs j⟩ := by
  simp [read, initial, show 2*j < 2*xs.size by omega,
    show 2*j / 2 = j by omega]

private theorem initial_odd {j : Nat} {xs : Array Bool} (h : j < xs.size) :
    read (initial xs) (2*j+1) = ⟨2*j, !(initialBits xs j)⟩ := by
  simp [read, initial, show 2*j+1 < 2*xs.size by omega,
    show (2*j+1) / 2 = j by omega]

/-- Overlapping update sites are harmless, since every replacement is
computed from the same input ledger. -/
def patch (L : Ledger) (f : Nat → Slot) (a b c d : Nat) : Ledger :=
  let v := f a
  let x := f b
  let y := f c
  let z := f d
  (((L.setIfInBounds a v).setIfInBounds b x).setIfInBounds c y).setIfInBounds d z

@[simp] theorem patch_size (L : Ledger) (f : Nat → Slot) (a b c d : Nat) :
    (patch L f a b c d).size = L.size := by simp [patch]

theorem patch_read {L : Ledger} {f : Nat → Slot} {a b c d k : Nat}
    (hk : k < L.size)
    (rest : k ≠ a → k ≠ b → k ≠ c → k ≠ d → read L k = f k) :
    read (patch L f a b c d) k = f k := by
  unfold read patch at *
  simp only [Array.getElem?_setIfInBounds, Array.size_setIfInBounds]
  by_cases hd : d = k
  · subst d; simp [hk]
  by_cases hc : c = k
  · subst c; simp [hk, hd]
  by_cases hb : b = k
  · subst b; simp [hk, hd, hc]
  by_cases ha : a = k
  · subst a; simp [hk, hd, hc, hb]
  simpa [ha,hb,hc,hd] using rest (Ne.symm ha) (Ne.symm hb) (Ne.symm hc) (Ne.symm hd)

def moveSlot (L : Ledger) (r : Bool) (i k : Nat) : Slot :=
  let a := swap i k
  let e := read L a
  ⟨swap i e.mate, e.neg ^^ negative r i a ^^ negative r i e.mate⟩

def cross (L : Ledger) (r : Bool) (i : Nat) : Ledger :=
  patch L (moveSlot L r i) i (i+1) (read L i).mate (read L (i+1)).mate

def cutSlot (L : Ledger) (i j : Nat) (m : Bool) (k : Nat) : Slot :=
  let a := read L i
  let b := read L j
  let t := (!a.neg) ^^ m ^^ b.neg
  if k = i then ⟨j,m⟩
  else if k = j then ⟨i,!m⟩
  else if k = a.mate then ⟨b.mate,t⟩
  else if k = b.mate then ⟨a.mate,!t⟩
  else read L k

def cut (L : Ledger) (i j : Nat) (m : Bool) : Ledger :=
  patch L (cutSlot L i j m) i j (read L i).mate (read L j).mate

@[simp] theorem cross_size (L : Ledger) (r : Bool) (i : Nat) :
    (cross L r i).size = L.size := patch_size ..

@[simp] theorem cut_size (L : Ledger) (i j : Nat) (m : Bool) :
    (cut L i j m).size = L.size := patch_size ..

theorem cut_read {L : Ledger} {i j k : Nat} {m : Bool} (hk : k < L.size) :
    read (cut L i j m) k = cutSlot L i j m k := by
  apply patch_read hk
  intro hi hj ha hb
  simp [cutSlot, hi,hj,ha,hb]

variable {A : Type u} [Lean.Grind.CommRing A] (w : Root A)

/-- A signed matching verified against a wave function. -/
structure Realises (L : Ledger) (v : Wave A) : Prop where
  live : Live v
  bound : ∀ i, i < L.size → (read L i).mate < L.size
  different : ∀ i, i < L.size → i ≠ (read L i).mate
  reverse : ∀ i, i < L.size → read L (read L i).mate = ⟨i, !(read L i).neg⟩
  eigen : ∀ i, i < L.size → Eigen w i (read L i).mate (read L i).neg v

open Classical in
noncomputable def ket (b : Bits) : Wave A := fun t => if t = b then 1 else 0

theorem initial_realises (hne : (1 : A) ≠ 0) (xs : Array Bool) :
    Realises w (initial xs) (ket (initialBits xs)) := by
  have pair (j : Nat) : Eigen w (2*j) (2*j+1) (initialBits xs j) (ket (initialBits xs)) := by
    unfold Eigen
    funext b
    rw [probe_even]
    by_cases h : b = initialBits xs
    · subst b; rfl
    simp [scale, ket, h]
    grind
  have halves : ∀ k, k < (initial xs).size →
      ∃ j, j < xs.size ∧ (k = 2*j ∨ k = 2*j+1) := by
    simp only [initial_size]
    exact fun k hk => ⟨k/2, by omega⟩
  constructor
  · exact ⟨initialBits xs, by simpa [ket] using hne⟩
  · intro k hk
    obtain ⟨j,h,rfl|rfl⟩ := halves k hk <;>
      simp only [initial_even h, initial_odd h, initial_size] <;> omega
  · intro k hk
    obtain ⟨j,h,rfl|rfl⟩ := halves k hk <;>
      simp only [initial_even h, initial_odd h] <;> omega
  · intro k hk
    obtain ⟨j,h,rfl|rfl⟩ := halves k hk <;> simp [initial_even h, initial_odd h]
  · intro k hk
    obtain ⟨j,h,rfl|rfl⟩ := halves k hk
    · rw [initial_even h]; exact pair j
    · rw [initial_odd h]; exact Eigen.reverse w (pair j) (Nat.ne_of_lt (Nat.lt_succ_self _))

section Rules
variable {L : Ledger} {v : Wave A} {i j k : Nat}

theorem back (h : Realises w L v) (hk : k < L.size) (he : (read L k).mate = j) :
    (read L j).mate = k := by rw [← he, h.reverse k hk]

theorem injective (h : Realises w L v) (hi : i < L.size) (hj : j < L.size)
    (he : (read L i).mate = (read L j).mate) : i = j := by
  have h1 := h.reverse i hi
  rw [he, h.reverse j hj] at h1
  exact (congrArg Slot.mate h1).symm

theorem swap_bound (hi : i+1 < L.size) (hk : k < L.size) : swap i k < L.size := by
  unfold swap; grind

theorem cross_read (h : Realises w L v) (_hi : i+1 < L.size) (hk : k < L.size) (r : Bool) :
    read (cross L r i) k = moveSlot L r i k := by
  apply patch_read hk
  intro a b c d
  have e : (read L k).mate ≠ i := fun t => c (back w h hk t).symm
  have f : (read L k).mate ≠ i+1 := fun t => d (back w h hk t).symm
  simp [moveSlot, negative, swap, a,b,e,f]

theorem cross_realises (h : Realises w L v) (hi : i+1 < L.size) (r : Bool) :
    Realises w (cross L r i) (rotate w r i v) := by
  have slot (k) (hk : k < L.size) :
      read (cross L r i) (swap i k) =
        ⟨swap i (read L k).mate, (read L k).neg ^^ negative r i k ^^ negative r i (read L k).mate⟩ := by
    rw [cross_read w h hi (swap_bound hi hk)]
    simp [moveSlot, swap_swap]
  constructor
  · exact rotate_live w h.live r i
  · intro k hk
    rw [cross_size] at hk ⊢
    rw [← swap_swap i k, slot _ (swap_bound hi hk)]
    exact swap_bound hi (h.bound _ (swap_bound hi hk))
  · intro k hk
    rw [cross_size] at hk
    rw [← swap_swap i k, slot _ (swap_bound hi hk)]
    intro he
    have := congrArg (swap i) he
    simp only [swap_swap] at this
    exact h.different _ (swap_bound hi hk) this
  · intro k hk
    rw [cross_size] at hk
    have ha := swap_bound hi hk
    rw [← swap_swap i k, slot _ ha]
    dsimp only
    rw [slot _ (h.bound _ ha), h.reverse _ ha]
    simp [Bool.xor_comm]
  · intro k hk
    rw [cross_size] at hk
    rw [← swap_swap i k, slot _ (swap_bound hi hk)]
    exact Eigen.move w (h.eigen _ (swap_bound hi hk)) r i

private def atSlot (M : Ledger) (t : Wave A) (a : Nat) : Prop :=
  let z := read M a
  z.mate < M.size ∧ a ≠ z.mate ∧ read M z.mate = ⟨a,!z.neg⟩ ∧ Eigen w a z.mate z.neg t

private theorem both {M : Ledger} {t : Wave A} {a b : Nat} {s : Bool}
    (ha : a < M.size) (hb : b < M.size) (ab : a ≠ b) (e : Eigen w a b s t)
    (fa : read M a = ⟨b,s⟩) (fb : read M b = ⟨a,!s⟩) :
    atSlot w M t a ∧ atSlot w M t b := by
  simp only [atSlot, fa, fb, Bool.not_not]
  exact ⟨⟨hb,ab,trivial,e⟩, ⟨ha,ab.symm,trivial,Eigen.reverse w e ab⟩⟩

theorem cut_realises (h : Realises w L v) (hi : i < L.size) (hj : j < L.size)
    (ij : i ≠ j) (fresh : (read L i).mate ≠ j) (m : Bool) :
    Realises w (cut L i j m) (post w i j m v) := by
  let a := (read L i).mate
  let b := (read L j).mate
  let M := cut L i j m
  let t := post w i j m v
  have ha : a < L.size := h.bound i hi
  have hb : b < L.size := h.bound j hj
  have ai : a ≠ i := (h.different i hi).symm
  have aj : a ≠ j := fresh
  have bj : b ≠ j := (h.different j hj).symm
  have bi : b ≠ i := fun e => fresh (back w h hj e)
  have ab : a ≠ b := fun e => ij (injective w h hi hj e)
  have hm : M.size = L.size := cut_size ..
  have fst : atSlot w M t i ∧ atSlot w M t j := by
    refine both w (hm.symm ▸ hi) (hm.symm ▸ hj) ij (post_eigen w ij m v) ?_ ?_
    · rw [cut_read hi]; simp [cutSlot]
    · rw [cut_read hj]; simp [cutSlot, ij.symm]
  have snd : atSlot w M t a ∧ atSlot w M t b := by
    refine both w (hm.symm ▸ ha) (hm.symm ▸ hb) ab
      (repair w ij ai aj bi bj (h.eigen i hi) (h.eigen j hj) m) ?_ ?_
    · rw [cut_read ha]; simp [cutSlot, ai, aj, show (read L i).mate = a from rfl, b]
    · rw [cut_read hb]
      change cutSlot L i j m b = _
      simp [cutSlot, bi, bj, show b ≠ (read L i).mate from ab.symm,
        show (read L j).mate = b from rfl, a]
  have all (k) (hk : k < M.size) : atSlot w M t k := by
    by_cases ki : k = i
    · exact ki.symm ▸ fst.1
    by_cases kj : k = j
    · exact kj.symm ▸ fst.2
    by_cases ka : k = a
    · exact ka.symm ▸ snd.1
    by_cases kb : k = b
    · exact kb.symm ▸ snd.2
    rw [hm] at hk
    have xi : (read L k).mate ≠ i := fun e => ka (back w h hk e).symm
    have xj : (read L k).mate ≠ j := fun e => kb (back w h hk e).symm
    have xa : (read L k).mate ≠ a := fun e => ki (injective w h hk hi e)
    have xb : (read L k).mate ≠ b := fun e => kj (injective w h hk hj e)
    have keep (l) (hl : l < L.size) (li : l ≠ i) (lj : l ≠ j) (la : l ≠ a) (lb : l ≠ b) :
        read M l = read L l := by
      rw [cut_read hl]
      unfold a at la
      unfold b at lb
      simp [cutSlot, li,lj,la,lb]
    simp only [atSlot, keep k hk ki kj ka kb, keep _ (h.bound k hk) xi xj xa xb, hm]
    exact ⟨h.bound k hk, h.different k hk, h.reverse k hk,
      unchanged w ki kj xi xj (h.eigen k hk) m⟩
  exact ⟨post_live w ij ai.symm aj (h.eigen i hi) h.live m,
    fun k hk => (all k hk).1, fun k hk => (all k hk).2.1, fun k hk => (all k hk).2.2.1,
    fun k hk => (all k hk).2.2.2⟩

end Rules
end Canon.Defect
