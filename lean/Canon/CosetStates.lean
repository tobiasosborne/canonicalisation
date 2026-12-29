import Canon.CompactCoset

/-!
# Relating the signed and unsigned state counts

An orbit certificate counts signed states. The coset certificate counts
group elements and the unsigned stabiliser. These numbers recover the
first count even when the action has a kernel.
-/

namespace Canon.CosetCheck

open Chain Embedding

variable {p : Problem} {c : Claim p.n p.m} {a : Counts}

/-- One bit per image, or two if an odd word fixer exists. -/
def Counts.signed (a : Counts) (s : Sign) : Nat :=
  if s = .zero then a.orbit * 2 else a.orbit

theorem Verified.unsigned_words (v : Verified p c a) :
    HasOrder (fun y => ∃ b, Reach p.steps p.root (y, b)) a.orbit := by
  obtain ⟨ys, distinct, mem, size⟩ := v.orbit
  refine ⟨ys.map Subtype.val, List.pairwise_map.mpr ?_, ?_, by rw [List.length_map, size]⟩
  · exact distinct.imp (fun ne eq => ne (Subtype.ext eq))
  · intro y
    constructor
    · intro hy
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
      exact (unsigned_orbit_iff v.valid w).mpr ((mem w).mp hw)
    · rintro ⟨b, hb⟩
      let w : CosetBound.Words p.n p.m := ⟨y, v.valid.reachable hb⟩
      exact List.mem_map.mpr ⟨w, (mem w).mpr ((unsigned_orbit_iff v.valid w).mp ⟨b, hb⟩), rfl⟩

/-- Either both signs occur at every reached word or every such word has
a unique sign. This is a statement about *all* images, not just the least. -/
theorem Verified.both_iff (v : Verified p c a) {y : Word}
    (hy : ∃ b, Reach p.steps p.root (y, b)) :
    (∀ b, Reach p.steps p.root (y, b)) ↔ c.sign = .zero := by
  obtain ⟨proof, accepted⟩ := verify_exists p v.valid
  have w := verify_iff.mp accepted
  rw [(v.agree w).2, w.zero_iff]
  constructor
  · intro h
    exact (h true).chain (Reach.twisted true (w.returnPath (h false)))
  · intro loop b
    obtain ⟨d, hd⟩ := hy
    by_cases same : d = b
    · exact same ▸ hd
    · have flipped := loop.chain (Reach.twisted true hd)
      cases d <;> cases b <;> first | exact flipped | exact absurd rfl same

theorem Verified.signed_order (v : Verified p c a) :
    HasOrder (Reach p.steps p.root) (a.signed c.sign) := by
  obtain ⟨xs, nd, mem, len⟩ := v.unsigned_words
  unfold Counts.signed
  split
  · rename_i zero
    let bits (x : Word) : List State := [(x,false), (x,true)]
    refine ⟨xs.flatMap bits, List.pairwise_flatMap.mpr ?_, ?_, ?_⟩
    · refine ⟨by simp [bits], nd.imp ?_⟩
      intro x y ne u hu w hw eq
      have left : u.1 = x := by simp [bits] at hu; rcases hu with rfl | rfl <;> rfl
      have right : w.1 = y := by simp [bits] at hw; rcases hw with rfl | rfl <;> rfl
      exact ne (left.symm.trans ((congrArg Prod.fst eq).trans right))
    · rintro ⟨y,b⟩
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨x, hx, hb⟩
        have eq : y = x := by simp [bits] at hb; grind
        exact (v.both_iff ((mem y).mp (eq.symm ▸ hx))).mpr zero b
      · intro hit
        exact ⟨y, (mem y).mpr ⟨b, hit⟩, by cases b <;> simp [bits]⟩
    · simp [List.length_flatMap, bits, List.map_const', List.sum_replicate_nat, len]
  · rename_i nonzero
    classical
    let bit := fun y => decide (Reach p.steps p.root (y, true))
    have unique (y : Word) (b : Bool) (h : Reach p.steps p.root (y,b)) : bit y = b := by
      cases b with
      | true => exact decide_eq_true h
      | false =>
        apply decide_eq_false
        intro other
        exact nonzero ((v.both_iff ⟨false,h⟩).mp (fun s => by cases s <;> assumption))
    refine ⟨xs.map fun y => (y, bit y), List.pairwise_map.mpr ?_, ?_, by rw [List.length_map, len]⟩
    · exact nd.imp (fun ne eq => ne (congrArg Prod.fst eq))
    · rintro ⟨y,b⟩
      rw [List.mem_map]
      constructor
      · rintro ⟨x, hx, eq⟩
        obtain ⟨s, hit⟩ := (mem x).mp hx
        rw [← eq, unique x s hit]
        exact hit
      · intro h
        exact ⟨y, (mem y).mpr ⟨b,h⟩, Prod.ext rfl (unique y b h)⟩

theorem Verified.agree_count {d : Certificate} (v : Verified p c a) (w : Canon.Verified p d) :
    a.signed c.sign = d.edges.length + 1 := by
  obtain ⟨xs, tree, mem⟩ := w.coverage
  exact v.signed_order.unique ⟨xs, tree.nodup, mem, tree.length⟩

end Canon.CosetCheck
