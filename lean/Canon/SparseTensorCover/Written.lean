import Canon.SparseTensorCover.Verify

namespace Canon.Sparse.TensorCover
open Embedding

variable {n m : Nat} {g : Coverage.Graph} {w : CosetBound.Words n m}
  {gs : List (SignedPerm n m)} {q : Bundle n m}

/-- A sign is attainable precisely when the signed coset contains it. -/
theorem Verified.signs (v : Verified g w gs q) (b : Bool) :
    (∃ a, Schreier.Generated (group n m) gs a ∧
      (validWordAction n m).act w a = q.word ∧ a.negative = b) ↔
      (Coset.resultSign SignedPerm.negative q.transport q.fixers).allows b = true := by
  by_cases hn : q.fixers.any SignedPerm.negative = true
  · obtain ⟨k, hk, odd⟩ := (Coset.any_negative_iff negative_mul).mp hn
    refine iff_of_true ?_ (by simp [Coset.resultSign, hn, Sign.allows])
    by_cases hit : q.transport.negative = b
    · exact ⟨_, v.permitted, v.hit, hit⟩
    have h := (v.transports _).mpr ⟨k, hk, rfl⟩
    refine ⟨_, h.1, h.2, ?_⟩
    rw [negative_mul, odd]
    cases e : q.transport.negative <;> cases b <;> simp_all
  · have sign : (Coset.resultSign SignedPerm.negative q.transport q.fixers).allows b = true ↔
        q.transport.negative = b := by
      cases h : q.transport.negative <;> cases b <;> simp [Coset.resultSign, hn, h, Sign.allows]
    rw [sign]
    constructor
    · rintro ⟨a, ha, reaches, rfl⟩
      obtain ⟨k, hk, rfl⟩ := (v.transports _).mp ⟨ha, reaches⟩
      have even : k.negative = false := Bool.eq_false_iff.mpr fun odd =>
        hn ((Coset.any_negative_iff negative_mul).mpr ⟨k, hk, odd⟩)
      rw [negative_mul, even, Bool.false_xor]
    · exact fun hit => ⟨_, v.permitted, v.hit, hit⟩

abbrev Proof (x : Tensor.Term) := Bundle x.frame.n x.frame.m

def check (x : Tensor.Term) (q : Proof x) : Bool :=
  Tensor.validate x &&
  if h : validInput x.action.n x.action.m x.action.input x.action.generators then
    let hp := validInput_iff.mp h
    verify (shape x.frame) (CosetCheck.input hp) (encodeAll hp.2) q &&
    decide (q.word.val = read x.frame q.cover.representative) &&
    decide (q.sign = (Coset.resultSign SignedPerm.negative q.transport q.fixers).twistBy x.parity)
  else false

structure Solution (x : Tensor.Term) (q : Proof x) : Prop where
  valid : Tensor.Valid x
  action : x.action.Valid
  verified : Verified (shape x.frame) (CosetCheck.input action) (encodeAll action.2) q
  word : q.word.val = read x.frame q.cover.representative
  sign : q.sign = (Coset.resultSign SignedPerm.negative q.transport q.fixers).twistBy x.parity

variable {x y : Tensor.Term} {c : Proof x} {d : Proof y}

theorem sound (ok : check x c) : Solution x c := by
  obtain ⟨typed, checked⟩ := Bool.and_eq_true_iff.mp ok
  split at checked
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    exact ⟨Tensor.validate_iff.mp typed, validInput_iff.mp h, verify_sound checked.1.1,
      checked.1.2, checked.2⟩
  · contradiction

private theorem path {p : Problem} (hp : p.Valid) (t : CosetBound.Words p.n p.m) (b : Bool) :
    Reach p.steps p.root (t.val,b) ↔
      ∃ a, CosetCheck.allowed hp a ∧ (validWordAction p.n p.m).act (CosetCheck.input hp) a = t ∧
        a.negative = b := by
  rw [signed_orbit_iff hp]
  apply exists_congr
  intro a
  have act : (decode a).step p.root =
      (((validWordAction p.n p.m).act (CosetCheck.input hp) a).val, a.negative) := by
    rw [decode_step a (s := p.root) hp.1]
    exact Prod.ext rfl (Bool.false_xor _)
  rw [act, Prod.mk.injEq, ← Subtype.ext_iff]
  rfl

theorem Solution.zero (v : Solution x c) :
    c.sign = .zero ↔ ∃ a, Fix (encodeAll v.action.2) (CosetCheck.input v.action) a ∧
      a.negative = true := by
  rw [← v.verified.stabiliser, ← Coset.any_negative_iff negative_mul, v.sign]
  unfold Coset.resultSign
  split
  · rename_i h
    exact iff_of_true (by cases x.parity <;> rfl) h
  · rename_i h
    exact iff_of_false (by cases x.parity <;> cases c.transport.negative <;> decide) h

theorem Solution.cancel_iff (v : Solution x c) :
    c.sign = .zero ↔ Tensor.Written x.ctx x.factors x.factors true := by
  rw [v.zero, Tensor.written_iff v.valid v.valid rfl, Tensor.Transport, and_iff_right rfl,
    Tensor.reaches_iff v.action]
  have eq : twist x.parity (twist true x.start) = ((CosetCheck.input v.action).val,true) := by
    change (x.word, x.parity ^^ true ^^ x.parity) = (x.word, true)
    cases x.parity <;> rfl
  rw [eq, path v.action]
  exact exists_congr fun _ => and_assoc

theorem Solution.reaches (v : Solution x c) (b : Bool) :
    x.reaches (c.word.val,b) ↔ c.sign.allows b = true := by
  rw [Tensor.reaches_iff v.action, twist, path v.action c.word, v.sign]
  refine (v.verified.signs (b ^^ x.parity)).trans ?_
  exact (show ∀ s : Sign, s.allows (b ^^ x.parity) = true ↔ (s.twistBy x.parity).allows b = true
    from fun s => by cases s <;> cases b <;> cases x.parity <;> rfl) _

def product (x : Tensor.Term) (c : Proof x) :=
  Tensor.splitWord x.ctx x.frame.kinds c.word.val

theorem Solution.product (v : Solution x c) :
    Tensor.Valid ⟨x.ctx, TensorCover.product x c⟩ ∧
    (TensorCover.product x c).map Tensor.Factor.kind = x.frame.kinds ∧
    Tensor.flat (TensorCover.product x c) = c.word.val ∧
    ∀ b, Tensor.Written x.ctx x.factors (TensorCover.product x c) b ↔ c.sign.allows b = true := by
  have lift (b : Bool) (hb : c.sign.allows b = true) :
      Tensor.Written x.ctx x.factors (TensorCover.product x c) b ∧
      (TensorCover.product x c).map Tensor.Factor.kind = x.frame.kinds ∧
      Tensor.flat (TensorCover.product x c) = c.word.val := by
    obtain ⟨ys, written, kinds, word⟩ := Tensor.written_of_reach v.valid ((v.reaches b).mpr hb)
    change Tensor.flat ys = c.word.val at word
    have same : TensorCover.product x c = ys := by
      rw [TensorCover.product, ← kinds, ← word, Tensor.split_flat (written.valid v.valid).factors]
    rw [same]
    exact ⟨written, kinds, word⟩
  obtain ⟨written, kinds, word⟩ := lift (decide (c.sign = .negative)) (by cases c.sign <;> rfl)
  refine ⟨written.valid v.valid, kinds, word, fun b => ⟨fun h => ?_, fun hb => (lift b hb).1⟩⟩
  have norm := Tensor.normalized (Tensor.kind_sorted kinds (Tensor.layout_sorted _ _))
  have p := (h.transport v.valid).2
  change x.reaches (Tensor.flat (Tensor.layout x.ctx (TensorCover.product x c)),
    Tensor.orientation x.ctx (TensorCover.product x c) ^^ b) at p
  rw [norm.1, norm.2, word, Bool.false_xor] at p
  exact (v.reaches b).mp p

private def problem (f : Tensor.Frame) (u : Word) : Problem :=
  ⟨f.n, f.m, u, f.generators⟩

private theorem compare {f l : Tensor.Frame} {u z : Word}
    {a : Bundle f.n f.m} {b : Bundle l.n l.m}
    {hu : (problem f u).Valid} {hz : (problem l z).Valid}
    (v : Verified (shape f) (CosetCheck.input hu) (encodeAll hu.2) a)
    (w : Verified (shape l) (CosetCheck.input hz) (encodeAll hz.2) b)
    (r : a.word.val = read f a.cover.representative)
    (s : b.word.val = read l b.cover.representative) (same : l = f) :
    (∃ e, Reach (problem f u).steps (problem f u).root (z,e)) ↔ a.word.val = b.word.val := by
  subst l
  have move := unsigned_orbit_iff hu (CosetCheck.input (p := problem f z) hz)
  refine move.trans ⟨?_, ?_⟩
  · rintro ⟨k, hk, hit⟩
    have iso := incidence_map v.closed (preserve v.closed v.good hk) (CosetCheck.input hu)
    erw [hit] at iso
    rw [r, s, (v.covered.canonical w.covered).mp ⟨_, iso⟩]
  · intro eq
    have path : (validWordAction f.n f.m).act (CosetCheck.input hu) a.transport =
        (validWordAction f.n f.m).act (CosetCheck.input hz) b.transport :=
      v.hit.trans ((Subtype.ext eq).trans w.hit.symm)
    exact ⟨_, .mul v.permitted (.inv w.permitted), Composition.relative_transport.mp path⟩

/-- Literal equality of the frame and covered word detects unsigned
written equivalence, including when both signs occur. -/
theorem Solution.canonical (v : Solution x c) (u : Solution y d) (ctx : y.ctx = x.ctx) :
    (∃ b, Tensor.Written x.ctx x.factors y.factors b) ↔
      y.frame = x.frame ∧ c.word.val = d.word.val := by
  have common (same : y.frame = x.frame) :
      (∃ e, Reach x.action.steps x.action.root (y.word,e)) ↔ c.word.val = d.word.val :=
    compare (f := x.frame) (l := y.frame) (u := x.word) (z := y.word)
      (hu := v.action) (hz := u.action) v.verified u.verified v.word u.word same
  constructor
  · rintro ⟨b, h⟩
    obtain ⟨same, p⟩ := (Tensor.written_iff v.valid u.valid ctx b).mp h
    exact ⟨same, (common same).mp ⟨_, (Tensor.reaches_iff v.action).mp p⟩⟩
  · rintro ⟨same, eq⟩
    obtain ⟨e, path⟩ := (common same).mpr eq
    refine ⟨y.parity ^^ e ^^ x.parity, (Tensor.written_iff v.valid u.valid ctx _).mpr
      ⟨same, (Tensor.reaches_iff v.action).mpr ?_⟩⟩
    change Reach _ _ (y.word, y.parity ^^ (y.parity ^^ e ^^ x.parity) ^^ x.parity)
    simpa [Bool.xor_assoc] using path

end Canon.Sparse.TensorCover
