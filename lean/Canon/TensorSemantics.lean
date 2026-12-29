import Canon.TensorIntervals
import Canon.TensorCheck

/-!
# Canonicalisation of written tensor products

A signed path of arbitrary written operations is equivalent to transport
through one fixed frame. Each reachable table word decodes to exactly
one well-typed normal product, including for a cancelling answer.
-/

namespace Canon.Tensor

variable {d : Context} {xs ys : List Factor} {b : Bool}

private theorem Valid.laid_out (h : Valid ⟨d,xs⟩) : Valid ⟨d,layout d xs⟩ :=
  h.permute (layout_path _ _).perm

private theorem Written.forward (h : Written d xs ys b) (v : Valid ⟨d,xs⟩) (e : Bool) :
    frameOf d (layout d ys) = frameOf d (layout d xs) ∧
    Reach (frameOf d (layout d xs)).steps
      (flat (layout d xs),orientation d xs ^^ e)
      (flat (layout d ys),orientation d ys ^^ (e ^^ b)) := by
  induction h generalizing e with
  | @localMove us vs s move =>
    have lay := move.layout_move
    refine ⟨by rw [frameOf,frameOf,lay.kinds],?_⟩
    rw [kind_orientation move.kinds,← Bool.xor_assoc]
    obtain ⟨g,mem,eq⟩ := lay.step v.laid_out (orientation d us ^^ e)
    rw [← eq]
    exact .step .refl mem
  | @sort us vs s path =>
    rw [path.layout_eq,path.parity]
    have eq : (orientation d vs ^^ s ^^ e) = (orientation d vs ^^ (e ^^ s)) := by
      rw [Bool.xor_assoc,Bool.xor_comm s]
    rw [eq]
    exact ⟨rfl,.refl⟩
  | @unsort us vs s path =>
    rw [path.layout_eq,path.parity]
    have eq : (orientation d vs ^^ s ^^ (e ^^ s)) = (orientation d vs ^^ e) := by
      cases s <;> cases e <;> simp
    rw [eq]
    exact ⟨rfl,.refl⟩
  | @names us r name =>
    have same : (us.map (Factor.rename r)).map Factor.kind = us.map Factor.kind := by
      rw [List.map_map]; rfl
    rw [layout_names,kind_orientation same,← Bool.xor_assoc]
    refine ⟨by rw [frameOf,frameOf,List.map_map]; rfl,?_⟩
    rw [← name.step v.laid_out]
    exact .step .refl (List.mem_map.mpr ⟨r,frame_rules.mpr (.inr name),rfl⟩)
  | @trans us vs ws s t h₁ _ left right =>
    obtain ⟨a,p⟩ := left v e
    obtain ⟨c,q⟩ := right (h₁.valid v) (e ^^ s)
    rw [a,Bool.xor_assoc] at q
    exact ⟨c.trans a,p.chain q⟩

theorem Written.transport (h : Written d xs ys b) (v : Valid ⟨d,xs⟩) :
    Transport ⟨d,xs⟩ ⟨d,ys⟩ b := by
  have f := h.forward v false
  simp only [Bool.xor_false,Bool.false_xor] at f
  exact f

theorem flat_injective (hx : ∀ f ∈ xs, f.Valid d) (hy : ∀ f ∈ ys, f.Valid d)
    (same : ys.map Factor.kind = xs.map Factor.kind) (eq : flat ys = flat xs) : ys = xs := by
  induction xs generalizing ys with
  | nil => simpa using same
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      obtain ⟨kx,ks⟩ := List.cons.inj same
      obtain ⟨vx,tx⟩ := List.forall_mem_cons.mp hx
      obtain ⟨vy,ty⟩ := List.forall_mem_cons.mp hy
      have len : y.labels.length = x.labels.length := by rw [vy.rank,kx,vx.rank]
      obtain ⟨hd,tl⟩ := List.append_inj eq len
      have first : y = x := by cases y; cases x; simp_all
      rw [ih tx ty ks tl,first]

variable {x y : Term} {s : State}

/-- A path in the table action lifts to actual factor lists, with the
same sign, canonical order of kinds, and all typing invariants. -/
theorem written_of_reach (v : Valid x) (h : x.reaches s) :
    ∃ ys, Written x.ctx x.factors ys s.2 ∧ ys.map Factor.kind = x.frame.kinds ∧
      flat ys = s.1 := by
  induction h with
  | refl => exact ⟨x.ordered,.sort (layout_path _ _),rfl,rfl⟩
  | @step u g _ mem ih =>
    obtain ⟨ys,path,kinds,w⟩ := ih
    have same : frameOf x.ctx ys = x.frame := by rw [frameOf,kinds]; rfl
    rw [← same] at mem
    obtain ⟨zs,bit,m,eq,e⟩ := step_written (path.valid v) u.2 mem
    rw [w] at e
    change g u = _ at e
    rw [e]
    exact ⟨zs,path.trans m,eq.trans kinds,rfl⟩

theorem written_iff (v : Valid x) (w : Valid y) (ctx : y.ctx = x.ctx) (b : Bool) :
    Written x.ctx x.factors y.factors b ↔ Transport x y b := by
  obtain ⟨d,xs⟩ := x
  obtain ⟨c,ys⟩ := y
  change c = d at ctx
  subst c
  refine ⟨fun h => h.transport v,?_⟩
  rintro ⟨same,path⟩
  obtain ⟨zs,h,kinds,word⟩ := written_of_reach v path
  have ks := kinds.trans (congrArg Frame.kinds same.symm)
  have eq : zs = layout d ys := flat_injective w.laid_out.factors (h.valid v).factors ks word
  subst zs
  have p := h.trans (.unsort (layout_path d ys))
  change Written d xs ys ((orientation d ys ^^ b) ^^ orientation d ys) at p
  have bit : (orientation d ys ^^ b ^^ orientation d ys) = b := by
    cases orientation d ys <;> cases b <;> rfl
  exact bit ▸ p

variable {q : Proof x} {r : Proof y} {a c : Result}

theorem Verified.written_iff (v : Verified x q a) (w : Verified y r c)
    (ctx : y.ctx = x.ctx) (b : Bool) :
    Written x.ctx x.factors y.factors b ↔
      a.kinds = c.kinds ∧ a.image = c.image ∧ c.sign = a.sign.twistBy b :=
  (Tensor.written_iff v.typed w.typed ctx b).trans (v.transport_iff w ctx b)

theorem Verified.cancel_iff (v : Verified x q a) :
    a.sign = .zero ↔ Written x.ctx x.factors x.factors true :=
  v.zero_iff.trans (Tensor.written_iff v.typed v.typed rfl true).symm

theorem Verified.least (v : Verified x q a) (h : Written x.ctx x.factors ys b) :
    a.image ≤ flat (layout x.ctx ys) :=
  v.answer.1 _ (h.transport v.typed).2

/-- The factor list represented by an output. It is well typed, and
its labels exclude the entire hidden alphabet even at zero. -/
structure Represents (d : Context) (a : Result) (ys : List Factor) : Prop where
  valid : Valid ⟨d,ys⟩
  kinds : ys.map Factor.kind = a.kinds
  labels : flat ys = a.image

theorem Represents.unique {a : Result} (v : Represents d a xs) (w : Represents d a ys) :
    ys = xs := flat_injective v.valid.factors w.valid.factors (w.kinds.trans v.kinds.symm)
      (w.labels.trans v.labels.symm)

theorem Verified.represents (v : Verified x q a) : ∃ ys, Represents x.ctx a ys := by
  have bit : a.sign.allows (decide (a.sign = .negative)) = true := by cases a.sign <;> rfl
  obtain ⟨ys,h,k,w⟩ := written_of_reach v.typed ((v.answer.2 _).mpr bit)
  exact ⟨ys,h.valid v.typed,k.trans v.frame.symm,w⟩

theorem Verified.visible (v : Verified x q a) {j : Nat} (h : j ∈ a.image) : j < x.ctx.bound := by
  obtain ⟨ys,rep⟩ := v.represents
  rw [← rep.labels] at h
  exact rep.valid.flat_visible h

theorem Verified.signs (v : Verified x q a) (rep : Represents x.ctx a ys) (b : Bool) :
    Written x.ctx x.factors ys b ↔ a.sign.allows b = true := by
  have normalizedKinds : ys.map Factor.kind = x.ordered.map Factor.kind := rep.kinds.trans v.frame
  have norm := normalized (kind_sorted normalizedKinds v.sorted)
  constructor
  · intro h
    have path := (h.transport v.typed).2
    change x.reaches (flat (layout x.ctx ys),orientation x.ctx ys ^^ b) at path
    rw [norm.1,norm.2,rep.labels,Bool.false_xor] at path
    exact (v.answer.2 b).mp path
  · intro bit
    obtain ⟨zs,h,k,w⟩ := written_of_reach v.typed ((v.answer.2 b).mpr bit)
    have rs : Represents x.ctx a zs := ⟨h.valid v.typed,k.trans v.frame.symm,w⟩
    exact rep.unique rs ▸ h

/-- Consume one interval per occurrence, retaining every nullary factor. -/
def splitWord (d : Context) : List Nat → Word → List Factor
  | [],_ => []
  | i::is,w =>
    let n := (d.kind i).slots.length
    ⟨i,w.take n⟩ :: splitWord d is (w.drop n)

theorem split_flat (v : ∀ f ∈ xs, f.Valid d) :
    splitWord d (xs.map Factor.kind) (flat xs) = xs := by
  induction xs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp v
    rw [List.map_cons,splitWord,← head.rank]
    change Factor.mk f.kind ((f.labels ++ flat fs).take f.labels.length) ::
      splitWord d _ ((f.labels ++ flat fs).drop f.labels.length) = _
    rw [List.take_left, List.drop_left,ih tail]

def Result.product (a : Result) (d : Context) : Term :=
  ⟨d,splitWord d a.kinds a.image⟩

theorem Verified.decoded (v : Verified x q a) :
    Represents x.ctx a (a.product x.ctx).factors := by
  obtain ⟨ys,rep⟩ := v.represents
  have eq : (a.product x.ctx).factors = ys := by
    change splitWord x.ctx a.kinds a.image = ys
    rw [← rep.kinds,← rep.labels,split_flat rep.valid.factors]
  exact eq.symm ▸ rep

theorem Verified.product (v : Verified x q a) :
    Valid (a.product x.ctx) ∧ (a.product x.ctx).factors.Pairwise (before x.ctx) ∧
    ∀ b, Written x.ctx x.factors (a.product x.ctx).factors b ↔ a.sign.allows b = true :=
  ⟨v.decoded.valid,kind_sorted (v.decoded.kinds.trans v.frame) v.sorted,v.signs v.decoded⟩

end Canon.Tensor
