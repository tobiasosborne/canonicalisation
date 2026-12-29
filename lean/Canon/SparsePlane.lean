import Std

/-!
# Reconstructing an elation from the image of one point

The proof needs only unique joins and meets. It works in any projective
plane, without a coordinate field, a general-position oracle or a list
of known automorphisms.
-/

namespace Canon.Sparse

structure Plane (P L : Type) where
  onLine : P → L → Bool
  join : P → P → L
  meet : L → L → P
  joins : ∀ {x y}, x ≠ y → ∀ l, join x y = l ↔ onLine x l ∧ onLine y l
  meets : ∀ {l k}, l ≠ k → ∀ x, meet l k = x ↔ onLine x l ∧ onLine x k

namespace Plane
variable {P L : Type} (g : Plane P L)

/-- A point map fixing the axis and preserving each ray through the centre,
including the identity. The last field expresses preservation of lines. -/
structure Elation (c : P) (axis : L) (f : P → P) : Prop where
  injective : ∀ {x y}, f x = f y → x = y
  fixes : ∀ {x}, g.onLine x axis → f x = x
  rays : ∀ {x}, c ≠ x → g.onLine (f x) (g.join c x)
  lines : ∀ {x y z}, x ≠ y → g.onLine z (g.join x y) →
    g.onLine (f z) (g.join (f x) (f y))

def project (c : P) (axis : L) (a d x : P) :=
  g.meet (g.join c x) (g.join d (g.meet axis (g.join a x)))

/-- The two probes must lie on distinct rays off the axis. -/
structure Frame (c : P) (axis : L) (a b : P) : Prop where
  centre : g.onLine c axis
  first : ¬g.onLine a axis
  second : ¬g.onLine b axis
  separate : ¬g.onLine b (g.join c a)

def extend (c : P) (axis : L) (a b d x : P) : P :=
  if g.onLine x axis then x
  else if g.onLine x (g.join c a) then
    g.project c axis b (g.project c axis a d b) x
  else g.project c axis a d x

variable {g} {c a b x : P} {axis : L} {f : P → P}

private theorem joined (g : Plane P L) (ne : a ≠ b) :
    g.onLine a (g.join a b) ∧ g.onLine b (g.join a b) := (g.joins ne _).mp rfl

private theorem Frame.ca (w : g.Frame c axis a b) : c ≠ a :=
  fun e => w.first (e ▸ w.centre)

private theorem Frame.cb (w : g.Frame c axis a b) : c ≠ b :=
  fun e => w.second (e ▸ w.centre)

theorem Elation.project (h : g.Elation c axis f) (w : g.Frame c axis a b) :
    g.project c axis a (f a) b = f b := by
  let t := g.meet axis (g.join a b)
  have ab : a ≠ b := fun e => w.separate (e ▸ (g.joined w.ca).2)
  have la : axis ≠ g.join a b := fun e => w.first (e.symm ▸ (g.joined ab).1)
  have fix : g.onLine t axis ∧ g.onLine t (g.join a b) := (g.meets la _).mp rfl
  have at' : a ≠ t := fun e => w.first (e.symm ▸ fix.1)
  have cb : g.join c b ≠ g.join c a := fun e =>
    w.separate (e ▸ (g.joined w.cb).2)
  have separate : ¬g.onLine (f a) (g.join c b) := by
    intro hit
    have ne : c ≠ f a := fun e => w.ca (h.injective ((h.fixes w.centre).trans e))
    exact cb (((g.joins ne _).mpr ⟨(g.joined w.cb).1,hit⟩).symm.trans
      ((g.joins ne _).mpr ⟨(g.joined w.ca).1,h.rays w.ca⟩))
  have distinct : f a ≠ t := fun e =>
    at' (h.injective (e.trans (h.fixes fix.1).symm))
  have rays : g.join c b ≠ g.join (f a) t := fun e =>
    separate (e.symm ▸ (g.joined distinct).1)
  apply (g.meets rays _).mpr
  refine ⟨h.rays w.cb,?_⟩
  have eq := (g.joins at' _).mpr ⟨(g.joined ab).1,fix.2⟩
  have hit := h.lines at' (z := b) (eq.symm ▸ (g.joined ab).2)
  rwa [h.fixes fix.1] at hit

theorem Elation.reconstruct (h : g.Elation c axis f) (w : g.Frame c axis a b) :
    g.extend c axis a b (f a) = f := by
  funext x
  rw [extend]
  split
  · rename_i hit
    exact (h.fixes hit).symm
  · rename_i off
    split
    · rename_i hit
      have separate : ¬g.onLine x (g.join c b) := by
        intro onB
        have cx : c ≠ x := fun e => off (e ▸ w.centre)
        have eq := ((g.joins cx _).mpr ⟨(g.joined w.cb).1,onB⟩).symm.trans
          ((g.joins cx _).mpr ⟨(g.joined w.ca).1,hit⟩)
        exact w.separate (eq ▸ (g.joined w.cb).2)
      rw [h.project w]
      exact h.project ⟨w.centre,w.second,off,separate⟩
    · rename_i separate
      exact h.project ⟨w.centre,w.first,off,separate⟩

theorem Elation.determined {k : P → P} (h : g.Elation c axis f)
    (u : g.Elation c axis k) (w : g.Frame c axis a b) (eq : f a = k a) :
    f = k := by
  exact (h.reconstruct w).symm.trans (eq.symm ▸ u.reconstruct w)

/-- Trying the other points on the first ray covers every nonidentity
elation exactly once. Validate the candidate map after extension. -/
theorem Elation.candidate (h : g.Elation c axis f) (w : g.Frame c axis a b)
    (nontrivial : f ≠ id) :
    g.onLine (f a) (g.join c a) ∧ f a ≠ c ∧ f a ≠ a ∧ g.extend c axis a b (f a) = f := by
  have unit : g.Elation c axis id := ⟨fun e => e,fun _ => rfl,
    fun ne => (g.joined ne).2,fun _ hit => hit⟩
  exact ⟨h.rays w.ca,
    fun e => w.ca (h.injective ((h.fixes w.centre).trans e.symm)),
    fun e => nontrivial (h.determined unit w e), h.reconstruct w⟩

/-- The quick test performed before constructing the whole permutation. -/
theorem Elation.sample {y : P} (h : g.Elation c axis f)
    (off : ¬g.onLine x axis) (ne : x ≠ y) :
    g.meet axis (g.join x y) = g.meet axis (g.join (f x) (f y)) := by
  have source : axis ≠ g.join x y := fun e => off (e.symm ▸ (g.joined ne).1)
  have different : f x ≠ f y := fun e => ne (h.injective e)
  have target : axis ≠ g.join (f x) (f y) := by
    intro e
    have onAxis : g.onLine (f x) axis := e.symm ▸ (g.joined different).1
    exact off (h.injective (h.fixes onAxis) ▸ onAxis)
  have incident := (g.meets source _).mp rfl
  have image := h.lines ne incident.2
  rw [h.fixes incident.1] at image
  exact ((g.meets target _).mpr ⟨incident.1,image⟩).symm

variable {d : P}

private theorem Frame.reverse (w : g.Frame c axis a b) : g.Frame c axis b a := by
  refine ⟨w.centre,w.second,w.first,?_⟩
  intro hit
  have eq := (g.joins w.ca _).mpr ⟨(g.joined w.cb).1,hit⟩
  exact w.separate (eq.symm ▸ (g.joined w.cb).2)

private theorem off_ray (centre : g.onLine c axis) (off : ¬g.onLine a axis)
    (ray : g.onLine d (g.join c a)) (ne : d ≠ c) : ¬g.onLine d axis := by
  have ca : c ≠ a := fun e => off (e ▸ centre)
  intro hit
  have eq := ((g.joins (Ne.symm ne) _).mpr ⟨(g.joined ca).1,ray⟩).symm.trans
    ((g.joins (Ne.symm ne) _).mpr ⟨centre,hit⟩)
  exact off (eq ▸ (g.joined ca).2)

/-- Even before testing collinearity, every projection is defined, lands
on its ray away from the centre, and can be reversed there. -/
private theorem projection (w : g.Frame c axis a b)
    (ray : g.onLine d (g.join c a)) (ne : d ≠ c) :
    let e := g.project c axis a d b
    g.onLine e (g.join c b) ∧ e ≠ c ∧ g.project c axis b e a = d := by
  let t := g.meet axis (g.join a b)
  let e := g.project c axis a d b
  have ab : a ≠ b := fun eq => w.separate (eq ▸ (g.joined w.ca).2)
  have la : axis ≠ g.join a b := fun eq => w.first (eq.symm ▸ (g.joined ab).1)
  have fix : g.onLine t axis ∧ g.onLine t (g.join a b) := (g.meets la _).mp rfl
  have tc : t ≠ c := by
    intro eq
    have line := (g.joins w.ca _).mpr ⟨eq ▸ fix.2,(g.joined ab).1⟩
    exact w.separate (line.symm ▸ (g.joined ab).2)
  have off := off_ray w.centre w.first ray ne
  have dt : d ≠ t := fun eq => off (eq.symm ▸ fix.1)
  have apart : g.join c b ≠ g.join d t := by
    intro eq
    have line := (g.joins (Ne.symm ne) _).mpr
      ⟨(g.joined w.cb).1,eq.symm ▸ (g.joined dt).1⟩
    have line' := (g.joins (Ne.symm ne) _).mpr ⟨(g.joined w.ca).1,ray⟩
    exact w.separate ((line.symm.trans line') ▸ (g.joined w.cb).2)
  have loc : g.onLine e (g.join c b) ∧ g.onLine e (g.join d t) := (g.meets apart _).mp rfl
  have apart' : g.join c a ≠ g.join d t := by
    intro eq
    have hit := off_ray w.centre w.first (d := t) (eq.symm ▸ (g.joined dt).2) tc
    exact hit fix.1
  have ec : e ≠ c := by
    intro eq
    have line := (g.joins (Ne.symm ne) _).mpr ⟨eq ▸ loc.2,(g.joined dt).1⟩
    have line' := (g.joins (Ne.symm ne) _).mpr ⟨(g.joined w.ca).1,ray⟩
    exact apart' (line'.symm.trans line)
  refine ⟨loc.1,ec,?_⟩
  have et : e ≠ t := fun eq => off_ray w.centre w.second loc.1 ec (eq.symm ▸ fix.1)
  have ba := (g.joins (Ne.symm ab) _).mpr ⟨(g.joined ab).2,(g.joined ab).1⟩
  change g.meet (g.join c a) (g.join e (g.meet axis (g.join b a))) = d
  rw [ba,show g.join e t = g.join d t from (g.joins et _).mpr ⟨loc.2,(g.joined dt).2⟩]
  exact (g.meets apart' _).mpr ⟨ray,(g.joined dt).1⟩

private theorem extended (w : g.Frame c axis a b)
    (ray : g.onLine d (g.join c a)) (ne : d ≠ c) :
    let p := g.extend c axis a b d
    p a = d ∧ (∀ {x}, g.onLine x axis → p x = x) ∧
      ∀ {x}, c ≠ x → g.onLine (p x) (g.join c x) := by
  refine ⟨?_,?_,?_⟩
  · simpa only [extend, ite_eq_right w.first, ite_eq_left (g.joined w.ca).2]
      using (projection w ray ne).2.2
  · intro x hit
    simp [extend,hit]
  · intro x cx
    rw [extend]
    split
    · exact (g.joined cx).2
    · rename_i off
      split
      · rename_i hit
        have separate : ¬g.onLine x (g.join c b) := by
          intro onB
          have eq := ((g.joins cx _).mpr ⟨(g.joined w.cb).1,onB⟩).symm.trans
            ((g.joins cx _).mpr ⟨(g.joined w.ca).1,hit⟩)
          exact w.separate (eq ▸ (g.joined w.cb).2)
        have first := projection w ray ne
        exact (projection ⟨w.centre,w.second,off,separate⟩ first.1 first.2.1).1
      · rename_i separate
        exact (projection ⟨w.centre,w.first,off,separate⟩ ray ne).1

/-- Full checks on a candidate. The sampled pairs may be arbitrary
provided they are distinct and the first point is off the axis. -/
def Passes (g : Plane P L) (c : P) (axis : L) (a b d : P) (sample : P → P → Prop) :=
  let p := g.extend c axis a b d
  g.onLine d (g.join c a) ∧ d ≠ c ∧ d ≠ a ∧
  (∀ x y, sample x y → g.meet axis (g.join x y) = g.meet axis (g.join (p x) (p y))) ∧
  (∀ x y, p x = p y → x = y) ∧ (∀ l, ∃ k, ∀ x, g.onLine x l → g.onLine (p x) k)

variable {sample : P → P → Prop}

theorem passes_iff (w : g.Frame c axis a b)
    (rich : ∀ l, ∃ x y, x ≠ y ∧ g.onLine x l ∧ g.onLine y l)
    (valid : ∀ x y, sample x y → ¬g.onLine x axis ∧ x ≠ y) :
    g.Passes c axis a b d sample ↔
      ∃ f, g.Elation c axis f ∧ f ≠ id ∧ f a = d := by
  constructor
  · rintro ⟨ray,ne,da,_,inj,pres⟩
    obtain ⟨image,fix,rays⟩ := extended w ray ne
    refine ⟨_,⟨fun h => inj _ _ h,fix,rays,?_⟩,fun eq => da (image.symm.trans (congrFun eq a)),image⟩
    intro x y z xy hit
    obtain ⟨k,line⟩ := pres (g.join x y)
    have different := fun h => xy (inj _ _ h)
    have eq := (g.joins different _).mpr
      ⟨line x (g.joined xy).1,line y (g.joined xy).2⟩
    exact eq.symm ▸ line z hit
  · rintro ⟨f,h,nontrivial,rfl⟩
    obtain ⟨ray,ne,da,ext⟩ := h.candidate w nontrivial
    rw [Passes,ext]
    refine ⟨ray,ne,da,fun x y s => h.sample (valid x y s).1 (valid x y s).2,
      fun _ _ e => h.injective e,?_⟩
    intro l
    obtain ⟨x,y,xy,hx,hy⟩ := rich l
    refine ⟨_,fun z hit => h.lines xy ?_⟩
    rwa [(g.joins xy _).mpr ⟨hx,hy⟩]

/-- A list of passing choices, with probes and samples chosen locally. -/
structure Mark (g : Plane P L) (c : P) (axis : L) (ds : List P) : Prop where
  distinct : ds.Nodup
  rich : ∀ l, ∃ x y, x ≠ y ∧ g.onLine x l ∧ g.onLine y l
  checks : ∃ a b sample, g.Frame c axis a b ∧
    (∀ x y, sample x y → ¬g.onLine x axis ∧ x ≠ y) ∧
    ∀ d, d ∈ ds ↔ g.Passes c axis a b d sample

theorem Mark.enumeration {ds : List P} (m : g.Mark c axis ds) :
    ∃ fs : List (P → P), fs.length = ds.length ∧ fs.Nodup ∧
      ∀ p, p ∈ fs ↔ g.Elation c axis p ∧ p ≠ id := by
  obtain ⟨a,b,s,w,valid,ok⟩ := m.checks
  have found {d} (mem : d ∈ ds) := (passes_iff w m.rich valid).mp ((ok d).mp mem)
  have read {d} (mem : d ∈ ds) : g.extend c axis a b d a = d := by
    obtain ⟨p,h,_,rfl⟩ := found mem
    rw [h.reconstruct w]
  refine ⟨ds.map (g.extend c axis a b),List.length_map _,?_,?_⟩
  · apply List.pairwise_map.mpr
    exact m.distinct.imp_of_mem fun i j ne eq =>
      ne ((read i).symm.trans ((congrFun eq a).trans (read j)))
  · intro p
    rw [List.mem_map]
    constructor
    · rintro ⟨d,mem,rfl⟩
      obtain ⟨q,h,nontrivial,rfl⟩ := found mem
      rw [h.reconstruct w]
      exact ⟨h,nontrivial⟩
    · rintro ⟨h,nontrivial⟩
      exact ⟨p a,(ok _).mpr ((passes_iff w m.rich valid).mpr ⟨p,h,nontrivial,rfl⟩),
        h.reconstruct w⟩

variable {Q M : Type} {k : Plane Q M}

/-- The two colour classes must be respected. -/
structure Iso (g : Plane P L) (k : Plane Q M) where
  point : P → Q
  back : Q → P
  line : L → M
  undo : M → L
  left : ∀ x, back (point x) = x
  right : ∀ x, point (back x) = x
  leftL : ∀ l, undo (line l) = l
  rightL : ∀ l, line (undo l) = l
  incidence : ∀ x l, k.onLine (point x) (line l) ↔ g.onLine x l

namespace Iso

def rev (i : g.Iso k) : k.Iso g where
  point := i.back
  back := i.point
  line := i.undo
  undo := i.line
  left := i.right
  right := i.left
  leftL := i.rightL
  rightL := i.leftL
  incidence x l := by simpa [i.right,i.rightL] using (i.incidence (i.back x) (i.undo l)).symm

theorem injective (i : g.Iso k) {x y : P} (eq : i.point x = i.point y) : x = y := by
  simpa only [i.left] using congrArg i.back eq

theorem join (i : g.Iso k) (ne : a ≠ b) :
    k.join (i.point a) (i.point b) = i.line (g.join a b) := by
  apply (k.joins (fun h => ne (i.injective h)) _).mpr
  exact ⟨(i.incidence _ _).mpr (g.joined ne).1,(i.incidence _ _).mpr (g.joined ne).2⟩

def conjugate (i : g.Iso k) (p : P → P) := i.point ∘ p ∘ i.back

theorem cancel (i : g.Iso k) (p : P → P) : i.rev.conjugate (i.conjugate p) = p := by
  funext x
  simp [conjugate,rev,i.left]

theorem preserves (i : g.Iso k) (h : g.Elation c axis f) :
    k.Elation (i.point c) (i.line axis) (i.conjugate f) := by
  refine ⟨fun eq => i.rev.injective (h.injective (i.injective eq)),?_,?_,?_⟩
  · intro x hit
    have old := (i.incidence (i.back x) axis).mp (by rwa [i.right])
    simp [conjugate,h.fixes old,i.right]
  · intro x ne
    have old : c ≠ i.back x := fun e => ne ((congrArg i.point e).trans (i.right _))
    have hit := (i.incidence _ _).mpr (h.rays old)
    rwa [← i.join old,i.right] at hit
  · intro x y z ne hit
    have old : i.back x ≠ i.back y := fun eq => ne (i.rev.injective eq)
    have onOld := (i.incidence (i.back z) (g.join (i.back x) (i.back y))).mp
      (by rwa [← i.join old,i.right,i.right,i.right])
    have new := (i.incidence _ _).mpr (h.lines old onOld)
    rwa [← i.join (fun e => old (h.injective e))] at new

theorem nonidentity (i : g.Iso k) (ne : f ≠ id) : i.conjugate f ≠ id := by
  intro eq
  apply ne
  rw [← i.cancel f,eq]
  funext x
  exact i.left x

/-- Each contribution to the marks is independent of ray and sample
choices, including choices made in differently labelled graphs. -/
theorem mark_invariant {ds : List P} {es : List Q} (i : g.Iso k)
    (old : g.Mark c axis ds) (new : k.Mark (i.point c) (i.line axis) es) :
    ds.length = es.length := by
  obtain ⟨fs,l,nd,source⟩ := old.enumeration
  obtain ⟨hs,r,nd',target⟩ := new.enumeration
  have distinct : (fs.map i.conjugate).Nodup := by
    apply List.pairwise_map.mpr
    exact nd.imp fun {p q} ne eq =>
      ne ((i.cancel p).symm.trans ((congrArg i.rev.conjugate eq).trans (i.cancel q)))
  have perm : (fs.map i.conjugate).Perm hs := by
    apply (List.perm_ext_iff_of_nodup distinct nd').mpr
    intro p
    rw [List.mem_map,target]
    constructor
    · rintro ⟨q,mem,rfl⟩
      obtain ⟨h,ne⟩ := (source _).mp mem
      exact ⟨i.preserves h,i.nonidentity ne⟩
    · rintro ⟨h,ne⟩
      have pre : g.Elation c axis (i.rev.conjugate p) := by
        simpa only [rev,i.left,i.leftL] using i.rev.preserves h
      exact ⟨_,(source _).mpr ⟨pre,i.rev.nonidentity ne⟩,i.rev.cancel p⟩
  simpa only [List.length_map,l,r] using perm.length_eq

end Iso
end Plane
end Canon.Sparse
