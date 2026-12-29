import Canon.CosetCheck
import Canon.OpenCut
import Canon.OpenGlue

/-!
# Reading accepted certificates as statements about open networks

A homomorphism represents the moves of a network on positions and labels. An
accepted certificate for the represented problem then describes the original
moves. The representations of an open network and of a marked gluing carry
extra labels that no word contains. These labels keep occurrence exchanges
and boundary kernels in the reported stabiliser and its order.
-/

namespace Canon.Open

open Composition Chain Embedding CosetCheck
open Schreier (Generated Closure)

/-! ## Transfer along a representation -/

section Transfer

variable {G : Type} {K : Group G} {n m : Nat} {φ : Hom K (group n m)} {S : List G} {x : Word}

/-- The word problem for the represented generators, in the given order. -/
def problem (φ : Hom K (group n m)) (S : List G) (x : Word) : Problem :=
  ⟨n, m, x, (S.map φ.map).map decode⟩

theorem encodeAll_decode (D : List (SignedPerm n m))
    (valid : ∀ g ∈ D.map decode, g.Valid n m) : encodeAll valid = D := by
  induction D with
  | nil => rfl
  | cons d D ih =>
    simp only [List.map_cons, encodeAll, List.pmap_cons, encode_decode]
    exact congrArg (d :: ·) (ih fun g hg => valid g (.tail _ hg))

theorem problem_valid (hx : ValidWord n m x) : (problem φ S x).Valid := by
  refine ⟨hx, fun g hg => ?_⟩
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
  exact decode_valid a

theorem allowed_eq (hp : (problem φ S x).Valid) : allowed hp = φ.Image (Generated K S) := by
  rw [φ.image_generated]
  exact congrArg (Generated (group n m)) (encodeAll_decode (S.map φ.map) hp.2)

/-- The generated moves whose representation fixes the word. -/
def Fixers (φ : Hom K (group n m)) (S : List G) (x : CosetBound.Words n m) : G → Prop :=
  stabiliser (pull φ (validWordAction n m)) (Generated K S) x

theorem image_fixers (x : CosetBound.Words n m) : φ.Image (Fixers φ S x) =
    stabiliser (validWordAction n m) (φ.Image (Generated K S)) x := by
  funext b
  apply propext
  constructor
  · rintro ⟨g, ⟨hg, fix⟩, rfl⟩
    exact ⟨⟨g, hg, rfl⟩, fix⟩
  · rintro ⟨⟨g, hg, rfl⟩, fix⟩
    exact ⟨g, ⟨hg, fix⟩, rfl⟩

/-- What an accepted certificate says about the represented moves. -/
structure Meaning (φ : Hom K (group n m)) (S : List G) (x : CosetBound.Words n m)
    (c : CosetCheck.Claim n m) (a : Counts) : Prop where
  /-- The reported transporter comes from a move, and the image is least. -/
  transport : ∃ t, Generated K S t ∧ φ.map t = c.transporter ∧
    (validWordAction n m).act x (φ.map t) = c.image
  least : ∀ g, Generated K S g → c.image ≤ (validWordAction n m).act x (φ.map g)
  /-- The submitted fixers generate all represented symmetries. -/
  fixers : Generated (group n m) c.fixers = φ.Image (Fixers φ S x)
  order : HasOrder (φ.Image (Fixers φ S x)) a.stabiliserOrder
  zero : c.sign = .zero ↔ ∃ g, Fixers φ S x g ∧ (φ.map g).negative = true

theorem transfer {c : CosetCheck.Claim n m} {a : Counts} (v : CosetCheck.Verified (problem φ S x) c a) :
    Meaning φ S ⟨x, v.valid.1⟩ c a := by
  have eq := allowed_eq v.valid
  have exact := v.exact
  have order := v.stabiliserOrder
  have zero := v.zero
  rw [eq] at exact order zero
  constructor
  · obtain ⟨t, ht, e⟩ := exact.minimum.permitted
    exact ⟨t, ht, e, by rw [e]; exact exact.minimum.reaches⟩
  · exact fun g hg => exact.minimum.least _ ⟨g, hg, rfl⟩
  · rw [image_fixers]; exact exact.stabiliser
  · rw [image_fixers]; exact order
  · rw [zero]
    constructor
    · rintro ⟨b, hb, odd⟩
      have hb : φ.Image (Fixers φ S ⟨x, v.valid.1⟩) b := by rw [image_fixers]; exact hb
      obtain ⟨g, hg, rfl⟩ := hb
      exact ⟨g, hg, odd⟩
    · rintro ⟨g, hg, odd⟩
      exact ⟨φ.map g, image_fixers (φ := φ) (S := S) _ ▸ ⟨g, hg, rfl⟩, odd⟩

theorem fixers_subgroup (x : CosetBound.Words n m) : IsSubgroup K (Fixers φ S x) :=
  (Coset.generated_subgroup K S).stabiliser _ _

/-- With a faithful representation the reported order counts the moves. -/
theorem Meaning.faithful_order {x : CosetBound.Words n m} {c : CosetCheck.Claim n m} {a : Counts}
    (h : Meaning φ S x c a) (faithful : ∀ g, Generated K S g → φ.map g = (group n m).one →
      g = K.one) : HasOrder (Fixers φ S x) a.stabiliserOrder := by
  have sub : IsSubgroup K (Fixers φ S x) := fixers_subgroup x
  have one := (φ.kernel_subgroup sub).order_one fun g hg => faithful g hg.1.1 hg.2
  simpa using φ.extension_order sub h.order one

/-- Two inputs have the same accepted image exactly when a generated move
takes one to the other. -/
theorem same_image_iff {y : Word} {c d : CosetCheck.Claim n m} {a b : Counts}
    (v : CosetCheck.Verified (problem φ S x) c a) (w : CosetCheck.Verified (problem φ S y) d b) :
    c.image = d.image ↔ ∃ g, Transport (pull φ (validWordAction n m)) (Generated K S)
      ⟨x, v.valid.1⟩ ⟨y, w.valid.1⟩ g := by
  have sub := Coset.generated_subgroup K S
  obtain ⟨t, ht, _, ex⟩ := (transfer v).transport
  obtain ⟨s, hs, _, ey⟩ := (transfer w).transport
  constructor
  · intro eq
    have hx : Transport (pull φ (validWordAction n m)) (Generated K S) ⟨x, v.valid.1⟩ c.image t :=
      ⟨ht, ex⟩
    have hy : Transport (pull φ (validWordAction n m)) (Generated K S) ⟨y, w.valid.1⟩ c.image s :=
      ⟨hs, ey.trans eq.symm⟩
    exact ⟨_, hx.trans sub (hy.inv sub)⟩
  · rintro ⟨g, hg⟩
    have hx := (hg.inv sub).trans sub ⟨ht, ex⟩
    have hy := hg.trans sub ⟨hs, ey⟩
    have le := (transfer v).least _ hy.1
    have ge := (transfer w).least _ hx.1
    have le : c.image ≤ d.image := hy.2 ▸ le
    have ge : d.image ≤ c.image := hx.2 ▸ ge
    exact Std.le_antisymm le ge

end Transfer

/-! ## Block permutations -/

section Blocks

variable {a b n m : Nat}

def blocks (p : Perm a) (q : Perm b) : Perm (a + b) where
  push := Fin.addCases (fun i => Fin.castAdd b (p.push i)) fun j => Fin.natAdd a (q.push j)
  pull := Fin.addCases (fun i => Fin.castAdd b (p.pull i)) fun j => Fin.natAdd a (q.pull j)
  pull_push i := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;>
      simp only [Fin.addCases_left, Fin.addCases_right, Perm.pull_push]
  push_pull i := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;>
      simp only [Fin.addCases_left, Fin.addCases_right, Perm.push_pull]

@[simp] theorem blocks_left (p : Perm a) (q : Perm b) (i : Fin a) :
    (blocks p q).push (Fin.castAdd b i) = Fin.castAdd b (p.push i) :=
  Fin.addCases_left (motive := fun _ => Fin (a + b)) (left := fun i => Fin.castAdd b (p.push i))
    (right := fun j => Fin.natAdd a (q.push j)) i

@[simp] theorem blocks_right (p : Perm a) (q : Perm b) (j : Fin b) :
    (blocks p q).push (Fin.natAdd a j) = Fin.natAdd a (q.push j) :=
  Fin.addCases_right (motive := fun _ => Fin (a + b)) (left := fun i => Fin.castAdd b (p.push i))
    (right := fun j => Fin.natAdd a (q.push j)) j

theorem blocks_mul (p p' : Perm a) (q q' : Perm b) :
    blocks (p.mul p') (q.mul q') = (blocks p q).mul (blocks p' q') := by
  apply Perm.ext
  intro i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp [Perm.mul]

theorem blocks_one (a b : Nat) : blocks (Perm.one a) (Perm.one b) = Perm.one (a + b) := by
  apply Perm.ext
  intro i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp [Perm.one]

theorem castAdd_inj {i j : Fin a} (h : Fin.castAdd b i = Fin.castAdd b j) : i = j :=
  Fin.ext (show (Fin.castAdd b i).val = (Fin.castAdd b j).val from congrArg Fin.val h)

theorem natAdd_inj {i j : Fin b} (h : Fin.natAdd a i = Fin.natAdd a j) : i = j :=
  Fin.ext (Nat.add_left_cancel (Fin.ext_iff.mp h))

theorem blocks_inj {p p' : Perm a} {q q' : Perm b} (h : blocks p q = blocks p' q') :
    p = p' ∧ q = q' := by
  constructor
  · apply Perm.ext
    intro i
    have := congrArg (fun r => r.push (Fin.castAdd b i)) h
    simp only [blocks_left] at this
    exact castAdd_inj this
  · apply Perm.ext
    intro j
    have := congrArg (fun r => r.push (Fin.natAdd a j)) h
    simp only [blocks_right] at this
    exact natAdd_inj this

theorem fixes_tabulate {w : Fin n → Fin m} {g : SignedPerm n m} :
    (validWordAction n m).Fixes ⟨tabulate w, tabulate_valid w⟩ g ↔
      ∀ i, w (g.position.push i) = g.label.push (w i) := by
  have unfolded : (validWordAction n m).Fixes ⟨tabulate w, tabulate_valid w⟩ g ↔
      (wordAction n m).act w g = w := by
    constructor
    · intro h
      have eq := congrArg (fun z : CosetBound.Words n m => readWord z.property) h
      simpa only [validWordAction, read_tabulate] using eq
    · intro h
      apply Subtype.ext
      simp only [validWordAction, read_tabulate, h]
  rw [unfolded]
  constructor
  · intro h i
    have := congrFun h (g.position.push i)
    simp only [wordAction, g.position.pull_push] at this
    exact this.symm
  · intro h
    funext j
    show g.label.push (w (g.position.pull j)) = w j
    rw [← h, g.position.push_pull]

end Blocks

/-! ## Open networks -/

section Network

-- `n` ports, `T` leg types and `k` factor occurrences.
variable {n k T : Nat}

/-- Moves of ports and occurrences act on ports and on three label blocks. The
types are fixed. The last block records occurrences and occurs in no word. -/
def network (n T k : Nat) : Hom (group n k) (group n (n + T + k)) where
  map g := ⟨g.position, blocks (blocks g.position (Perm.one T)) g.label, g.negative⟩
  map_mul g h := by
    have one : Perm.one T = (Perm.one T).mul (Perm.one T) := rfl
    show SignedPerm.mk _ (blocks (blocks (g.position.mul h.position) (Perm.one T))
      (g.label.mul h.label)) _ = _
    rw [one, blocks_mul, blocks_mul]
    rfl

theorem network_faithful : Function.Injective (network n T k).map := by
  intro g h eq
  have position := congrArg SignedPerm.position eq
  have label := (blocks_inj (congrArg SignedPerm.label eq)).2
  have negative := congrArg SignedPerm.negative eq
  exact SignedPerm.ext (fun i => congrArg (Perm.push · i) position)
    (fun i => congrArg (Perm.push · i) label) negative

def wireLabel (T k : Nat) : Fin n ⊕ Fin T → Fin (n + T + k)
  | .inl q => Fin.castAdd k (Fin.castAdd T q)
  | .inr t => Fin.castAdd k (Fin.natAdd n t)

theorem wireLabel_injective : Function.Injective (wireLabel (n := n) T k) := by
  rintro (a | a) (b | b) h <;> simp only [wireLabel, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

/-- The mate word, with the leg type at each open port. -/
def wireWord (k : Nat) (mate : Fin n → Fin n ⊕ Fin T) : Word :=
  tabulate fun p => wireLabel T k (mate p)

theorem network_fixes {mate : Fin n → Fin n ⊕ Fin T} (g : SignedPerm n k) :
    (validWordAction n _).Fixes ⟨wireWord k mate, tabulate_valid _⟩ ((network n T k).map g) ↔
      Symmetry mate g.position.push := by
  refine fixes_tabulate.trans (forall_congr' fun p => ?_)
  have moved (s : Fin n ⊕ Fin T) : ((network n T k).map g).label.push (wireLabel T k s) =
      wireLabel T k (s.map g.position.push id) := by
    cases s <;> simp [network, wireLabel, Perm.one]
  rw [moved]
  exact wireLabel_injective.eq_iff

/-- An accepted certificate reports the number of signed symmetries of the open
network, counted with their occurrence permutations, and detects odd ones. -/
theorem network_verified {S : List (SignedPerm n k)} {mate : Fin n → Fin n ⊕ Fin T}
    {c : CosetCheck.Claim n (n + T + k)} {a : Counts}
    (v : CosetCheck.Verified (problem (network n T k) S (wireWord k mate)) c a) :
    HasOrder (fun g => Generated (group n k) S g ∧ Symmetry mate g.position.push)
      a.stabiliserOrder ∧
    (c.sign = .zero ↔ ∃ g, Generated (group n k) S g ∧ Symmetry mate g.position.push ∧
      g.negative = true) := by
  have meaning := transfer v
  have same : Fixers (network n T k) S ⟨wireWord k mate, v.valid.1⟩ =
      fun g => Generated (group n k) S g ∧ Symmetry mate g.position.push := by
    funext g
    exact propext (and_congr_right' (network_fixes g))
  constructor
  · rw [← same]
    exact meaning.faithful_order fun g _ h =>
      network_faithful (h.trans (network n T k).map_one.symm)
  · rw [meaning.zero, same]
    exact exists_congr fun g => and_assoc

end Network

/-! ## Marked gluings -/

section Gluing

variable {e e' h h' : Nat}

def permutations (n : Nat) : Group (Perm n) where
  one := Perm.one n
  mul := Perm.mul
  inv := Perm.inv
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul p := Perm.ext p.push_pull
  mul_inv p := Perm.ext p.pull_push

/-- A symmetry of a piece moves `e` legs and `h` hidden points. -/
def boundary (e h : Nat) : Hom (group e h) (permutations e) := ⟨SignedPerm.position, fun _ _ => rfl⟩

/-- Relabel both ends of each glued pair. -/
def matchings (e e' : Nat) :
    RightAction (pair (permutations e) (permutations e')) (Fin e → Option (Fin e')) where
  act f a i := (f (a.1.pull i)).map a.2.push
  act_one f := by
    funext i
    show (f i).map id = f i
    rw [Option.map_id_fun]
    rfl
  act_mul f a b := by
    funext i
    show ((f (a.1.pull (b.1.pull i))).map a.2.push).map b.2.push = _
    rw [Option.map_map]
    rfl

theorem matchings_fixes {f : Fin e → Option (Fin e')} {a : Perm e × Perm e'} :
    (matchings e e').Fixes f a ↔ ∀ i, f (a.1.push i) = (f i).map a.2.push := by
  constructor
  · intro eq i
    have := congrFun eq (a.1.push i)
    simp only [matchings, a.1.pull_push] at this
    exact this.symm
  · intro eq
    funext i
    show (f (a.1.pull i)).map a.2.push = f i
    rw [← eq, a.1.push_pull]

/-- The two sides share one numbering of the legs, which can be any bijection.
The Rust producer interleaves the sides. -/
def renumber (ν : Perm (e + e')) (p : Perm (e + e')) : Perm (e + e') := (ν.inv.mul p).mul ν

theorem renumber_mul (ν p q : Perm (e + e')) :
    renumber ν (p.mul q) = (renumber ν p).mul (renumber ν q) := by
  apply Perm.ext
  intro i
  simp only [renumber, Perm.mul, Perm.inv, ν.pull_push]

theorem renumber_inj {ν p q : Perm (e + e')} (eq : renumber ν p = renumber ν q) : p = q := by
  apply Perm.ext
  intro i
  have := congrArg (fun r => r.push (ν.push i)) eq
  simp only [renumber, Perm.mul, Perm.inv, ν.pull_push] at this
  exact ν.injective this

/-- Pairs of symmetries act on the mate word of the legs. The labels are the
legs, one open label, and the hidden points of each piece. -/
def gluing (ν : Perm (e + e')) (h h' : Nat) :
    Hom (pair (group e h) (group e' h')) (group (e + e') (e + e' + 1 + h + h')) where
  map a :=
    let legs := renumber ν (blocks a.1.position a.2.position)
    ⟨legs, blocks (blocks (blocks legs (Perm.one 1)) a.1.label) a.2.label,
      a.1.negative ^^ a.2.negative⟩
  map_mul a b := by
    have one : Perm.one 1 = (Perm.one 1).mul (Perm.one 1) := rfl
    have sign : ((a.1.negative ^^ b.1.negative) ^^ (a.2.negative ^^ b.2.negative)) =
        ((a.1.negative ^^ a.2.negative) ^^ (b.1.negative ^^ b.2.negative)) := by
      cases a.1.negative <;> cases a.2.negative <;> cases b.1.negative <;>
        cases b.2.negative <;> rfl
    show SignedPerm.mk (renumber ν (blocks (a.1.position.mul b.1.position)
        (a.2.position.mul b.2.position)))
      (blocks (blocks (blocks (renumber ν (blocks (a.1.position.mul b.1.position)
        (a.2.position.mul b.2.position))) (Perm.one 1)) (a.1.label.mul b.1.label))
        (a.2.label.mul b.2.label))
      ((a.1.negative ^^ b.1.negative) ^^ (a.2.negative ^^ b.2.negative)) = _
    rw [sign, blocks_mul, renumber_mul, one, blocks_mul, blocks_mul, blocks_mul]
    rfl

/-- The negative move with no other effect. -/
def flip (e h : Nat) : SignedPerm e h := ⟨Perm.one e, Perm.one h, true⟩

/-- The combined move forgets only which side supplied a sign. -/
theorem gluing_kernel {ν : Perm (e + e')} {a : SignedPerm e h × SignedPerm e' h'}
    (eq : (gluing ν h h').map a = (group _ _).one) :
    a = (pair (group e h) (group e' h')).one ∨ a = (flip e h, flip e' h') := by
  obtain ⟨⟨p, q, s⟩, ⟨p', q', s'⟩⟩ := a
  have legs := congrArg SignedPerm.position eq
  have label := blocks_inj ((congrArg SignedPerm.label eq).trans (blocks_one _ _).symm)
  have inner := blocks_inj (label.1.trans (blocks_one _ _).symm)
  have sign := congrArg SignedPerm.negative eq
  have trivial : renumber ν (blocks (Perm.one e) (Perm.one e')) = Perm.one _ := by
    rw [blocks_one]
    exact Perm.ext ν.push_pull
  have positions := blocks_inj (renumber_inj (legs.trans trivial.symm))
  obtain ⟨rfl, rfl⟩ := positions
  obtain rfl : q = Perm.one h := inner.2
  obtain rfl : q' = Perm.one h' := label.2
  have sign : (s ^^ s') = false := sign
  cases s <;> cases s' <;> first | exact .inl rfl | exact .inr rfl | cases sign

/-- A partial matching with its inverse. -/
structure Matching (e e' : Nat) where
  right : Fin e → Option (Fin e')
  left : Fin e' → Option (Fin e)
  partner : ∀ i j, right i = some j ↔ left j = some i

theorem Matching.ext {f g : Matching e e'} (h : f.right = g.right) : f = g := by
  obtain ⟨r, l, p⟩ := f
  obtain ⟨r', l', p'⟩ := g
  obtain rfl : r = r' := h
  obtain rfl : l = l' := by
    funext j
    apply Option.ext
    intro i
    rw [← p, ← p']
  rfl

/-- Relabel both ends of each pair. This is the action used for the marked
symmetry group, with the inverse carried along. -/
def Matching.action (h h' : Nat) :
    RightAction (pair (group e h) (group e' h')) (Matching e e') where
  act f a :=
    { right := (matchings e e').act f.right (a.1.position, a.2.position)
      left := (matchings e' e).act f.left (a.2.position, a.1.position)
      partner := by
        intro i j
        simp only [matchings, Option.map_eq_some_iff]
        constructor
        · rintro ⟨k, hk, rfl⟩
          rw [a.2.position.pull_push]
          exact ⟨_, (f.partner _ _).mp hk, a.1.position.push_pull i⟩
        · rintro ⟨k, hk, rfl⟩
          rw [a.1.position.pull_push]
          exact ⟨_, (f.partner _ _).mpr hk, a.2.position.push_pull j⟩ }
  act_one f := Matching.ext ((matchings e e').act_one f.right)
  act_mul f a b := Matching.ext
    ((matchings e e').act_mul f.right (a.1.position, a.2.position) (b.1.position, b.2.position))

/-- Each leg sees its partner on the other side. -/
def Matching.partners (f : Matching e e') : Fin (e + e') → Option (Fin (e + e')) :=
  Fin.addCases (fun i => (f.right i).map (Fin.natAdd e)) fun j => (f.left j).map (Fin.castAdd e')

def legLabel (h h' : Nat) : Option (Fin (e + e')) → Fin (e + e' + 1 + h + h')
  | none => Fin.castAdd h' (Fin.castAdd h (Fin.natAdd (e + e') 0))
  | some i => Fin.castAdd h' (Fin.castAdd h (Fin.castAdd 1 i))

theorem legLabel_injective : Function.Injective (legLabel (e := e) (e' := e') h h') := by
  rintro (_ | a) (_ | b) eq
  · rfl
  · have := congrArg Fin.val eq; simp [legLabel] at this; omega
  · have := congrArg Fin.val eq; simp [legLabel] at this; omega
  · have := congrArg Fin.val eq
    simp only [legLabel, Fin.val_castAdd] at this
    exact congrArg some (Fin.ext this)

def gluingWord (ν : Perm (e + e')) (h h' : Nat) (f : Matching e e') : Word :=
  tabulate fun i => legLabel h h' ((f.partners (ν.pull i)).map ν.push)

variable {ν : Perm (e + e')} {f : Matching e e'}

def Matching.word (ν : Perm (e + e')) (h h' : Nat) (f : Matching e e') :
    CosetBound.Words (e + e') (e + e' + 1 + h + h') :=
  ⟨gluingWord ν h h' f, tabulate_valid _⟩

theorem word_injective : Function.Injective (Matching.word ν h h') := by
  intro f g eq
  apply Matching.ext
  funext i
  have read := congrArg (fun w : CosetBound.Words _ _ => readWord w.property) eq
  simp only [Matching.word, gluingWord, read_tabulate] at read
  have at_i := legLabel_injective (congrFun read (ν.push (Fin.castAdd e' i)))
  simp only [ν.pull_push, Matching.partners, Fin.addCases_left] at at_i
  cases l : f.right i <;> cases r : g.right i <;> simp [l, r] at at_i ⊢
  exact natAdd_inj (ν.injective at_i)

/-- The word action follows the action on matchings. -/
theorem word_moves (f : Matching e e') (a : SignedPerm e h × SignedPerm e' h') :
    ((Matching.action h h').act f a).word ν h h' =
      (validWordAction _ _).act (f.word ν h h') ((gluing ν h h').map a) := by
  apply Subtype.ext
  simp only [Matching.word, gluingWord, validWordAction, read_tabulate]
  congr 1
  funext i
  let s := blocks a.1.position a.2.position
  have position : ν.pull (((gluing ν h h').map a).position.pull i) = s.pull (ν.pull i) := by
    show ν.pull ((renumber ν s).pull i) = _
    simp only [renumber, Perm.mul, Perm.inv, ν.pull_push]
  have moved (z : Option (Fin (e + e'))) :
      ((gluing ν h h').map a).label.push (legLabel h h' (z.map ν.push)) =
        legLabel h h' ((z.map s.push).map ν.push) := by
    cases z <;> simp [gluing, legLabel, Perm.one, s, renumber, Perm.mul, Perm.inv, ν.pull_push]
  show _ = ((gluing ν h h').map a).label.push (legLabel h h' _)
  rw [position, moved]
  congr 2
  refine Fin.addCases (fun i => ?_) (fun j => ?_) (ν.pull i)
  · simp [s, blocks, Matching.partners, Matching.action, matchings, Option.map_map, Function.comp_def]
  · simp [s, blocks, Matching.partners, Matching.action, matchings, Option.map_map, Function.comp_def]

/-- The mate word is fixed exactly by the pairs that agree on every partner. -/
theorem gluing_fixes (a : SignedPerm e h × SignedPerm e' h') :
    (validWordAction _ _).Fixes (f.word ν h h') ((gluing ν h h').map a) ↔
      (matchings e e').Fixes f.right (a.1.position, a.2.position) := by
  unfold RightAction.Fixes
  rw [← word_moves, word_injective.eq_iff]
  exact ⟨fun eq => congrArg Matching.right eq, fun eq => Matching.ext eq⟩

/-- An accepted certificate for the faithful gluing problem reports the exact
order of the group preserving the cut and its sides, unless both pieces carry
the bare negative move. It detects every odd marked symmetry in all cases. -/
theorem gluing_verified {S : List (SignedPerm e h)} {S' : List (SignedPerm e' h')}
    {c : CosetCheck.Claim (e + e') (e + e' + 1 + h + h')} {a : Counts}
    (v : CosetCheck.Verified (problem (gluing ν h h') (pairGenerators (group e h) (group e' h') S S')
      (gluingWord ν h h' f)) c a) :
    let M := Marked (boundary e h) (boundary e' h') (matchings e e')
      (Generated (group e h) S) (Generated (group e' h') S') f.right
    (c.sign = .zero ↔ ∃ b, M b ∧ (b.1.negative ^^ b.2.negative) = true) ∧
    (¬ (Generated (group e h) S (flip e h) ∧ Generated (group e' h') S' (flip e' h')) →
      HasOrder M a.stabiliserOrder) ∧
    (Generated (group e h) S (flip e h) ∧ Generated (group e' h') S' (flip e' h') →
      HasOrder M (a.stabiliserOrder * 2)) := by
  intro M
  have meaning := transfer v
  have same : Fixers (gluing ν h h') (pairGenerators (group e h) (group e' h') S S')
      ⟨gluingWord ν h h' f, v.valid.1⟩ = M := by
    funext b
    apply propext
    unfold Fixers M Marked stabiliser
    rw [pair_generated]
    exact and_congr_right' (gluing_fixes b)
  have sub : IsSubgroup _ M := same ▸ fixers_subgroup _
  refine ⟨?_, fun apart => ?_, fun both => ?_⟩
  · rw [meaning.zero, same]
    exact Iff.rfl
  · rw [← same]
    refine meaning.faithful_order fun b hb eq => ?_
    rcases gluing_kernel eq with rfl | rfl
    · rfl
    · rw [pair_generated] at hb
      exact absurd hb apart
  · have order := meaning.order
    rw [same] at order
    refine (gluing ν h h').extension_order sub order ?_
    refine ⟨[(pair (group e h) (group e' h')).one, (flip e h, flip e' h')], ?_, fun b => ?_, rfl⟩
    · have ne : (pair (group e h) (group e' h')).one ≠ (flip e h, flip e' h') := fun eq =>
        Bool.false_ne_true (congrArg (fun b => b.1.negative) eq)
      simpa using ne
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl)
        · exact ((gluing ν h h').kernel_subgroup sub).one
        · refine ⟨⟨both, ?_⟩, ?_⟩
          · exact (matchings e e').act_one f.right
          · exact (gluing ν h h').map_one
      · exact fun hb => gluing_kernel hb.2

/-- The certified order is the product of the two kernel orders and the order
found on the boundary alone. The two computations share no search. -/
theorem certified_product {S : List (SignedPerm e h)} {S' : List (SignedPerm e' h')}
    {c : CosetCheck.Claim (e + e') (e + e' + 1 + h + h')} {a : Counts}
    (v : CosetCheck.Verified (problem (gluing ν h h')
      (pairGenerators (group e h) (group e' h') S S') (gluingWord ν h h' f)) c a)
    (apart : ¬ (Generated (group e h) S (flip e h) ∧ Generated (group e' h') S' (flip e' h')))
    {m k k' : Nat}
    (cut : HasOrder (stabiliser (matchings e e') (Both ((boundary e h).Image (Generated (group e h) S))
      ((boundary e' h').Image (Generated (group e' h') S'))) f.right) m)
    (left : HasOrder ((boundary e h).Kernel (Generated (group e h) S)) k)
    (right : HasOrder ((boundary e' h').Kernel (Generated (group e' h') S')) k') :
    a.stabiliserOrder = m * (k * k') :=
  ((gluing_verified v).2.1 apart).unique
    (marked_order (Coset.generated_subgroup _ S) (Coset.generated_subgroup _ S') cut left right)

end Gluing

/-! ## Kernel-checked examples -/

namespace Examples

/-- Solve and check a small problem. Validity is supplied as a proof, since
the kernel does not reduce the sorting in `validInput`. -/
def counts {p : Problem} (hp : p.Valid) : Option (Sign × Counts) :=
  (build (encodeAll hp.2)).bind fun ls =>
  (Coset.produce (validWordAction p.n p.m) (input hp) ls).bind fun tr =>
  (Coset.verify (pointAction p.n p.m) (validWordAction p.n p.m) ls CosetBound.check
    (input hp) tr.image tr.transport tr.rows).bind fun U =>
  (build U).bind fun fs =>
    let sign := Coset.resultSign SignedPerm.negative tr.transport U
    (finish hp CosetBound.check ⟨tr.image, sign, tr.transport, U⟩ ls fs tr.rows).map (sign, ·)

theorem counts_verified {p : Problem} {hp : p.Valid} {s : Sign} {a : Counts}
    (ok : counts hp = some (s, a)) : ∃ c, CosetCheck.Verified p c a ∧ c.sign = s := by
  obtain ⟨ls, group, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨tr, _, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨U, _, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨fs, fix, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨b, run, eq⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  let c : CosetCheck.Claim p.n p.m :=
    ⟨tr.image, Coset.resultSign SignedPerm.negative tr.transport U, tr.transport, U⟩
  exact ⟨c, finish_verified hp (BuildChain.build_valid group)
    (BuildChain.build_valid (S := c.fixers) fix) CosetBound.bound_valid run, rfl⟩

private def table (n : Nat) (xs : List Nat) (h : xs.Perm (List.range n) := by decide +kernel) :
    Perm n := Perm.ofTable h

/-- Exchanges of three identical factors with no slots. -/
def exchanges (odd : Bool) : List (SignedPerm 0 3) :=
  [⟨Perm.one 0, table 3 [1, 0, 2], odd⟩, ⟨Perm.one 0, table 3 [0, 2, 1], odd⟩]

def noWires (p : Fin 0) : Fin 0 ⊕ Fin 0 := p.elim0

theorem exchanges_valid (odd : Bool) :
    (problem (network 0 0 3) (exchanges odd) (wireWord 3 noWires)).Valid :=
  problem_valid (tabulate_valid _)

/-- The word is empty, so the ports see nothing. All six exchanges are counted.
If the factors are odd, the network vanishes. -/
theorem three_nullary :
    HasOrder (fun g => Generated (group 0 3) (exchanges false) g) 6 ∧
    ∃ g, Generated (group 0 3) (exchanges true) g ∧ g.negative = true := by
  have even : counts (exchanges_valid false) = some (.positive, ⟨6, 6⟩) := by decide +kernel
  have odd : counts (exchanges_valid true) = some (.zero, ⟨6, 6⟩) := by decide +kernel
  have trivial (g : SignedPerm 0 3) : Symmetry noWires g.position.push := fun p => p.elim0
  constructor
  · obtain ⟨c, v, _⟩ := counts_verified even
    simpa only [trivial, and_true] using (network_verified v).1
  · obtain ⟨c, v, sign⟩ := counts_verified odd
    obtain ⟨g, hg, _, neg⟩ := (network_verified v).2.mp sign
    exact ⟨g, hg, neg⟩

/-- A two-leg piece with one hidden point and a swap of the given sign. -/
def swap (odd : Bool) : List (SignedPerm 2 1) := [⟨table 2 [1, 0], Perm.one 1, odd⟩]

def parallel : Matching 2 2 := ⟨some, some, fun _ _ => by simp [eq_comm]⟩

def interleaved : Perm (2 + 2) := table 4 [0, 2, 1, 3]

theorem swaps_valid (a b : Bool) : (problem (gluing interleaved 1 1)
    (pairGenerators (group 2 1) (group 2 1) (swap a) (swap b))
    (gluingWord interleaved 1 1 parallel)).Valid := problem_valid (tabulate_valid _)

/-- An antisymmetric piece is nonzero on its own. Glued to a symmetric piece
it cancels. Glued to another antisymmetric piece it survives with a group of
order two. -/
theorem open_antisymmetry :
    (∀ k, (boundary 2 1).Kernel (Generated (group 2 1) (swap true)) k → k.negative = false) ∧
    counts (swaps_valid true false) = some (.zero, ⟨4, 2⟩) ∧
    counts (swaps_valid true true) = some (.positive, ⟨4, 2⟩) := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  -- The sign of every generated element follows the image of the first leg.
  have follows : ∀ g, Generated (group 2 1) (swap true) g →
      g.negative = decide (g.position.push 0 ≠ 0) := by
    have two (p : Perm 2) : p = Perm.one 2 ∨ p = table 2 [1, 0] := by
      have ne : p.push 0 ≠ p.push 1 := fun eq => absurd (p.injective eq) (by decide)
      have images : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
      rcases images _ _ ne with ⟨h, h'⟩ | ⟨h, h'⟩
      · left; apply Perm.ext; intro i
        match i with
        | 0 => exact h
        | 1 => exact h'
      · right; apply Perm.ext; intro i
        match i with
        | 0 => exact h
        | 1 => exact h'
    intro g hg
    induction hg with
    | one => rfl
    | gen hm => cases List.mem_singleton.mp hm; rfl
    | @mul g h _ _ ih ik =>
      rw [negative_mul, ih, ik]
      show _ = decide (h.position.push (g.position.push 0) ≠ 0)
      rcases two g.position with eg | eg <;> rcases two h.position with eh | eh <;>
        rw [eg, eh] <;> decide
    | @inv g _ ih =>
      rw [negative_inv, ih]
      show _ = decide (g.position.pull 0 ≠ 0)
      rcases two g.position with eg | eg <;> rw [eg] <;> decide
  rintro k ⟨hk, fix⟩
  rw [follows k hk]
  have : k.position.push 0 = 0 := congrArg (Perm.push · 0) fix
  simp [this]

end Examples

end Canon.Open
