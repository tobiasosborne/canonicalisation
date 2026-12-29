import Canon.Primitive

/-!
Independent twist verification. Instead of solving the two balance equations,
match edge occurrences after identifying each of the two movable opposite
pairs. The result graph itself fixes the net transfers.
-/

namespace Canon.Primitive.Twist

structure Terminals where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def Terminals.list (t : Terminals) := [t.a,t.b,t.c,t.d]

def Terminals.swap (t : Terminals) (v : Nat) : Nat :=
  if v == t.a then t.b else if v == t.b then t.a else
  if v == t.c then t.d else if v == t.d then t.c else v

def Terminals.map (t : Terminals) (f : Nat → Nat) : Terminals :=
  ⟨f t.a, f t.b, f t.c, f t.d⟩

def ordered (u v : Nat) : Edge := (min u v, max u v)

def first (t : Terminals) (e : Edge) : Bool :=
  e == ordered t.a t.c || e == ordered t.b t.d

def second (t : Terminals) (e : Edge) : Bool :=
  e == ordered t.a t.d || e == ordered t.b t.c

def key (t : Terminals) (e : Edge) : Sum Bool Edge :=
  if first t e then .inl false else if second t e then .inl true else .inr e

/-- Distinct matched edges can only be one of the two opposite pairs. -/
theorem allowed {t : Terminals} {e f : Edge} (same : key t e = key t f) :
    e = f ∨ (first t e = true ∧ first t f = true) ∨
      (second t e = true ∧ second t f = true) := by
  unfold key at same
  split at same <;> split at same <;> simp_all <;> grind

/-- Consume exactly one matching occurrence at a time, in arbitrary order. -/
inductive Repairs (t : Terminals) : Edges → Edges → Prop
  | nil : Repairs t [] []
  | take {e f : Edge} {es fs rest : Edges} : key t e = key t f →
      fs.Perm (f :: rest) → Repairs t es rest → Repairs t (e :: es) fs

variable {t : Terminals} {es fs : Edges}

theorem repairs_iff :
    Repairs t es fs ↔ (es.map (key t)).Perm (fs.map (key t)) := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | take eq order _ rec =>
      rw [List.map_cons, eq]
      exact (rec.cons _).trans (order.map _).symm
  · intro p
    induction es generalizing fs with
    | nil =>
      have := p.symm.eq_nil
      simp only [List.map_eq_nil_iff] at this
      subst fs
      exact .nil
    | cons e es ih =>
      have mem : key t e ∈ fs.map (key t) := p.mem_iff.mp (by simp)
      obtain ⟨f,hf,eq⟩ := List.mem_map.mp mem
      obtain ⟨front, back, rfl⟩ := List.mem_iff_append.mp hf
      refine .take eq.symm List.perm_middle (ih ?_)
      have full := p.trans (List.perm_middle.map (key t))
      rw [List.map_cons, List.map_cons, eq] at full
      exact full.cons_inv

def touches (s : Side) (v : Nat) (e : Edge) : Bool :=
  (v == e.1 && s e.2) || (v == e.2 && s e.1)

def right (t : Terminals) (left : Side) : Side :=
  fun i => !left i && !t.list.contains i

def noCross (t : Terminals) (left : Side) (e : Edge) : Bool :=
  !(left e.1 && right t left e.2 || left e.2 && right t left e.1)

def separation (n : Nat) (es : Edges) (t : Terminals) (left : Side) : Bool :=
  decide t.list.Nodup &&
  t.list.all (fun v => decide (v < n) && !left v &&
    es.any (touches left v) && es.any (touches (right t left) v)) &&
  es.all (noCross t left)

def Separated (n : Nat) (es : Edges) (t : Terminals) (left : Side) : Prop :=
  t.list.Nodup ∧ (∀ v ∈ t.list, v < n ∧ left v = false ∧
    (∃ e ∈ es, touches left v e = true) ∧ (∃ e ∈ es, touches (right t left) v e = true)) ∧
  ∀ e ∈ es, noCross t left e = true

theorem separation_iff {n : Nat} {s : Side} :
    separation n es t s = true ↔ Separated n es t s := by
  simp [separation, Separated, List.all_eq_true, List.any_eq_true, and_assoc]

def image (p : List Nat) (v : Nat) := p[v]?.getD 0

def twist (t : Terminals) (s : Side) (p : List Nat) (e : Edge) : Edge :=
  let f := if s e.1 || s e.2 then t.swap else id
  ordered (image p (f e.1)) (image p (f e.2))

def verify (n : Nat) (es fs : Edges) (t : Terminals) (m : Nat) (p : List Nat) : Bool :=
  check n es && check n fs && decide (m < 2 ^ n) &&
  p.isPerm (List.range n) && separation n es t m.testBit &&
  let project := key (t.map (image p))
  ((es.map (twist t m.testBit p)).map project).isPerm
    ((fs.map (fun e => ordered e.1 e.2)).map project)

/-- Both endpoints pass the primitive checker. The pushforward is bijective,
the four terminals separate the named interiors, and after the transposition
one can match every edge, allowing only the two stated opposite exchanges. -/
theorem verify_iff {n m : Nat} {p : List Nat} :
    verify n es fs t m p = true ↔
    (Good n es ∧ Primitive n es) ∧ (Good n fs ∧ Primitive n fs) ∧
    m < 2^n ∧ p.Perm (List.range n) ∧ Separated n es t m.testBit ∧
    Repairs (t.map (image p)) (es.map (twist t m.testBit p))
      (fs.map (fun e => ordered e.1 e.2)) := by
  simp only [verify, Bool.and_eq_true, check_iff, decide_eq_true_eq,
    List.isPerm_iff, separation_iff, repairs_iff, and_assoc]

end Canon.Primitive.Twist
