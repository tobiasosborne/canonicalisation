import Canon.Linear.Protocol

/-!
# Signed transport of differentiated curvature factors

An independent search keeps a tied prefix of factor placements. It
renames each dummy by the position of its first occurrence. Soundness
uses only legal moves along surviving paths. In particular a cancellation
requires two paths of opposite sign to the very same word.
-/
namespace Canon.Covariant

abbrev Factor := List Nat
abbrev Word := List Factor

def sign (neg : Bool) : Rat := if neg then -1 else 1

theorem sign_mul (x y : Bool) : sign (x ^^ y) = sign x * sign y := by
  cases x <;> cases y <;> simp [sign] <;> grind

theorem sign_sq (x : Bool) : sign x * sign x = 1 := by cases x <;> simp [sign] <;> grind

structure Symmetric (f : Word → Rat) : Prop where
  dummy : ∀ w g, (∀ a ∈ w.flatten, ∀ b ∈ w.flatten, g a = g b → a = b) →
    f (w.map (List.map g)) = f w
  factors : ∀ {w v}, w.Perm v → f w = f v
  skew : ∀ before after a b c d ds,
    f (before ++ (b::a::c::d::ds) :: after) = -f (before ++ (a::b::c::d::ds) :: after)
  pairs : ∀ before after a b c d ds,
    f (before ++ (c::d::a::b::ds) :: after) = f (before ++ (a::b::c::d::ds) :: after)

def turns : Factor → List (Bool × Factor)
  | a::b::c::d::ds =>
    [(false,a::b::c::d::ds), (true,b::a::c::d::ds),
     (true,a::b::d::c::ds), (false,b::a::d::c::ds),
     (false,c::d::a::b::ds), (true,d::c::a::b::ds),
     (true,c::d::b::a::ds), (false,d::c::b::a::ds)]
  | _ => []

variable {f : Word → Rat}

theorem Symmetric.turn (h : Symmetric f) (l r : Word) (t : Factor)
    (u : Bool × Factor) (hu : u ∈ turns t) :
    f (l ++ u.2 :: r) = sign u.1 * f (l ++ t :: r) := by
  match t with
  | a::b::c::d::ds =>
    let g (x y z w : Nat) := f (l ++ (x::y::z::w::ds) :: r)
    have p : g c d a b = g a b c d := h.pairs ..
    have q : g a b d c = g d c a b := h.pairs ..
    have s : g c d b a = g b a c d := h.pairs ..
    have x : g b a c d = -g a b c d := h.skew ..
    have y : g d c a b = -g c d a b := h.skew ..
    have z : g b a d c = -g a b d c := h.skew ..
    have v : g d c b a = -g c d b a := h.skew ..
    simp only [turns, List.mem_cons, List.not_mem_nil, or_false] at hu
    unfold g at *
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [sign, ↓reduceIte] <;> grind
  | [] | [_] | [_,_] | [_,_,_] => contradiction

def rename (w : Word) : Word :=
  let slots := w.flatten
  w.map fun t => t.map fun a => slots.idxOf a

theorem Symmetric.named (h : Symmetric f) (w : Word) : f (rename w) = f w := by
  refine h.dummy w (fun a => w.flatten.idxOf a) ?_
  intro a ha b hb eq
  have ea := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha)
  have eb := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hb)
  have e := congrArg (fun i => w.flatten[i]?) eq
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr ha),
    List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hb), ea, eb] at e
  exact Option.some.inj e

structure Placement where
  done : Word
  rest : Word
  neg : Bool

def Placement.word (s : Placement) := s.done ++ s.rest

def next (s : Placement) : List (Factor × Placement) :=
  let prev := s.done.flatten
  s.rest.flatMap fun t =>
    let rest := s.rest.erase t
    (turns t).map fun x =>
      let slots := prev ++ x.2
      let code := x.2.length :: x.2.map (fun a => slots.idxOf a)
      (code, ⟨s.done ++ [x.2], rest, s.neg ^^ x.1⟩)

def reached (f : Word → Rat) (w : Word) (s : Placement) :=
  f s.word = sign s.neg * f w

theorem next_ok (h : Symmetric f) {w : Word} {s : Placement}
    (hs : reached f w s) {p : Factor × Placement} (hp : p ∈ next s) :
    reached f w p.2 := by
  obtain ⟨t, ht, mem⟩ := List.mem_flatMap.mp hp
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp mem
  have e := h.factors ((List.perm_cons_erase ht).append_left s.done)
  unfold reached Placement.word at *
  simp only [List.append_assoc, List.singleton_append, sign_mul]
  rw [h.turn _ _ _ _ hu, ← e, hs]
  grind

/-- Keeping fewer paths affects the ability to find a witness. Any
accepted path still has to witness the claimed transport. -/
def retain (xs : List (Factor × Placement)) : List Placement :=
  match xs with
  | [] => []
  | p :: ps =>
    let best := ps.foldl (fun key x => if compare x.1 key == .lt then x.1 else key) p.1
    ((p :: ps).filter (fun x => x.1 == best)).map Prod.snd

theorem retained {xs : List (Factor × Placement)} {s : Placement} (hs : s ∈ retain xs) :
    ∃ p ∈ xs, s = p.2 := by
  cases xs with
  | nil => contradiction
  | cons p ps =>
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
    exact ⟨a, (List.mem_filter.mp ha).1, rfl⟩

def search : Nat → List Placement → List Placement
  | 0, ss => ss
  | k+1, ss => search k (retain (ss.flatMap next))

theorem search_ok (h : Symmetric f) {w : Word} (k : Nat) {ss : List Placement}
    (hs : ∀ s ∈ ss, reached f w s) : ∀ s ∈ search k ss, reached f w s := by
  induction k generalizing ss with
  | zero => exact hs
  | succ k ih =>
    rw [search]
    refine ih fun s h' => ?_
    obtain ⟨p,hp,rfl⟩ := retained h'
    obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp hp
    exact next_ok h (hs x hx) mem

def key (s : Placement) := rename s.word

def canonical (w : Word) : Option (Word × Rat) :=
  match search w.length [⟨[],w,false⟩] with
  | [] => none
  | s :: ss =>
    let k := key s
    if ss.any (fun t => t.neg != s.neg && key t == k)
    then some (k, 0) else some (k, sign s.neg)

theorem transport (h : Symmetric f) {w k : Word} {q : Rat} (ok : canonical w = some (k,q)) :
    f w = q * f k := by
  have start : ∀ s ∈ [Placement.mk [] w false], reached f w s := by
    intro s hs
    obtain rfl := List.mem_singleton.mp hs
    simp [reached, Placement.word, sign]
  have good := search_ok h w.length start
  unfold canonical at ok
  cases e : search w.length [⟨[],w,false⟩] with
  | nil => rw [e] at ok; contradiction
  | cons s ss =>
    rw [e] at ok good
    have first : f (key s) = sign s.neg * f w :=
      (h.named s.word).trans (good s List.mem_cons_self)
    dsimp only at ok
    split at ok
    · rename_i opposed
      obtain ⟨t,ht,ht'⟩ := List.any_eq_true.mp opposed
      obtain ⟨ne,same⟩ := Bool.and_eq_true_iff.mp ht'
      have other : f (key t) = sign t.neg * f w :=
        (h.named t.word).trans (good t (List.mem_cons_of_mem _ ht))
      rw [eq_of_beq same] at other
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
      cases hs : s.neg <;> cases he : t.neg <;> simp [hs,he,sign] at ne first other <;> grind
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
      rw [first, ← Rat.mul_assoc, sign_sq, Rat.one_mul]

end Canon.Covariant
