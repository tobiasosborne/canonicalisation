import Canon.Network
import Canon.QEDGraph

/-!
# QED as an action on network ports

Word position 3v+s denotes slot s of vertex v. The two species use
separate external name blocks. For every vertex permutation, its lift
to triples transports the network word iff it is a QED isomorphism.
-/
namespace Canon.QEDPorts

open QEDGraph Network
variable {n f p : Nat} {g h : Graph} {x y : Word} {σ : List Nat}

/-- Slot of an internal endpoint or address in a fixed external block. -/
def target (n slot offset v : Nat) :=
  if v < n then 3*v + slot else 3*n + offset + (v-n)

/-- Incidences supplied by the Rust adapter. Reciprocal entries are
already required by the network's well-formedness predicate. -/
structure Shows (n f p : Nat) (g : Graph) (x : Word) : Prop where
  valid : QEDGraph.Valid g
  size : g.size = n
  sources : g.incoming.length = f
  external : g.externalPhotons.length = p
  word : WellFormed (3*n) (2*f+p) x
  start : ∀ i v, g.incoming[i]? = some v → x[3*v]? = some (3*n+i)
  next : ∀ v < n, x[3*v+1]? = some (target n 0 f (g.succ v))
  photon : ∀ v < n, x[3*v+2]? = some (target n 2 (2*f) (g.mate v))

structure Lift (σ : List Nat) (m : Move (3*n)) : Prop where
  perm : σ.Perm (List.range n)
  even : m.negative = false
  triple : ∀ v < n, ∀ k < 3, m.push (3*v+k) = 3*port σ v+k

private theorem target_inj {s b v w : Nat} (hs : s < 3)
    (eq : target n s b v = target n s b w) : v = w := by
  unfold target at eq
  split at eq <;> split at eq <;> omega

variable {m : Move (3*n)}

private theorem fixed_target (a : Lift σ m) {s : Nat} (hs : s < 3) (b v : Nat) :
    m.push (target n s b v) = target n s b (port σ v) := by
  unfold target
  by_cases hv : v < n
  · rw [ite_eq_left hv, ite_eq_left ((port_lt a.perm).mpr hv), a.triple v hv s hs]
  · rw [ite_eq_right hv, port_of_le a.perm (Nat.le_of_not_lt hv), ite_eq_right hv,
      m.fixed _ (by omega)]

private theorem forward (a : Lift σ m) (u : Shows n f p g x) (t : Shows n f p h y)
    (iso : Iso σ g h) (i : Nat) :
    y[m.push i]? = x[i]?.map m.push := by
  have next (v : Nat) (hv : v < n) :
      y[m.push (3*v+1)]? = x[3*v+1]?.map m.push := by
    rw [a.triple _ hv _ (by decide), u.next _ hv, t.next _ ((port_lt a.perm).mpr hv),
      iso.next _ (u.size.symm ▸ hv), Option.map_some, fixed_target a (by decide)]
  have incoming (v : Nat) (hv : v < n) :
      y[m.push (3*v)]? = x[3*v]?.map m.push := by
    have mem : v ∈ g.incoming ++ g.next :=
      u.valid.fermions.mem_iff.mpr (List.mem_range.mpr (by rw [u.size]; omega))
    rcases List.mem_append.mp mem with left | right
    · obtain ⟨j, hit⟩ := List.mem_iff_getElem?.mp left
      have moved : h.incoming[j]? = some (port σ v) := by
        rw [iso.incoming, List.getElem?_map, hit]; rfl
      have at0 := a.triple _ hv 0 (by decide)
      rw [u.start _ _ hit, show m.push (3*v) = 3*port σ v from at0, t.start _ _ moved,
        Option.map_some, m.fixed _ (by omega)]
    · rw [next_eq] at right
      obtain ⟨w, hw, he⟩ := List.mem_map.mp right
      have hw' : w < n := u.size ▸ List.mem_range.mp hw
      have hit : x[3*w+1]? = some (3*v) := by
        rw [u.next _ hw', he, target, ite_eq_left hv, Nat.add_zero]
      have moved := next w hw'
      rw [hit, Option.map_some] at moved
      have reverse := (u.word.paired _ _ (by omega) hit).2
      have rev' := (t.word.paired _ _ ((m.push_lt (Nat.le_refl _)).mpr (by omega)) moved).2
      rw [reverse, rev', Option.map_some]
  by_cases hi : i < 3*n
  · let v := i / 3
    have hv : v < n := by unfold v; omega
    rcases (show i = 3*v ∨ i = 3*v+1 ∨ i = 3*v+2 by unfold v; omega) with z | z | z
    · rw [z]; exact incoming v hv
    · rw [z]; exact next v hv
    · rw [z, a.triple _ hv _ (by decide), u.photon _ hv, t.photon _ ((port_lt a.perm).mpr hv),
        iso.photon _ (u.size.symm ▸ hv), Option.map_some, fixed_target a (by decide)]
  · rw [m.fixed _ (by omega), List.getElem?_eq_none (by rw [t.word.valid.1]; omega),
      List.getElem?_eq_none (by rw [u.word.valid.1]; omega), Option.map_none]

private theorem reflect (a : Lift σ m) (u : Shows n f p g x) (t : Shows n f p h y)
    (maps : m.Maps x y) : Iso σ g h := by
  refine ⟨u.size.symm ▸ a.perm, t.size.trans u.size.symm,
    t.valid.lengths.trans (t.size.trans (u.size.symm.trans u.valid.lengths.symm)), ?_, ?_, ?_⟩
  · refine List.ext_getElem (by rw [List.length_map, u.sources, t.sources]) ?_
    intro i hi hj
    rw [List.getElem_map]
    have hi' : i < g.incoming.length := by simpa using hj
    have bound : g.incoming[i] < n := u.size ▸ u.valid.starts _ (List.getElem_mem hi')
    have pos := (maps _ _).mpr (u.start _ _ (List.getElem?_eq_getElem hi'))
    have at0 := a.triple _ bound 0 (by decide)
    rw [show m.push (3*g.incoming[i]) = 3*port σ g.incoming[i] from at0,
        m.fixed _ (by omega)] at pos
    obtain ⟨_, _, unique⟩ := t.word.external i (by rw [t.sources] at hi; omega)
    have eq := (unique _ (t.start _ _ (List.getElem?_eq_getElem hi))).trans (unique _ pos).symm
    omega
  · intro v hv
    rw [u.size] at hv
    have b := (maps _ _).mpr (u.next v hv)
    rw [a.triple _ hv _ (by decide), t.next _ ((port_lt a.perm).mpr hv),
        fixed_target a (by decide)] at b
    exact target_inj (by decide) (Option.some.inj b)
  · intro v hv
    rw [u.size] at hv
    have b := (maps _ _).mpr (u.photon v hv)
    rw [a.triple _ hv _ (by decide), t.photon _ ((port_lt a.perm).mpr hv),
        fixed_target a (by decide)] at b
    exact target_inj (by decide) (Option.some.inj b)

/-- A full equivalence on transported words, including the sign of the
vertex move. It also applies with the same word on both sides. -/
theorem network_iff (a : Lift σ m) (u : Shows n f p g x) (t : Shows n f p h y) :
    (m.compile (2*f+p)).step (x, false) = (y, false) ↔ Iso σ g h := by
  rw [m.step_iff u.word.valid, Move.transports_iff]
  constructor
  · exact fun b => reflect a u t b.1
  · intro iso
    refine ⟨fun i j => ?_, a.even⟩
    rw [forward a u t iso, Option.map_eq_some_iff]
    exact ⟨fun ⟨_, hit, eq⟩ => m.injective eq ▸ hit, fun hit => ⟨_, hit, rfl⟩⟩

end Canon.QEDPorts
