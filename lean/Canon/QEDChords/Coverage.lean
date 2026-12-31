import Canon.QEDChords.Enumerate
import Canon.QEDCoverage

/-!
# Exhaustiveness of the general one-cycle replay

There are p+1 named external photons, no open lines and c+1 loops.
The rooted tables occur only in the proof. The checker evaluates the
attached matching recurrence and stores the usual canonical graph keys.
-/

namespace Canon.QEDReplay

open QEDGraph QEDBatch QEDChords

def oneCount (p c : Nat) (b : Bool) : Nat :=
  if b = true → (2*c+p+1) % 2 = 0 then (QEDCounts.photons (2*c+p) p).toNat else 0

/-- Even the 1PI cut needs no further reduction of this atlas. -/
def oneTables (p c : Nat) (b : Bool) : List Graph :=
  if b = true → (2*c+p+1) % 2 = 0 then tables (2*c+p) p else []

/-- Exactly the rooted keys, once each, and coverage stated directly on
the caller's graph model, in any vertex numbering. -/
theorem accepted_one_complete {p c : Nat} {proper b : Bool} {t : Seen} {rs : List Row}
    (ok : run (test ⟨0, p+1, c+1, proper, .one b⟩) ∅ rs = some t)
    (count : t.size = oneCount p c b) :
    (rs.map key).Perm (oneTables p c b) ∧
    ∀ g, Diagram g → (Matches ⟨0, p+1, c+1, proper, .one b⟩ g ↔
      ∃ r ∈ rs, Same r.input g) := by
  have incl (g : Graph) (d : Diagram g) (m : Matches ⟨0, p+1, c+1, proper, .one b⟩ g) :
      least g ∈ oneTables p c b := by
    obtain ⟨src, names, loops, _, keep⟩ := m
    change g.incoming.length = 0 at src
    change g.externalPhotons.length = p+1 at names
    change (classify g).loops = c+1 at loops
    obtain ⟨k, cycles, parity⟩ := Rule.one_iff.mp keep
    have single : Single g := ⟨d.toValid, List.length_eq_zero_iff.mp src, by simp [cycles]⟩
    have rank := QEDCoverage.rank d.toValid (by omega)
    have size : g.size = 2*c+p+1 := by omega
    have full := congrArg Class.cycles (single.classification (by omega))
    change (classify g).cycles = [g.size] at full
    have len := List.singleton_inj.mp (cycles.symm.trans full)
    rw [len, size] at parity
    rw [oneTables, ite_eq_left parity, mem_tables]
    exact single.rooted size names
  have bound (r : Row) (good : Good (test ⟨0, p+1, c+1, proper, .one b⟩) r) :
      key r ∈ oneTables p c b := by
    obtain ⟨_, hc, pass⟩ := good
    exact incl _ (canonicalise_eq hc).1 (test_iff.mp pass).1
  have size : t.size = (oneTables p c b).length := by
    rw [count, oneCount, oneTables]
    split <;> simp [tables_length]
  have all := covers _ ok _ bound size
  obtain ⟨good, distinct, _⟩ := sound _ ok
  have rows := (accepted ok).1
  have nd : (rs.map key).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine distinct.imp_of_mem fun {x y} hx hy ne eq => ne ?_
    exact (least_eq_iff (rows x hx).choose_spec.1 (rows y hy).choose_spec.1).mp eq
  have atlas : (oneTables p c b).Nodup := by
    unfold oneTables
    split
    · exact tables_nodup ..
    · exact List.nodup_nil
  constructor
  · refine (List.perm_ext_iff_of_nodup nd atlas).mpr fun g => ⟨?_, fun h => all h⟩
    intro mem
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
    exact bound r (good r hr)
  intro g d
  constructor
  · intro m
    obtain ⟨r, hr, eq⟩ := List.mem_map.mp (all (incl _ d m))
    exact ⟨r, hr, (least_eq_iff (rows r hr).choose_spec.1 d).mp eq⟩
  · rintro ⟨r, hr, σ, iso⟩
    obtain ⟨_, a, m, _⟩ := rows r hr
    unfold Matches
    rw [classify_eq a.toValid d.toValid iso, names_eq d.toValid a.toValid ⟨_, iso.symm⟩,
      iso.incoming, List.length_map]
    exact m

end Canon.QEDReplay
