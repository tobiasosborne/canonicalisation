import Canon.BuildChain
import Canon.Coset

/-!
# Compact chain witnesses

A straight-line program supplies strong generators in the original group.
Each orbit tree uses a prefix of that list. Check the suffix first and sift
every Schreier correction through it. Finally sift every original generator.
-/

namespace Canon.ChainProof

open Chain Composition
open Schreier (Generated steps generators)

structure Op where
  divide : Bool
  left : Nat
  right : Nat
  deriving Repr

structure Layer (P : Type) where
  base : P
  width : Nat
  edges : List (Nat × Nat)
  deriving Repr

structure Proof (P : Type) where
  program : List Op
  strong : List Nat
  layers : List (Layer P)
  deriving Repr

variable {G P : Type} {K : Group G} {A : RightAction K P} {S D : List G}
  {out : Array G} {f : G → G} {ls : List (Level G P)} {pr : Proof P}

/-- Materialise function-valued permutations after each product to avoid
exponential re-evaluation of a repeated square. -/
def execute (K : Group G) (f : G → G) : Array G → List Op → Option (Array G)
  | acc, [] => some acc
  | acc, op :: ops =>
    acc[op.left]?.bind fun a => acc[op.right]?.bind fun b =>
      execute K f (acc.push (f (K.mul a (if op.divide then K.inv b else b)))) ops

theorem execute_sound (norm : ∀ g, f g = g) {ops : List Op} {acc : Array G}
    (init : ∀ g ∈ acc, Generated K S g)
    (run : execute K f acc ops = some out) :
    ∀ g ∈ out, Generated K S g := by
  induction ops generalizing acc with
  | nil => cases run; exact init
  | cons op ops ih =>
    rw [execute, Option.bind_eq_some_iff] at run
    obtain ⟨a, ha, step⟩ := run
    obtain ⟨b, hb, rest⟩ := Option.bind_eq_some_iff.mp step
    refine ih ?_ rest
    intro g hg
    rcases Array.mem_push.mp hg with old | rfl
    · exact init g old
    · rw [norm]
      have mem := init b (Array.mem_of_getElem? hb)
      exact .mul (init a (Array.mem_of_getElem? ha)) (by split; exact .inv mem; exact mem)

def select (acc : Array G) : List Nat → Option (List G)
  | [] => some []
  | i :: ids => acc[i]?.bind fun a => (select acc ids).map (a :: ·)

theorem select_sound {ids : List Nat} (ok : select out ids = some D) :
    ∀ g ∈ D, g ∈ out := by
  induction ids generalizing D with
  | nil => cases ok; simp
  | cons i ids ih =>
    rw [select, Option.bind_eq_some_iff] at ok
    obtain ⟨g, hg, rest⟩ := ok
    obtain ⟨ds, success, rfl⟩ := Option.map_eq_some_iff.mp rest
    exact List.forall_mem_cons.mpr ⟨Array.mem_of_getElem? hg, ih success⟩

def active (D : List G) : List (Layer P) → List G
  | [] => []
  | l :: _ => D.take l.width

theorem active_subset (D : List G) (layers : List (Layer P)) : active D layers ⊆ D := by
  cases layers with
  | nil => exact List.nil_subset _
  | cons => exact List.take_subset _ _

variable [DecidableEq G] [DecidableEq P]

def layers (A : RightAction K P) : List G → List (Layer P) → Option (List (Level G P))
  | _, [] => some []
  | D, l :: tail =>
    let U := D.take l.width
    if l.width ≤ D.length ∧ l.edges ≠ [] then
      (checkOrbit (steps A U) l.base l.edges).bind fun ys =>
      (layers A U tail).bind fun ls =>
        let rs := BuildChain.representatives K U l.edges
        let t := BuildChain.lookup K ys rs
        if (active U tail).all (fun g => decide (A.act l.base g = l.base)) &&
            (generators A U ys t).all (sift A ls)
        then some (⟨l.base, rs.toList⟩ :: ls)
        else none
    else none

theorem layers_sound {cs : List (Layer P)} (ok : layers A D cs = some ls) :
    Valid A (Generated K (active D cs)) ls := by
  induction cs generalizing D ls with
  | nil =>
    cases ok
    refine .nil ?_
    intro g hg
    exact Coset.generated_le (H := fun a => a = K.one)
      ⟨rfl, by rintro _ _ rfl rfl; exact K.one_mul _, by
        rintro _ rfl
        exact (K.mul_one _).symm.trans (K.inv_mul _)⟩ (by simp [active]) hg
  | cons l tail ih =>
    simp only [layers] at ok
    split at ok
    · obtain ⟨ys, orbit, step⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨rest, built, pass⟩ := Option.bind_eq_some_iff.mp step
      split at pass
      · rename_i checks
        cases pass
        obtain ⟨fixed, sifts⟩ := Bool.and_eq_true_iff.mp checks
        let U := D.take l.width
        let J := active U tail
        have sub := Coset.generated_subgroup K U
        have inside : ∀ g, Generated K J g → stabiliser A (Generated K U) l.base g := by
          intro g hg
          exact Coset.generated_le (sub.stabiliser A l.base)
            (fun d hd => ⟨.gen (active_subset U tail hd),
              show A.act l.base d = l.base from of_decide_eq_true (List.all_eq_true.mp fixed _ hd)⟩) hg
        have ex := Schreier.checked_orbit orbit
        obtain ⟨ht, reps⟩ := BuildChain.representatives_spec orbit
        rw [reps]
        have trans := Transversal.of_orbit (A := A) (H := Generated K U) (b := l.base)
          (t := BuildChain.lookup K ys (BuildChain.representatives K U l.edges))
          (checkOrbit_exact orbit).1 (fun y hy => ht.entry y ((ex y).mp hy))
          (fun g hg => (ex _).mpr ⟨g, hg, rfl⟩)
        refine (ih built).cons_of_sifts (Coset.generated_subgroup K J)
          trans inside ?_ sifts
        intro F sf incl g hg
        exact Coset.generated_le sf incl ((Schreier.generators_exact ht ex g).mpr hg)
      · contradiction
    · contradiction

/-- Subgroup equality is checked in both directions. -/
def certify (A : RightAction K P) (f : G → G) (S : List G) (pr : Proof P) :
    Option (List (Level G P)) :=
  (execute K f (K.one :: S).toArray pr.program).bind fun acc =>
  (select acc pr.strong).bind fun D =>
  (layers A D pr.layers).bind fun ls =>
    if decide (pr.layers.map Layer.base).Nodup && S.all (sift A ls) then some ls else none

theorem certify_valid (norm : ∀ g, f g = g) (ok : certify A f S pr = some ls) :
    Valid A (Generated K S) ls := by
  obtain ⟨acc, run, next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨D, chose, next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨chain, built, pass⟩ := Option.bind_eq_some_iff.mp next
  split at pass
  · rename_i checks
    cases pass
    have mem : ∀ g ∈ acc, Generated K S g := execute_sound norm
      (by
        simp only [List.mem_toArray, List.forall_mem_cons]
        exact ⟨.one, fun _ hg => .gen hg⟩) run
    have valid := layers_sound built
    have sub := Coset.generated_subgroup K (active D pr.layers)
    have eq : Generated K (active D pr.layers) = Generated K S := by
      funext g
      apply propext
      constructor
      · exact Coset.generated_le (Coset.generated_subgroup K S)
          (fun d hd => mem d (select_sound chose d (active_subset D pr.layers hd)))
      · exact Coset.generated_le sub (fun d hd => (valid.sift_iff sub d).mp
          (List.all_eq_true.mp (Bool.and_eq_true_iff.mp checks).2 d hd))
    exact eq ▸ valid
  · contradiction

end Canon.ChainProof
