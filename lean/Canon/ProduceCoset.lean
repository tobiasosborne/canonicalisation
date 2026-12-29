import Canon.Coset

/-!
# A complete reference producer for the coset verifier

Expand all branches unless every remaining representative fixes the image.
Select the least of the visited images, then replay. No separate search
for a sign, stabiliser, witness or group listing is needed.
-/

namespace Canon.Coset

open Composition Chain

variable {G P X : Type} {K : Group G} {B : RightAction K P} {A : RightAction K X}
  {H : G → Prop} {ls : List (Level G P)} {x c : X} {t : G}
  {rows : List (Row G X)} {seen table : List (Nat × G)}

section Trace

variable [DecidableEq X]

def postorder (A : RightAction K X) (x : X) :
    List (Level G P) → Nat → G → List (Row G X)
  | [], i, t => [⟨i, t, .collapse⟩]
  | L :: ds, i, t =>
    let y := A.act x t
    if (reps (L :: ds)).all (fun d => decide (A.act y d = y)) then
      [⟨i, t, .collapse⟩]
    else
      (L.reps.flatMap (fun r => postorder A x ds (i+1) (K.mul t (K.inv r)))) ++
        [⟨i, t, .split⟩]

theorem postorder_ne_nil (A : RightAction K X) (x : X) (ds : List (Level G P))
    (i : Nat) (t : G) : postorder A x ds i t ≠ [] := by
  cases ds <;> simp [postorder]
  split <;> simp

end Trace

section Replay

variable [DecidableEq G] [DecidableEq P] [DecidableEq X] [LE X] [DecidableLE X]
  {bound : List G → X → X → Bool}

private theorem replay_append (us vs : List (Row G X)) :
    replay B A ls bound x c seen (us ++ vs) =
      (replay B A ls bound x c seen us).bind (fun ts => replay B A ls bound x c ts vs) := by
  induction us generalizing seen with
  | nil => rfl
  | cons u us ih =>
    simp only [List.cons_append, replay]
    split
    · exact ih
    · rfl

private theorem replay_sifts (run : replay B A ls bound x c seen rows = some table) :
    ∀ row ∈ rows, sift B ls row.transport = true := by
  induction rows generalizing seen with
  | nil => simp
  | cons row rest ih =>
    simp only [replay, Bool.and_eq_true] at run
    split at run
    · rename_i pass
      exact List.forall_mem_cons.mpr ⟨pass.1.2, ih run⟩
    · contradiction

private theorem replay_many (rs : List G) (f : G → List (Row G X)) (key : G → Nat × G)
    (each : ∀ r ∈ rs, ∀ prev, ∃ ts, replay B A ls bound x c prev (f r) = some ts ∧
      prev ⊆ ts ∧ key r ∈ ts) :
    ∃ ts, replay B A ls bound x c seen (rs.flatMap f) = some ts ∧
      seen ⊆ ts ∧ ∀ r ∈ rs, key r ∈ ts := by
  induction rs generalizing seen with
  | nil => exact ⟨seen, rfl, List.Subset.refl _, by simp⟩
  | cons r rs ih =>
    obtain ⟨first, others⟩ := List.forall_mem_cons.mp each
    obtain ⟨mid, step, sub, hit⟩ := first seen
    obtain ⟨ts, run, ext, rest⟩ := ih (seen := mid) others
    rw [List.flatMap_cons, replay_append, step, Option.bind_some]
    exact ⟨ts, run, sub.trans ext, List.forall_mem_cons.mpr ⟨ext hit, rest⟩⟩

private theorem replay_postorder (S : IsSubgroup K H) (V : Valid B H ls)
    {ds : List (Level G P)} {i : Nat} (suffix : ls.drop i = ds) (depth : i ≤ ls.length)
    (ht : H t) (le : ∀ row ∈ postorder A x ds i t, c ≤ A.act x row.transport) :
    ∃ ts, replay B A ls bound x c seen (postorder A x ds i t) = some ts ∧
      seen ⊆ ts ∧ (i,t) ∈ ts := by
  induction ds generalizing i t seen with
  | nil =>
    have ge : c ≤ A.act x t := le _ List.mem_cons_self
    refine ⟨(i,t) :: seen, ?_, List.subset_cons_of_subset _ (List.Subset.refl _),
      List.mem_cons_self⟩
    simp [postorder, replay, depth, V.sift_complete S ht, checkRule, suffix, reps, ge]
  | cons L ds ih =>
    rw [postorder] at le ⊢
    dsimp only at le ⊢
    split
    · rename_i fixed
      rw [ite_eq_left fixed] at le
      have ge : c ≤ A.act x t := le _ List.mem_cons_self
      refine ⟨(i,t) :: seen, ?_, List.subset_cons_of_subset _ (List.Subset.refl _),
        List.mem_cons_self⟩
      simp only [replay, depth, V.sift_complete S ht, checkRule, suffix, ge, fixed,
        decide_true, Bool.and_true, ↓reduceIte]
    · rename_i moved
      rw [ite_eq_right moved, List.forall_mem_append, List.forall_mem_flatMap] at le
      have next : ls.drop (i+1) = ds := by
        rw [← List.drop_drop, suffix, List.drop_succ_cons, List.drop_zero]
      have dep : i + 1 ≤ ls.length := by
        have len := congrArg List.length suffix
        rw [List.length_drop, List.length_cons] at len
        omega
      have appear : L ∈ ls := List.mem_of_mem_drop (suffix ▸ List.mem_cons_self)
      let f := fun r => postorder A x ds (i+1) (K.mul t (K.inv r))
      let key := fun r => (i+1, K.mul t (K.inv r))
      obtain ⟨mid, run, sub, hit⟩ := replay_many (B := B) (ls := ls) (bound := bound)
        (A := A) (x := x) (c := c) (seen := seen) L.reps f key
        (fun r hr prev => ih (seen := prev) next dep
          (S.mul ht (S.inv (V.members L appear r hr))) (le.1 r hr))
      refine ⟨(i,t) :: mid, ?_, List.subset_cons_of_subset _ sub, List.mem_cons_self⟩
      rw [replay_append, run, Option.bind_some]
      simp only [replay, depth, V.sift_complete S ht, checkRule, suffix, List.all_eq_true,
        decide_eq_true_eq, Bool.and_eq_true, and_self, key] at hit ⊢
      simpa using hit

/-- Any least visited image, even at an internal vertex, is an admissible witness. -/
theorem verify_postorder (S : IsSubgroup K H) (V : Valid B H ls)
    (le : ∀ row ∈ postorder A x ls 0 K.one, c ≤ A.act x row.transport)
    {w : Row G X} (mem : w ∈ postorder A x ls 0 K.one) (hit : A.act x w.transport = c) :
    ∃ kept, verify B A ls bound x c w.transport (postorder A x ls 0 K.one) = some kept := by
  obtain ⟨ts, run, _, root⟩ := replay_postorder (seen := []) (bound := bound)
    S V (List.drop_zero (l := ls)) (Nat.zero_le _) S.one le
  have sifted := replay_sifts run w mem
  simp [verify, sifted, hit, run, root]

end Replay

structure Trace (G X : Type) where
  image : X
  transport : G
  rows : List (Row G X)

section Produce

variable [DecidableEq X] [LE X] [Min X] [Std.IsLinearOrder X] [Std.LawfulOrderMin X]

def produce (A : RightAction K X) (x : X) (ls : List (Level G P)) : Option (Trace G X) := do
  let rows := postorder A x ls 0 K.one
  let c ← (rows.map (fun row => A.act x row.transport)).min?
  let w ← rows.find? (fun row => decide (A.act x row.transport = c))
  return ⟨c, w.transport, rows⟩

theorem produce_complete [DecidableEq G] [DecidableEq P] [DecidableLE X]
    (S : IsSubgroup K H) (V : Valid B H ls) (bound : List G → X → X → Bool) (x : X)
    (A : RightAction K X) :
    ∃ tr kept, produce A x ls = some tr ∧
      verify B A ls bound x tr.image tr.transport tr.rows = some kept := by
  let rs := postorder A x ls 0 K.one
  let images := rs.map (fun row => A.act x row.transport)
  have ne : images ≠ [] := by
    simpa [images, rs] using postorder_ne_nil A x ls 0 K.one
  have minimum := List.min?_eq_some_min ne
  obtain ⟨attain, least⟩ := List.min?_eq_some_iff.mp minimum
  obtain ⟨w, hw, hit⟩ := List.mem_map.mp attain
  obtain ⟨u, found⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr
    (show ∃ r ∈ rs, decide (A.act x r.transport = images.min ne) = true from
      ⟨w, hw, decide_eq_true hit⟩))
  have good := List.find?_some found
  obtain ⟨kept, accepted⟩ := verify_postorder (bound := bound) S V
    (x := x) (A := A) (c := images.min ne)
    (fun r hr => least _ (List.mem_map_of_mem hr))
    (List.mem_of_find?_eq_some found) (of_decide_eq_true good)
  refine ⟨⟨images.min ne, u.transport, rs⟩, kept, ?_, accepted⟩
  unfold produce
  dsimp only [images, rs] at minimum found
  simp [minimum, found, rs, images]

end Produce
end Canon.Coset
