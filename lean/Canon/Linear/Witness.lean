import Canon.Linear.Check

/-!
# Small independent witnesses for individual queries

Neither test uses a quotient table, a pivot list or a basis dimension.
An equality cites original equations. A separating assignment must pass
*every* equation and evaluate the proposed difference to one.
-/
namespace Canon.Linear

def combine (S : Array Row) : Row → Option Row
  | [] => some []
  | t :: ts => do
    let r ← S[t.1]?
    let s ← combine S ts
    return merge (· + ·) (scale t.2 r) s

variable {S : List Row} {r s u v : Row}

theorem combined (ok : combine S.toArray u = some v) : Span S (eval v) := by
  induction u generalizing v with
  | nil => rw [combine] at ok; obtain rfl := Option.some.inj ok; exact .zero
  | cons t ts ih =>
    rw [combine, List.getElem?_toArray] at ok
    obtain ⟨r, hr, tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨s, hs, out⟩ := Option.bind_eq_some_iff.mp tail
    obtain rfl := Option.some.inj out
    refine Eq.mp (congrArg (Span S) ?_) (((Span.row (List.mem_of_getElem? hr)).smul t.2).add (ih hs))
    funext f
    rw [eval_merge, eval_scale]

def equal (S : List Row) (r s u : Row) : Bool :=
  match combine S.toArray u with
  | none => false
  | some v => merge (· + ·) v s == r

theorem equal_sound (ok : equal S r s u) : Equivalent S r s := by
  unfold equal at ok
  split at ok
  · contradiction
  · rename_i v e
    obtain rfl := eq_of_beq ok
    refine Eq.mp (congrArg (Span S) ?_) (combined e)
    funext f
    rw [eval_merge]
    grind

def assignment (u : Row) : Values :=
  let map := Std.HashMap.ofList u
  fun i => map[i]?.getD 0

def different (S : List Row) (r s u : Row) : Bool :=
  let f := assignment u
  eval r f - eval s f == 1 && S.all fun v => eval v f == 0

theorem different_sound (ok : different S r s u) :
    Models S (assignment u) ∧ ¬ Equivalent S r s := by
  simp only [different, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  refine ⟨ok.2, fun e => ?_⟩
  have z : eval r (assignment u) - eval s (assignment u) = 0 := Span.vanish e ok.2
  exact absurd (z.symm.trans ok.1) (by decide)

end Canon.Linear
