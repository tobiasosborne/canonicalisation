import Canon.Covariant.Geometry

/-! Marked-source input for nondual contractions with full commutators. -/
namespace Canon.Covariant
open Tokens

private def word (marked : Bool) : Parser Word := do
  let k ← natural "factor count"
  unless 1 ≤ k ∧ k ≤ 8 do throw "expected one to eight curvature factors"
  let w ← readMany (do
    let n ← natural "number of slots"
    unless 4 ≤ n ∧ n ≤ 32 do throw "invalid factor length"
    readMany (natural "index name") n) k
  let xs := w.flatten
  unless xs.length ≤ 32 do throw "more than 32 slots"
  for i in xs do
    unless i < 16 do throw "dummy name out of range"
    unless (marked && i ≥ 14) || xs.count i == 2 do throw "unpaired index"
  if marked then
    unless xs.count 14 == 5 && xs.count 15 == 5 do throw "expected two sets of five marks"
  return w

private def marked (i : Nat) (m : Mark) : Parser Source := do
  let w ← word false
  let some t := w[i]? | throw "factor outside word"
  return .marked m t (w.eraseIdx i)

private def source (stage : Nat) : Parser Source := do
  match stage with
  | 0 =>
    expect "cyclic"
    marked (← natural "factor") .cyclic
  | 1 =>
    expect "bianchi"
    let i ← natural "factor"
    let b ← natural "pair"
    unless b < 2 do throw "invalid pair"
    marked i (.bianchi (b == 1))
  | 2 =>
    expect "commute"
    let i ← natural "factor"
    marked i (.commute (← natural "position"))
  | _ =>
    expect "dimension"
    expect "4"
    return .four (← word true)

def parse (text : String) : Except String Problem :=
  parseAll (do
    expect "covariant-v1"
    let n ← natural "column count"
    let k ← natural "stage count"
    unless k = 3 ∨ k = 4 do throw "expected three or four stages"
    let columns ← readMany (expect "column" *> word false) n
    let stages ← (List.range k).mapM fun i => do
      expect "stage"
      let len ← natural "row count"
      readMany (source i) len
    return ⟨columns, stages⟩) text

def parseQueries (text : String) : Except String (List Expression) :=
  parseAll (do
    expect "covariant-queries-v1"
    let count ← natural "query count"
    readMany (do
      expect "query"
      let len ← natural "term count"
      readMany (do
        let some q := Linear.rational (← nextToken "coefficient").toString
          | throw "invalid nonzero coefficient"
        return (← word false,q)) len) count) text

def projectMany (p : Problem) (xs : List Expression) : Option (List Linear.Row) := do
  let d ← register ∅ p.columns.zipIdx
  xs.mapM (terms d)

theorem project_many {p : Problem} {xs : List Expression} {rs : List Linear.Row}
    (ok : projectMany p xs = some rs) :
    xs.mapM (project p) = some rs := by
  obtain ⟨d,hd,h⟩ := Option.bind_eq_some_iff.mp ok
  have eq : project p = terms d := by
    funext x
    rw [project,hd]
    rfl
  rw [eq]
  exact h

/-- Exact meanings of a batch, in order, at the raw-word level. -/
inductive Answers (p : Problem) : List Expression → List Linear.Answer → Prop
  | nil : Answers p [] []
  | equal {x xs u as} (yes : ∀ f, Formal p f → value f x = 0)
      (rest : Answers p xs as) : Answers p (x :: xs) (.equal u :: as)
  | different {x xs u as} (no : ∃ f, Formal p f ∧ value f x = 1)
      (rest : Answers p xs as) : Answers p (x :: xs) (.different u :: as)

theorem answers {p : Problem} {sys : Linear.System}
    {xs : List Expression} {rs : List Linear.Row} {as : List Linear.Answer}
    (ok : reconstruct p = some sys) (qs : projectMany p xs = some rs)
    (accepted : Linear.Answer.batch sys.stages.flatten rs as) :
    Answers p xs as := by
  have zero : project p [] = some [] := by
    obtain ⟨d,hd,_⟩ := Option.bind_eq_some_iff.mp ok
    rw [project,hd]; rfl
  have proj := project_many qs
  clear qs
  induction xs generalizing rs as with
  | nil =>
    rw [List.mapM_nil] at proj
    obtain rfl := Option.some.inj proj
    cases as with
    | nil => exact .nil
    | cons => contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at proj
    obtain ⟨r,hr,rest⟩ := Option.bind_eq_some_iff.mp proj
    obtain ⟨vs,hv,out⟩ := Option.bind_eq_some_iff.mp rest
    obtain rfl := Option.some.inj out
    cases as with
    | nil => contradiction
    | cons a as =>
      rw [Linear.Answer.batch,Bool.and_eq_true] at accepted
      have tail := ih accepted.2 hv
      cases a with
      | equal u => exact .equal (equal (u := u) ok hr zero accepted.1) tail
      | different u =>
        obtain ⟨f,h,e⟩ := different (u := u) ok hr zero accepted.1
        exact .different ⟨f,h,by rw [show value f [] = 0 from rfl] at e; grind⟩ tail

/-- Values of the actual free columns in ascending order. The matrix
specifies the rows whose rank will be checked. The evaluator's seeds
identify the metrics to which the semantic hypothesis refers. -/
def parseSamples (ids : List Nat) (text : String) :
    Except String (Int × List Linear.Residues.Vec) :=
  parseAll (do
    expect "evaluations-v1"
    let m ← natural "modulus"
    let d ← natural "sample count"
    unless d == ids.length do throw "sample count differs from dimension"
    expect "columns"
    for i in ids do
      unless (← natural "column") == i do throw "sample columns differ from basis"
    let rows ← (List.range d).mapM fun j => do
      expect "sample"
      unless (← natural "seed") == 100 + j do throw "unexpected sample seed"
      let xs ← (List.range d).mapM fun i => do
        let a ← natural "residue"
        unless a < m do throw "residue out of range"
        return (i,(a : Int))
      return xs.filter (fun t => t.2 != 0)
    return ((m : Int),rows)) text

end Canon.Covariant
