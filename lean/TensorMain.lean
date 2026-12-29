import Canon.TensorProtocol

open Canon

private def symbol : Sign → String
  | .positive => "+"
  | .negative => "-"
  | .zero => "0"

private def row (xs : List Nat) : String := String.intercalate " " (xs.map toString)

private def actionText (p : Problem) : IO Unit := do
  IO.println s!"action-v1 {p.n} {p.m} {p.generators.length}"
  IO.println (row p.input)
  for g in p.generators do
    let s := if g.negative then "-" else "+"
    IO.println (String.intercalate " " (s :: (g.positions ++ g.labels).map toString))

private def bit (b : Bool) : String := if b then "-" else "+"

/-- As for the Rust --canonical option the sign is returned separately
by the ordinary checker invocation. Even a zero has a structural key. -/
private def productText (x : Tensor.Term) : IO Unit := do
  IO.println "tensor-v1"
  IO.println s!"types {x.ctx.spaces.length}"
  for t in x.ctx.spaces do
    let metric := (t.metric.map bit).getD "0"
    IO.println s!"{metric} {t.pairs}"
  IO.println s!"kinds {x.ctx.kinds.length}"
  for k in x.ctx.kinds do
    let order := if k.ordered then "ordered" else "commuting"
    IO.println s!"{order} {bit k.odd} {row (k.slots.length :: k.slots ++ [k.moves.length])}"
    for g in k.moves do
      IO.println (String.intercalate " " (bit g.negative :: g.pull.map toString))
  IO.println s!"names {x.ctx.names.length}"
  for n in x.ctx.names do
    let usage := if n.fixed then "fixed" else "free"
    IO.println s!"{usage} {n.typeId}"
  IO.println s!"factors {x.factors.length}"
  for f in x.factors do IO.println (row (f.kind :: f.labels))

private def checked (file proof : String) : IO (Tensor.Term × Tensor.Result) := do
  let x ← IO.ofExcept (Tensor.parse (← IO.FS.readFile file))
  let q ← IO.ofExcept (parseCoset x.action.n x.action.m (← IO.FS.readFile proof))
  let some a := Tensor.check x q | throw (IO.userError "tensor verification failed")
  return (x,a)

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["--action",file] =>
      let x ← IO.ofExcept (Tensor.parse (← IO.FS.readFile file))
      actionText x.action
    | ["--canonical",file,proof] =>
      let (x,a) ← checked file proof
      productText (a.product x.ctx)
    | [file,proof] =>
      let (_,a) ← checked file proof
      let fields := [a.counts.groupOrder, a.counts.stabiliserOrder, a.kinds.length] ++
        a.kinds ++ [a.image.length] ++ a.image
      IO.println s!"verified {symbol a.sign} {row fields}"
    | _ => throw (IO.userError "usage: canon-tensor-check [--canonical] input.tensor proof.coset | --action input.tensor")
    return 0
  catch error =>
    IO.eprintln s!"canon-tensor-check: {error}"
    return 1
