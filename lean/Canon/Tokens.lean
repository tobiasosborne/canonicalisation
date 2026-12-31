import Canon.Verify

namespace Canon.Tokens

abbrev Parser (α : Type) := StateT (List String.Slice) (Except String) α

def protocolSpace (c : Char) : Bool :=
  c == ' ' || c == '\n' || c == '\r' || c == '\t' || c == '\x0c'

def parseAll {α : Type} (parser : Parser α) (text : String) : Except String α := do
  let tokens := ((text.split protocolSpace).filter fun token => !token.isEmpty).toList
  let (value, rest) ← parser.run tokens
  if rest.isEmpty then pure value else throw "unexpected trailing tokens"

def nextToken (field : String) : Parser String.Slice := fun
  | [] => .error s!"missing {field}"
  | token :: rest => .ok (token, rest)

def expect (literal : String) : Parser Unit := do
  let token ← nextToken s!"'{literal}'"
  unless token == literal.toSlice do
    throw s!"expected '{literal}'"

/-- A single canonical ASCII numeral, for formats that forbid leading zeros. -/
def canonicalNat? (token : String) : Option Nat := do
  guard (token == "0" || !token.startsWith "0")
  guard (token.toSlice.all Char.isDigit)
  token.toNat?

def natural (field : String) : Parser Nat := do
  let token ← nextToken field
  -- Lean's decimal parser also accepts underscores.
  if token.all Char.isDigit then
    if let some value := token.toNat? then
      return value
  throw s!"expected {field} as ASCII decimal digits"

-- Each item consumes tokens, so a truncated list fails as soon as its input runs out.
def readMany {α : Type} (item : Parser α) (count : Nat) : Parser (List α) :=
  go count []
where
  go : Nat → List α → Parser (List α)
    | 0, items => fun tokens => .ok (items.reverse, tokens)
    | count + 1, items => fun tokens =>
      match item.run tokens with
      | .error error => .error error
      | .ok (value, rest) => go count (value :: items) rest

def generator (n m : Nat) : Parser Generator := do
  let negative ← match (← nextToken "generator sign").toString with
    | "+" => pure false
    | "-" => pure true
    | _ => throw "expected '+' or '-' for generator sign"
  let positions ← readMany (natural "position index") n
  let labels ← readMany (natural "label index") m
  return { negative, positions, labels }

def edge : Parser (Nat × Nat) := do
  let parent ← natural "edge parent index"
  let step ← natural "edge generator index"
  return (parent, step)

def resultSign : Parser Sign := do
  match (← nextToken "result sign").toString with
  | "+" => pure .positive
  | "-" => pure .negative
  | "0" => pure .zero
  | _ => throw "expected '+', '-' or '0' for result sign"

def readPath (name : String) : Parser (List Nat) := do
  expect name
  let count ← natural s!"{name} length"
  readMany (natural s!"{name} generator index") count

end Canon.Tokens
