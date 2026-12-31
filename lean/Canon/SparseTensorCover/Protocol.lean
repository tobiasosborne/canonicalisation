import Canon.SparseTensorCover.Written
import Canon.SparseCoverage.Protocol
import Canon.TensorProtocol

namespace Canon.Sparse.TensorCover
open Tokens

/-- Dimensions and signed move membership come from the caller's tensor.
The remainder of the proof uses the unchanged graph coverage grammar. -/
def parse (x : Tensor.Term) (text : String) : Except String (Proof x) := parseAll (do
  expect "sparse-tensor-cover-v1"
  expect "sign"
  let sign ← resultSign
  expect "order"
  let order ← natural "signed stabiliser order"
  expect "word"
  let word ← readMany (natural "label") x.frame.n
  if h : validInput x.frame.n x.frame.m word [] then
    expect "transport"
    let transport ← cosetElement x.frame.n x.frame.m
    expect "fixers"
    let fixers ← readMany (cosetElement x.frame.n x.frame.m) (← natural "fixer count")
    let rest ← get
    set ([] : List String.Slice)
    let cover ← ofExcept (Coverage.parse (String.intercalate " " (rest.map (·.toString))))
    return ⟨cover, ⟨word, (validInput_iff.mp h).1⟩, transport, fixers, order, sign⟩
  else throw "invalid tensor output word") text

end Canon.Sparse.TensorCover
