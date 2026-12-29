import Canon.PairVerify
import Canon.Tokens

/-! Paired wiring inputs use the same integer grammar as signed actions. -/

namespace Canon.PairCheck
open Tokens

def isWiring (text : String) : Bool :=
  ((text.split protocolSpace).find? fun token => !token.isEmpty) == some "wiring-v1".toSlice

def parseWiring (text : String) : Except String (Nat × List Nat) :=
  parseAll (do
    expect "wiring-v1"
    let n ← natural "pair count"
    let xs ← readMany (natural "right port") (2 * n)
    return (n, xs)) text

def parseProof (n : Nat) (text : String) : Except String Claim :=
  parseAll (do
    expect "paired-v1"
    expect "parts"
    let count ← natural "component count"
    let parts ← readMany (natural "cycle half-length") count
    expect "result"
    let sign ← resultSign
    let image ← readMany (natural "image port") (2 * n)
    expect "positions"
    let positions ← readMany (natural "left pullback") (2 * n)
    expect "labels"
    let labels ← readMany (natural "right pushforward") (2 * n)
    expect "stabiliser"
    let stabiliser ← natural "stabiliser order"
    expect "orbit"
    let orbit ← natural "orbit size"
    return { parts, image, positions, labels, sign, stabiliser, orbit }) text

end Canon.PairCheck
