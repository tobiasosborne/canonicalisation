import Canon.Quartic.OrdinaryAtlas
import Canon.Quartic.Replay

/-!
# Streaming replay of ordinary basis files

Each line holds the degree, the upper triangle, the symmetry order, the
dimension and one binary word per basis element, as printed by the generator
command `ordinary-basis`. The loop is the one for compact files.

`accepted` is the statement about the lines of a file. The loop that reads
them and joins the batches is not covered by a theorem.
-/

namespace Canon.Quartic.Ordinary

open Canon.QuarticCheck
open Canon.Quartic.Compact (numbers natural checkLines stream)

/-- Read a row whose length agrees with its degree and dimension. -/
def parse (n : Nat) (line : String) : Option Claim := do
  let xs ← (← numbers line).toList.mapM natural
  let k := n * (n + 1) / 2
  match xs.take (k + 3), xs.drop (k + 1) with
  | degree :: head, order :: dim :: masks =>
    guard (head.length == k + 2 && masks.length == dim)
    return ⟨⟨degree, head.take k, order, dim⟩, masks⟩
  | _, _ => none

/-- Parse and check one line. -/
def checkLine (n : Nat) (line : String) : Except String Entry :=
  match parse n line with
  | none => .error "malformed basis row"
  | some c =>
    match checkRow n c.graph c.masks with
    | none => .error "invalid basis row"
    | some e => .ok e

theorem checkLines_sound {n k : Nat} {lines : List String} {es : List Entry}
    (h : checkLines (checkLine n) k lines = .ok es) :
    ∃ cs, lines.mapM (parse n) = some cs ∧ checkRows n cs = some es := by
  induction lines generalizing es k with
  | nil => cases h; exact ⟨[], rfl, rfl⟩
  | cons line lines ih =>
    rw [checkLines] at h
    split at h
    · cases h
    · rename_i e hx
      split at h
      · cases h
      · rename_i es' hs
        cases h
        obtain ⟨cs, hc, ok⟩ := ih hs
        rw [checkLine] at hx
        split at hx
        · cases hx
        · rename_i c hp
          split at hx
          · cases hx
          · rename_i e' he
            cases hx
            exact ⟨c :: cs, by simp [List.mapM_cons, hp, hc], by simp only [checkRows, he, ok]⟩

/-- If every line passes and the entries are complete, then the parsed claims
give a basis of single contractions in degree `n`. -/
theorem accepted {n k : Nat} {lines : List String} {es : List Entry}
    (h : checkLines (checkLine n) k lines = .ok es) (ok : complete n es = true) :
    ∃ cs, lines.mapM (parse n) = some cs ∧ ∃ M, Complete (n := n) cs M := by
  obtain ⟨cs, hc, rows⟩ := checkLines_sound h
  exact ⟨cs, hc, complete_sound rows ok⟩

def replay (args : List String) : IO UInt32 := stream "quartic-ordinary" checkLine args

end Canon.Quartic.Ordinary
