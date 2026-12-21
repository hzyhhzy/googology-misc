import ParenVerified
import Lean.Data.Json

/-! The line protocol is used by compare.py. This driver is not part of the proof.
Send one JSON array of columns per line. A rejected table returns null, a
successful conversion returns both parents and levels. -/
open BM.Table

private def outputFor (raw : String) : Except String String := do
  let a ← (Lean.fromJson? (← Lean.Json.parse raw) : Except String (List (List Nat)))
  let result := (Parents.convert (height a) a.length (cells a)).map fun q =>
    [q.display .parents, q.display .numbers]
  return (Lean.toJson result).compress

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match outputFor line.trimAscii.toString with
    | .ok value => output.putStrLn value
    | .error msg => throw (IO.userError msg)
    output.flush
