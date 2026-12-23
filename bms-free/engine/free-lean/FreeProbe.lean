import ParenRead
import ParenOpen
import Lean.Data.Json
open BM.Table

private def probe (raw : String) : Except String String := do
  let (a,k,s) ← (Lean.fromJson? (← Lean.Json.parse raw) :
    Except String (List (List Nat) × Nat × Nat))
  let P := ofList (height a) a
  let result := [P.toList, (P.expand k).toList,
    (if s > 0 then P.turn.toList else []),
    (if s > 0 then (Parents.restart P s).toList else [])]
  return (Lean.toJson (P.markedB, result)).compress

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match probe line.trimAscii.toString with
    | .ok value => output.putStrLn value
    | .error msg => throw (IO.userError msg)
