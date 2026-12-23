import FreeEnvelope
import Lean.Data.Json
open BM.Table BM.Table.Free

private abbrev Columns := List (List Nat)

private def probe (raw : String) : Except String String := do
  let v ← (Lean.fromJson? (← Lean.Json.parse raw) : Except String Columns)
  let p := ofList (height v) v
  if p.toList != v then throw "bad input shape"
  return (Lean.toJson ((floor p).toList,(ceiling p).toList,
    (tryEnvelope p).map (fun q => q.toList))).compress

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match probe line.trimAscii.toString with
    | .ok value => output.putStrLn value
    | .error msg => throw (IO.userError msg)
