import FreeDemoteCert
import Lean.Data.Json
open BM.Table BM.Table.Free.Demotion

private abbrev Columns := List (List Nat)

private def probe (raw : String) : Except String String := do
  let (a,b,l,d) ← (Lean.fromJson? (← Lean.Json.parse raw) :
    Except String (Columns × Columns × Pairs × Pairs))
  let r := height a - 1
  let p := ofList (r+1) a
  let q := ofList (r+1) b
  return (Lean.toJson (p.toList == a && q.toList == b && decide (test p q l d))).compress

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match probe line.trimAscii.toString with
    | .ok value => output.putStrLn value
    | .error msg => throw (IO.userError msg)
