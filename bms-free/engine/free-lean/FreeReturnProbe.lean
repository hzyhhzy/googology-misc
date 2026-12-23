import FreeReturnCheck
import Lean.Data.Json
open BM.Table BM.Table.Free.Return

private abbrev Columns := List (List Nat)

private def probe (raw : String) : Except String String := do
  let (x,y,t,d) ← (Lean.fromJson? (← Lean.Json.parse raw) :
    Except String (Columns × Columns × List Nat × List Nat))
  let h := height y
  let a := ofList h x
  let b := ofList h y
  let f := fun i => t[i]?.getD 0
  let D := fun i => d[i]?.getD 0
  return (Lean.toJson (a.toList == x && b.toList == y && t.length == a.n+1 &&
    d.length == a.n+1 && decide (accept a b f D))).compress

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match probe line.trimAscii.toString with
    | .ok value => output.putStrLn value
    | .error msg => throw (IO.userError msg)
