import FreeGuardPairsCheck
import Lean.Data.Json
open BM.Table BM.Table.Free.Guard.Pairs

private abbrev Columns := List (List Nat)

private def probe (raw : String) : Except String String := do
  let (a,b,t,e) ← (Lean.fromJson? (← Lean.Json.parse raw) :
    Except String (Columns × Columns × List Nat × Evidence))
  let h := height b
  let p := ofList h a
  let q := ofList h b
  return (Lean.toJson (p.toList == a && q.toList == b && decide (accept p q t e))).compress

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match probe line.trimAscii.toString with
    | .ok value => output.putStrLn value
    | .error msg => throw (IO.userError msg)
