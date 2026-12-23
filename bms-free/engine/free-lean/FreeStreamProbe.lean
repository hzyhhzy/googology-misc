import FreeStreamRank
import Lean.Data.Json
open BM.Table BM.Table.Free.RowLE

private def probe (raw : String) : Except String String := do
  let (a,b,d,l) ← (Lean.fromJson? (← Lean.Json.parse raw) :
    Except String (Plan × Plan × Plan × List Edge))
  let h := height a
  let p := ofList h a
  let q := ofList h b
  return (Lean.toJson (p.toList == a && q.toList == b && decide (Stream.check p q d l))).compress

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match probe line.trimAscii.toString with
    | .ok value => output.putStrLn value
    | .error msg => throw (IO.userError msg)
