import FreeVerified
import Lean.Data.Json
open BM.Table BM.Table.Free

private abbrev Columns := List (List Nat)

private def probe (raw : String) : Except String String := do
  let (v,x,y,s,t,e) ← (Lean.fromJson? (← Lean.Json.parse raw) :
    Except String (Columns × Columns × Columns × List Nat × List Nat × Guard.Pairs.Evidence))
  let h := height v
  let p := ofList h v
  let a := ofList h x
  let c := ofList h y
  if p.toList != v || a.toList != x || c.toList != y then
    throw "bad input shape"
  return (Lean.toJson ((tryBounds p a c s t e).map (fun q => q.toList))).compress

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match probe line.trimAscii.toString with
    | .ok value => output.putStrLn value
    | .error msg => throw (IO.userError msg)
