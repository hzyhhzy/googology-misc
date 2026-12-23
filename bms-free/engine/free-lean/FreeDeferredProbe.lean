import FreeDeferredNorm
import Lean.Data.Json
open BM.Table BM.Table.Free

private abbrev Columns := List (List Nat)

private def probe (raw : String) : Except String String := do
  let v ← Lean.Json.parse raw
  if let .ok p := (Lean.fromJson? v : Except String Columns) then
    let b := ofList (height p) p
    if b.toList != p then throw "invalid target"
    return (Lean.toJson ((tryDeferred b).map (fun q => q.toList))).compress
  let (x,y,t,rank) ← (Lean.fromJson? v : Except String (Columns × Columns × List Nat × Bool))
  let h := height y
  let a := ofList h x
  let b := ofList h y
  let f := fun i => t[i]?.getD 0
  if a.toList != x || b.toList != y || t.length != a.n+1 then throw "invalid input"
  let good := decide (a.Marked ∧ Deferred.accepts a b f)
  if rank then
    return (Lean.toJson (good,(trySource b a f).map (fun q => q.toList))).compress
  return (Lean.toJson good).compress

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match probe line.trimAscii.toString with
    | .ok value => output.putStrLn value
    | .error msg => throw (IO.userError msg)
