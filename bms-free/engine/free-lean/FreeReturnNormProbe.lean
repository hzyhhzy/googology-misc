import FreeReturnNorm
import Lean.Data.Json
open BM.Table BM.Table.Free
private abbrev Columns := List (List Nat)
private abbrev Input := Columns × Columns × Columns × List Nat × List Nat × List Nat

private def probe (raw : String) : Except String String := do
  let (p,a,l,f,d,g) ← (Lean.fromJson? (← Lean.Json.parse raw) : Except String Input)
  let h := height p
  let P := ofList h p
  let A := ofList h a
  let L := ofList h l
  if P.toList != p || A.toList != a || L.toList != l || f.length != A.n+1 ||
      d.length != A.n+1 || g.length != L.n+1 then throw "invalid tables or maps"
  let v := tryReturn P A L (fun i => f[i]?.getD 0) (fun i => d[i]?.getD 0)
    (fun i => g[i]?.getD 0)
  return (Lean.toJson (v.map (fun q => q.toList))).compress

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match probe line.trimAscii.toString with
    | .ok value => output.putStrLn value
    | .error msg => throw (IO.userError msg)
