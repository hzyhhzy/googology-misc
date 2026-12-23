import FreeNetworkNorm
import Lean.Data.Json
open BM.Table BM.Table.Free BM.Table.Free.Network Lean

private def parseReason (raw : String × Json) : Except String Reason := do
  let (name,v) := raw
  match name with
  | "row" =>
    let (d,l) ← (fromJson? v : Except String (Plan × List Edge))
    return .relabel d l
  | "row-back" =>
    let (d,l) ← (fromJson? v : Except String (Plan × List Edge))
    return .reverseRelabel d l
  | "inject" =>
    let (d,l) ← (fromJson? v : Except String (Plan × List Edge))
    return .inject d l
  | "stream" =>
    let (d,l) ← (fromJson? v : Except String (Plan × List Edge))
    return .stream d l
  | "demote" =>
    let (u,w) ← (fromJson? v : Except String (Demotion.Pairs × Demotion.Pairs))
    return .reduce u w
  | "guard" =>
    let (i,e) ← (fromJson? v : Except String (List Nat × Guard.Pairs.Evidence))
    return .protect i e
  | "deferred" => return .delayed (← fromJson? v)
  | "return" =>
    let (i,d) ← (fromJson? v : Except String (List Nat × List Nat))
    return .block i d
  | "path" => return .ancestor (← fromJson? v)
  | "turn-back" => return .turnLeft
  | "turn" => return .turnRight
  | "term" => return .term (← fromJson? v)
  | "ceil" => return .toCeiling
  | "floor" => return .fromFloor
  | _ => throw ("unknown reason " ++ name)

private abbrev Raw := List (Plan × String × Json)

private def parseRoute (h : Nat) (xs : Raw) : Except String (Route h) :=
  xs.mapM fun (x,e) => do
    let a := ofList (h+1) x
    if a.toList != x then throw "invalid route table"
    return (a, ← parseReason e)

private def probe (raw : String) : Except String String := do
  let (v,left,right) ← (fromJson? (← Json.parse raw) : Except String (Plan × Raw × Raw))
  let h := height v - 1
  let p := ofList (h+1) v
  if p.toList != v then throw "invalid main input"
  let l ← parseRoute h left
  let r ← parseRoute h right
  return (toJson ((Network.solve p l r).map (fun q => q.toList))).compress

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match probe line.trimAscii.toString with
    | .ok value => output.putStrLn value
    | .error msg => throw (IO.userError msg)
