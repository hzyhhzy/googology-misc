import BMVerified
import Lean.Data.Json

/-! Line protocol for compare.py.
This file only invokes the verified algorithm. It is not a proof dependency.
Each input line is method,input-format,output-format, followed by a colon
and one JSON array of (possibly ragged) columns. A rejection prints null. -/
open BM.Table

private def outputFor (raw : String) : Except String String := do
  let [flags, payload] := raw.splitOn ":" | throw "bad message"
  let [m, i, o] := flags.splitOn "," | throw "bad flags"
  let method : Method ← match m with
    | "auto" | "general" => pure .auto
    | "sparse" => pure .sparse
    | "reference" => pure .reference
    | "restart" => pure (.fast 0)
    | _ => throw "unknown method"
  let fmt (s : String) : Except String BM.Table.Format :=
    match s with
    | "parents" => pure .parents
    | "numeric" => pure .numbers
    | _ => throw "unknown format"
  let a ← (Lean.fromJson? (← Lean.Json.parse payload) : Except String (List (List Nat)))
  let z := columns a method (← fmt i) (← fmt o)
  return (Lean.toJson z).compress

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match outputFor line.trimAscii.toString with
    | .ok value => output.putStrLn value
    | .error msg => throw (IO.userError msg)
    output.flush
