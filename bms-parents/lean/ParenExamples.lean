import ParenVerified
/-! Executable examples, independent of the correctness proofs. -/
open BM.Table

private def check (d : List (List Nat)) (expected : Option (List (List Nat)))
    (out : BM.Table.Format := .parents) : IO Unit := do
  let actual := Parents.columns d out
  unless actual == expected do
    throw (IO.userError s!"For {repr d} expected {repr expected}, got {repr actual}")

#eval show IO Unit from do
  check [] none
  check [[]] (some [[0]])
  check [[1]] none
  check [[],[2]] none
  check [[],[0,1]] none
  check [[],[],[1,0,2]] none
  check [[],[],[2],[3,1]] none
  check [[],[],[1]] (some [[0],[1]])
  check [[],[1],[2],[3,1]] (some [[0,0],[1,1]])
  check [[],[1,1],[2,1]] (some [[0,0],[1,1],[2,1]])
  check [[],[1],[2,2],[2,1],[2,2]] (some [[0,0],[1,1],[2,2]])
  check [[],[1,1,1],[2,2,2],[3,3,1],[4,3]] (some [[0,0,0],[1,1,1],[2,2,2],[3,3,1],[4,3,0]])
  check [[],[1,1],[2,1],[3,2]] (some [[0,0],[1,1],[2,2]]) .numbers
  -- A short local trial avoids a very long prepared run on this input.
  check [[],[1,1],[2,2],[3,3,1],[4,3]] (some [[0,0,0],[1,1,1],[2,2,1],[3,3,1],[4,3,0]])
  check [[],[1],[2,2,2],[3,1]] (some [[0,0,0],[1,1,1],[2,1,0]])
  let d := [[],[1],[2],[3,1]]
  match e : Parents.read (height d) d.length (cells d) with
  | none => throw (IO.userError "Failed to read the restart fixture")
  | some p =>
    let m := (Parents.read_iff.mp e).marked
    for k in [0,1,2,4096] do
      unless (Parents.withLimit k p m).toList == [[0,0],[1,1]] do
        throw (IO.userError s!"Unexpected result at trial limit {k}")
  IO.println "15 marked column tests and 4 restart tests passed"
