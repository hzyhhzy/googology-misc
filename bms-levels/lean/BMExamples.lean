import BMVerified
/-! Executable regressions. The proofs in BMVerified are independent of
these checks. -/
open BM.Table

private def assertResult (a : List (List Nat)) (method : Method)
    (fmt out : BM.Table.Format) (expected : Option (List (List Nat))) : IO Unit := do
  let actual := columns a method fmt out
  unless actual == expected do
    throw (IO.userError s!"Unexpected result for {repr a} under {repr method}: {repr actual}")

#eval show IO Unit from do
  let a := [[],[1,1],[2,2,1]]
  let c := some [[0,0,0],[1,1,1]]
  for method in [Method.auto,.reference,.sparse,.fast 0] do
    assertResult a method .numbers .numbers c
  assertResult [[],[1,1],[2,2,2]] .auto .parents .numbers c
  assertResult [] .auto .numbers .numbers none
  assertResult [[]] .auto .numbers .numbers (some [[0]])
  assertResult [[],[1],[2,2]] .auto .numbers .numbers none
  assertResult [[],[1],[0,1]] .auto .numbers .numbers none
  assertResult [[],[2]] .auto .parents .numbers none
  assertResult [[],[1,1],[2,2]] .auto .numbers .parents (some [[0,0],[1,1],[2,2]])
  assertResult [[],[],[1],[2]] .sparse .numbers .numbers (some [[0],[1],[2]])
  IO.println "12 small column tests passed"

#eval show IO Unit from do
  let a := [[],[1,1],[2,2],[3,3,1],[4,3]]
  let c := some [[0,0,0],[1,1,1],[2,1,0],[1,1,0],[2,2,1],[3,2,0],[2,2,0],[3,3,1],[4,3,0]]
  assertResult a .auto .numbers .numbers c
  IO.println "5-column to 9-column test passed"
