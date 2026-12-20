import RiseVerified
/-! Small materializations, and direct access beyond practical widths. -/
namespace BM.Table.Rise
set_option autoImplicit false

private def check (C : Plan) (h : Nat) : IO Unit := do
  let P := C.source h
  let Q := C.output h
  unless P.ordinaryB && Q.ordinaryB && (recognize P).isSome do
    throw (IO.userError "rising chain validation failed")
  unless checkCells h Q.n C.parent Q.p && checkCells h Q.n C.value Q.depth do
    throw (IO.userError "rising chain query failed")
  if h = 3 then
    unless decide (convert h P.n P.depth .auto .numbers = some Q) do
      throw (IO.userError "rising chain normalization failed")

#eval show IO Unit from do
  for n in [4,5,6,7,8] do
    check (examplePlan n) (2*n-5)
  for b in [0,1,2] do
    for c in [0,1,2] do
      for d in [0,1,2] do
        check ⟨.more 7 c (.more 8 d (.tip 9 1)),b⟩ 9
  IO.println "32 rising-chain tests passed"
  let C := examplePlan 100
  IO.println s!"n=100, width={C.width}, last-column first address={C.parent C.width 1}"
  unless C.parent C.width 1 == C.width-1 do
    throw (IO.userError "large-address query failed")

#print axioms recognize_iff
#print axioms formula_correct
#print axioms query_correct
#print axioms exponential

end BM.Table.Rise
