import TowerVerified
namespace BM.Table.Tower
set_option autoImplicit false
variable {a b c d i j k l n p q r s t u v x y z : Nat} {P Q D E A B X Y Z : Table 2}

private def check (C : Plan) : IO Unit := do
  let P := C.source
  let Q := C.output
  unless P.ordinaryB && P.n == C.inputSize && Q.n == C.width do
    throw (IO.userError "two-row dimensions failed")
  unless decide (recognize P = if C.base=3 then none else some C) do
    throw (IO.userError "two-row recognition failed")
  for i in [1:Q.n+1] do
    let expected : Cell := ⟨Q.p i 1,Q.p i 2,Q.depth i 1,Q.depth i 2⟩
    unless decide (C.column i = expected) do
      throw (IO.userError s!"two-row lookup failed at {i}")
  if P.n ≤ 8 then
    unless decide (convert 2 P.n P.depth .auto .numbers = some Q) do
      throw (IO.userError "two-row normalization failed")

#eval show IO Unit from do
  for b in [2,3,4] do
    for k in [0,1,2] do
      for outer in [true,false] do
        check ⟨b,k,outer⟩
  IO.println "18 two-row tests passed"
  let C : Plan := ⟨2,19,false⟩
  let last := C.column C.width
  IO.println s!"n={C.inputSize}, width={C.width}, last-column first address={last.low}"
  unless last.low == 2473901162496 && last.high == 0 && last.first == 6 && last.second == 0 do
    throw (IO.userError "large-address query failed")

#print axioms recognize_iff
#print axioms formula_correct
#print axioms query_correct
#print axioms exponential

end BM.Table.Tower
