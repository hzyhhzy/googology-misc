import TowerQuery

open BM.Table.Tower
set_option autoImplicit false

private def sample (C : Plan) (i : Nat) : IO Unit := do
  let v := C.column i
  IO.println s!"{i} {v.low} {v.high} {v.first} {v.second}"

def main : IO Unit := do
  for k in [0,1,2,3,19,29,99] do
    for b in [2,4] do
      for outer in [false,true] do
        let C : Plan := ⟨b,k,outer⟩
        let P := C.source
        let cols := (List.range P.n).map fun i => [P.p (i+1) 1,P.p (i+1) 2]
        IO.println s!"P {C.width} {cols}"
        if k < 4 then
          for i in [1:C.width+1] do sample C i
        else
          for j in [0:65] do
            let i := 1+(C.width-1)*j/64
            sample C i
            if i > 1 then sample C (i-1)
            if i < C.width then sample C (i+1)
