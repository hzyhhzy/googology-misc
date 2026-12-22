import Mathlib.SetTheory.Ordinal.Rank

/-! Lean 4.36 uses the same WellFounded predicate as a class when computing
ordinal ranks. Keep the 4.33 proofs and their statements common to both. -/
open Lean Elab Command in
run_cmd do
  if (← getEnv).contains `WellFounded.rank then
    elabCommand (← `(attribute [instance] IsWellFounded.wf))
