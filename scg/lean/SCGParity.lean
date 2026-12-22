import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Ring.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import SCGGrid

namespace SCG
abbrev Bit := Fin 2
namespace Bit

@[simp] theorem twice (u : Bit) : u + u = 0 := by revert u; decide
@[simp] theorem neg (u : Bit) : -u = u := neg_eq_of_add_eq_zero_right (twice u)
theorem right (u v : Bit) : u + v = 0 ↔ u = v := by revert u v; decide
@[simp] theorem mul_self (u : Bit) : u*u = u := by revert u; decide
theorem reassoc (u v w : Bit) : u + v = w ↔ u = v + w := by revert u v w; decide

end Bit
end SCG
