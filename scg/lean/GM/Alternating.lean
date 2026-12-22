import GM.TwoCentres
import GM.Tripod

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V} {A B C D E F H U : Set V}
  {i j k : Slot} {σ τ : Spin}
/-- The dichotomy for a cyclically four-edge-connected cubic quotient
with prescribed root, independently of auxiliary orders on the slots. -/
theorem planar_or_two (g : Sound G) (r : V) :
    plane g ∨ (fixed G r).ncard ≤ 2 :=
  (alternative g r).imp_right (two_centres g)

#print axioms planar_or_two

end Cubic

end
end SCG.GMT
