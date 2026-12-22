import HardyGM.CorePeak
import GM.PlanarGoal

namespace SCG.Hardy
open scoped Classical
noncomputable section
open Upper Buchholz GraphMinor GraphMinor.GM04 GraphMinor.GM18
open SCG.GMT TreesOf Costs GraphMinor.Surface
namespace Flex
variable {F G : Fare}
open LargeCore

def Branch (p : ℕ) (R : LargeCore p → Prop) (F : Fare) :=
  ∀ {j : ℕ}, j ≤ 3 → ∀ {P : Frame j} (Y : Family P (CutNode p))
    (M : P.Pt → ℕ) (L : Envelope),
    Rooted Y CutNode.rel M (chargeAt CutNode.size L) →
    Tiered ((active Y).subset R) (Records relates peak) M (Core.tier F) (Core.start F)
      (fun x => Core.factor F (peak x)*L (peak x))

def PlaneRate :=
  ∃ G : ℕ → Fare, Costs.Uniform G ∧ ∀ p, 5 ≤ p → Branch p GMT.planar (G p)

def NonplaneRate :=
  ∃ G : ℕ → Fare, Costs.Uniform G ∧ ∀ p, 5 ≤ p → Branch p (fun x => ¬GMT.planar x) (G p)

theorem Branch.sub {p : ℕ} {R S : LargeCore p → Prop} (h : Branch p R F)
    (u : ∀ x, S x → R x) : Branch p S F := by
  intro j l P Y M L v
  exact (h l Y M L v).rename id (fun _ _ t => ⟨t.1,u _ t.2⟩)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ _ => id)

#print axioms Branch.sub

end Flex
end
end SCG.Hardy
