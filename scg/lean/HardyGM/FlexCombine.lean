import HardyGM.FlexBranch

namespace SCG.Hardy
open scoped Classical
noncomputable section
open Upper Buchholz GraphMinor GraphMinor.GM04 GraphMinor.GM18
open SCG.GMT TreesOf Costs GraphMinor.Surface
namespace Flex

variable {F G : Fare}

open Core LargeCore

def peakTier (F G : Fare) := max (tier F) (tier G)
def peakStart (F G : Fare) := max (start F) (start G) + peakTier F G + 3 + 13
def peakFactor (F G : Fare) := addFive (higher (relative F) (relative G))

theorem merge_bound (F G : Fare) (p x : ℕ) (L : Envelope) :
    factor F x*L x+5 ≤ peakFactor F G (p+x)*L x := by
  have t := (relative F).mono (Nat.le_add_left x p)
  have d : factor F x ≤ (higher (relative F) (relative G)) (p+x) :=
    t.trans (le_max_left ..)
  change _ ≤ ((higher (relative F) (relative G)) (p+x)+5)*L x
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ d) (Nat.le_mul_of_pos_right _ (L.pos _))

theorem branches {p : ℕ} (h : Branch p GMT.planar F)
    (d : Branch p (fun x => ¬GMT.planar x) G) :
    PeakCore p (peakTier F G + 3 + 4) (peakStart F G) (peakFactor F G) := by
  intro j l P Y M L u
  have s := Tiered.join (h l Y M L u) (show tier F ≤ peakTier F G from le_max_left ..)
    (le_max_left (start F) (start G))
  have t := Tiered.join (d l Y M L u) (show tier G ≤ peakTier F G from le_max_right ..)
    (le_max_right (start F) (start G))
  refine Tiered.join (Tiered.split s t GMT.planar ?_ ?_) (Nat.add_le_add_right
    (Nat.add_le_add_left l _) _) (Nat.add_le_add_right (Nat.add_le_add_left l _) _)
  · exact fun _ x b m => ⟨⟨b,m⟩,merge_bound F G p (peak x) L⟩
  intro s x b m
  refine ⟨⟨b,m⟩,?_⟩
  change _ ≤ (max ((relative F) _) ((relative G) _) + 5) * _
  rw [max_comm]
  exact merge_bound G F p (peak x) L

theorem joint_peak {A B : ℕ → Fare}
    (u : Costs.Uniform A) (v : Costs.Uniform B)
    (h : ∀ p, 5 ≤ p → Branch p GMT.planar (A p))
    (d : ∀ p, 5 ≤ p → Branch p (fun x => ¬GMT.planar x) (B p)) :
    PeakCores (fun p => peakTier (A p) (B p) + 3 + 4) := by
  have n := (((Tame.const 3).add u.margin).add (Tame.const 4)).max
    (((Tame.const 3).add v.margin).add (Tame.const 4))
  exact ⟨_,_,((((start_uniform u).max (start_uniform v)).add n).add (Tame.const 3)).add
    (Tame.const 13),((relative_uniform u).hi (relative_uniform v)).plusFive,
      fun p k => branches (h _ k) (d _ k)⟩

theorem finish (h : PlaneRate) (d : NonplaneRate) :
    scgOrdinal = bmsOrdinal ∧ ScaleEq lengthSCG hardy ∧ ScaleEq lengthSSCG hardy := by
  obtain ⟨A,u,a⟩ := h
  obtain ⟨B,v,b⟩ := d
  have n := (((Tame.const 3).add u.margin).add (Tame.const 4)).max
    (((Tame.const 3).add v.margin).add (Tame.const 4))
  exact (joint_peak u v a b).actual_scale ((n.add (Tame.const 3)).add (Tame.const 4))

#print axioms finish

end Flex
end
end SCG.Hardy
