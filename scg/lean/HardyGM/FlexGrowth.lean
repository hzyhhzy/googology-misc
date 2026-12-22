import HardyGM.FlexNonplane
import HardyGM.PlaneBound

namespace SCG.Hardy
open scoped Classical
noncomputable section
open Upper Buchholz
namespace Flex

variable {A B : Type} {R : A → A → Prop} {N : A → ℕ} {l : List A}
  {f g P : ℕ → ℕ} {m n k r j p b d : ℕ}

open GMT

/-- The two graph length functions with the actual WQO instances, and
the Hardy function using the native BM4 expansion of the endpoint. -/
theorem growth :
    scgOrdinal = bmsOrdinal ∧ ScaleEq lengthSCG hardy ∧ ScaleEq lengthSSCG hardy :=
  of_plane Plane.rate

/-- Keep the constructive information on the first excluded clique for
other vertex-budget schedules. -/
theorem free_bound : ∃ P, Tame P ∧ FasterFree P := by
  obtain ⟨A,u,h⟩ := Plane.rate
  obtain ⟨B,v,d⟩ := nonplane
  have n := (((Tame.const 3).add u.margin).add (Tame.const 4)).max
    (((Tame.const 3).add v.margin).add (Tame.const 4))
  have t := (n.add (Tame.const 3)).add (Tame.const 4)
  have p := t.add (Tame.const 7)
  exact ⟨_,p.freeLayer,((joint_peak u v h d).convert t).free p⟩

/-- A single fixed finite hierarchy level suffices for both directions.
No monotonicity of the full transfinite hierarchy is assumed. -/
theorem joint_scale :
    ∃ k, ∀ n m, pulse k (n+1) ≤ m →
      (n+lengthSCG n ≤ hardy m ∧ n+lengthSSCG n ≤ hardy m) ∧
      (hardy n ≤ lengthSSCG m ∧ lengthSSCG m ≤ lengthSCG m) := by
  obtain ⟨P,t,u⟩ := free_bound
  obtain ⟨Q,b,v⟩ := u.scale t
  obtain ⟨V,a,g⟩ := v.any b
  obtain ⟨U,d,l⟩ := growth.2.2.2
  obtain ⟨k,q,r⟩ := a.both d
  refine ⟨k,fun n m e => ?_⟩
  obtain ⟨s,o,h⟩ := @scg_has wf_subcubic n
  have y : n+lengthSCG n ≤ hardy m := by
    change n+@scg wf_subcubic n ≤ _
    rw [← h]
    exact g n m ((q n).trans e) s o
  exact ⟨⟨y,(Nat.add_le_add_left (@simple_le wf_subcubic n) _).trans y⟩,
    l _ _ ((r n).trans e),@simple_le wf_subcubic m⟩

#print axioms growth
#print axioms free_bound
#print axioms joint_scale

end Flex
end
end SCG.Hardy
