import HardyGM.Basic
import GraphMinor.Surface.ModelPresent
import GraphMinor.Surface.WordSide

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates.Polygon
open GraphMinor GraphMinor.Surface Set Topology Metric

variable {a b n i p q k : ℕ} {e e' : Bool}

theorem slot (h : (modelW a b n i)[p]? = some (k,e)) : i ≤ 1 :=
  modelW_slot (a := a) (b := b) (n := n) (fun w => by simp [w] at h)

theorem unique_letter (h : (modelW a b n i)[p]? = some (k,e))
    (u : (modelW a b n i)[q]? = some (k,e')) : p = q := by
  have j := slot h
  rcases modelW_cases j h with ⟨v,_,rfl,f⟩|⟨rfl,f⟩|⟨v,_,rfl,⟨d,f⟩|⟨d,f⟩⟩ <;>
    rcases modelW_cases j u with ⟨w,_,rfl,g⟩|⟨rfl,g⟩|⟨w,_,rfl,⟨t,g⟩|⟨t,g⟩⟩ <;>
    have z : k = _ := congrArg Prod.fst f
  all_goals have y : k = _ := congrArg Prod.fst g
  all_goals have l := z.symm.trans y
  all_goals first
    | exact (hole_ne_seg_A l).elim
    | exact (hole_ne_seg_A l.symm).elim
    | exact (hole_ne_seg_B l).elim
    | exact (hole_ne_seg_B l.symm).elim
    | exact (hole_ne_z_A l).elim
    | exact (hole_ne_z_A l.symm).elim
    | exact (hole_ne_z_B l).elim
    | exact (hole_ne_z_B l.symm).elim
    | exact (seg_ne_z l).elim
    | exact (seg_ne_z l.symm).elim
    | have := hole_AA l; omega
    | have := hole_BB l; omega
    | simp only [segL] at l; omega
    | omega

theorem model_paired (a b n : ℕ) : IsPaired (modelW a b n) := by
  intro k
  let Z := {s : ℕ × ℕ | ∃ d, (modelW a b n s.1)[s.2]? = some (k,d)}
  have inj : InjOn Prod.fst Z := by
    rintro ⟨i,p⟩ ⟨d,h⟩ ⟨j,q⟩ ⟨d',u⟩ v
    change i = j at v
    subst j
    exact Prod.ext rfl (unique_letter h u)
  have sub : Prod.fst '' Z ⊆ {0,1} := by
    rintro _ ⟨⟨i,p⟩,⟨d,u⟩,rfl⟩
    have l : i ≤ 1 := slot u
    change i = 0 ∨ i = 1
    omega
  change Z.encard ≤ _
  rw [← inj.encard_image]
  exact (encard_le_encard sub).trans (encard_pair zero_ne_one).le

#print axioms model_paired

end Rates.Polygon
end
end SCG.Hardy
