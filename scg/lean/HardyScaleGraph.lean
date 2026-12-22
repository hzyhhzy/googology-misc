import HardyScaleOrder
import HardyTameCores

namespace SCG.Hardy
open scoped Classical
noncomputable section


open Upper
variable {P : ℕ → ℕ}

section
variable [IsWellFounded _ (Next subcubic)]

theorem scg_mono : Monotone scg := by
  intro n m e
  obtain ⟨l,u,h⟩ := scg_has n
  exact h.symm.le.trans (scg_max m l (u.mono (Nat.succ_le_succ e)))

theorem sscg_mono : Monotone sscg := by
  intro n m e
  obtain ⟨l,u,h⟩ := sscg_has n
  exact h.symm.le.trans (sscg_max m l (u.mono (Nat.succ_le_succ e)))

theorem scale_growth_iff : ScaleEq scg hardy ↔ FlexScale := by
  constructor
  · rintro ⟨⟨V,a,b⟩,_⟩
    exact flex_of_ceiling a (fun n t e => (scg_max n t e).trans (b n _ le_rfl))
  rintro ⟨P,u,h⟩
  obtain ⟨V,a,b⟩ := h.any u
  refine ⟨⟨V,a,fun n m i => ?_⟩,hardy_le_multi.scale scg_mono⟩
  obtain ⟨t,q,w⟩ := scg_has n
  exact w.symm.le.trans ((Nat.le_add_left ..).trans (b n m i t q))

theorem scale_growth_simple_iff : ScaleEq sscg hardy ↔ FlexScale := by
  rw [← scale_growth_iff]
  exact ⟨fun h => ⟨(simple_equiv.2.scale sscg_mono).trans h.1,
    hardy_le_multi.scale scg_mono⟩,fun h => ⟨(simple_equiv.1.scale scg_mono).trans h.1,
    hardy_le_simple.scale sscg_mono⟩⟩

theorem scale_of_poly (h : PolyEq scg hardy) : ScaleEq scg hardy := by
  obtain ⟨P,u,a⟩ := growth_flex_iff.mp h
  exact scale_growth_iff.mpr ⟨P,u.elem.tame,a⟩

end

theorem FasterFree.scale (e : FasterFree P) (h : Tame P) : FlexScale := by
  obtain ⟨k,u⟩ := h
  obtain ⟨r,v⟩ := e
  have z : FasterFree (fun p => pulse k (p+1)) :=
    ⟨r,fun p => Tiered.join (v p) (u p) le_rfl⟩
  exact ⟨_,(Tame.phase k).comp first_poly.elem.tame,
    z.flex (fun _ _ i => pulse.mono _ (Nat.succ_le_succ i))⟩

theorem FasterFree.scale_growth (e : FasterFree P) (h : Tame P) :
    Exact ∧ ∃ wf : IsWellFounded _ (Next subcubic), letI := wf
      ScaleEq scg hardy ∧ ScaleEq sscg hardy := by
  letI w := e.exact.choose
  exact ⟨e.exact,w,scale_growth_iff.mpr (e.scale h),scale_growth_simple_iff.mpr (e.scale h)⟩

theorem FasterCores.scale_growth (u : FasterCores P) (h : Tame P) :
    Exact ∧ ∃ wf : IsWellFounded _ (Next subcubic), letI := wf
      ScaleEq scg hardy ∧ ScaleEq sscg hardy :=
  (u.free h).scale_growth h.freeLayer

#print axioms scale_growth_iff
#print axioms FasterCores.scale_growth

end
end SCG.Hardy
