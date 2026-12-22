import HardyGM.Copies

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates.Features
open GraphMinor GraphMinor.Surface GraphMinor.GM19 Set Topology Function Metric
local notation "𝕀" => unitInterval
variable {S : Type} [TopologicalSpace S] [T2Space S]

variable {Y Z : Type} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z]
    {φ : Z → S} {ψ : Y → S} {F : Set S}

variable {m : ℕ} {b : Fin m → 𝕀 → S} {inner : Fin m → Prop}
    {Φ : Frame S} {K : GM19.Drawing S} {ξ η : Fin m → ℝ → Z}

theorem line_copies (hS : IsSurface S) [ConnectedSpace S] (D : FeatureLines Φ K b inner)
    (hY : IsSurface Y) (hψ : IsCutMap ψ K.U) : CopyBound ψ (2*m + 1) := by
  let : CompactSpace Y := hY.1
  cases isEmpty_or_nonempty (Fin m) with
  | inl hempty =>
    have hk : K.U = ∅ := by
      rw [D.eqU]
      simp
    have pc : IsPreconnected (univ : Set Y) := by
      simpa using isPreconnected_preimage_of_isCutMap hψ K.isClosed_U
        (A := univ) (by simp [hk]) isPreconnected_univ
    have q : Subsingleton (ConnectedComponents Y) := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨a,rfl⟩ := ConnectedComponents.surjective_coe x
      obtain ⟨d,rfl⟩ := ConnectedComponents.surjective_coe y
      exact ConnectedComponents.coe_eq_coe.mpr
        (connectedComponent_eq (pc.subset_connectedComponent (mem_univ a) (mem_univ d)))
    refine ⟨inferInstance, (Nat.card_le_card_of_injective
      (fun _ : ConnectedComponents Y => ()) (fun _ _ _ => Subsingleton.elim _ _)).trans (by simp),
      Unit,inferInstance, by simp,fun _ => (), ?_⟩
    exact fun u v huv _ => hψ.2.2.1 (by simp [hk]) (by simp [hk]) huv
  | inr hn =>
    obtain ⟨V,E,H,hd,hV,hE⟩ := D.cuts
    obtain ⟨a,d,c,⟨e⟩⟩ := classification S hS inferInstance
    obtain ⟨κ,-,Z,tZ,t2Z,φ,ξ,η,hZ,h,-,-,hs⟩ :=
      bounded_codes e hS inner b D.family V E H hd hV hE
    obtain ⟨hi,hb⟩ := cut_boundary D h
    obtain ⟨T,ct,st,et⟩ := factor hZ hY h.cont h.surj hi hb hψ K.isClosed_U
    let g : ArcIx inner → ConnectedComponents Y :=
      fun i => ConnectedComponents.mk (T (liftArc ξ η i 0))
    have hg : Surjective g := by
      intro t
      obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe t
      obtain ⟨z,rfl⟩ := st y
      obtain ⟨i,hi⟩ := hs z
      exact ⟨i, (ConnectedComponents.coe_eq_coe.mpr
        (connectedComponent_eq (ct.mapsTo_connectedComponent _ hi))).symm⟩
    have co := (Nat.card_le_card_of_surjective g hg).trans (arc_count inner)
    refine ⟨Finite.of_surjective g hg, co.trans (by omega), Option (ArcIx inner),
      inferInstance, ?_, ?_⟩
    · rw [option_size]
      exact Nat.add_le_add_right (arc_count inner) _
    · obtain ⟨f,hf⟩ := cut_index D h
      choose r hr using st
      have eq : ∀ y, φ (r y) = ψ y := by
        intro y
        rw [← et,comp_apply,hr]
      refine ⟨f ∘ r,fun u v a c => ?_⟩
      have he : r u = r v := hf _ _ ((eq u).trans (a.trans (eq v).symm)) c
      exact (hr u).symm.trans ((congrArg T he).trans (hr v))

/-- Polynomial bounds for the number of components of arbitrary cuts and the
    multiplicity of every marked vertex simultaneously. -/
def copyCap (c v k l : ℕ) := 2*(2*c+v+k+3*l)+1

theorem feature_copies (hS : IsSurface S) [ConnectedSpace S] (h : IsFeature Φ K)
    (hY : IsSurface Y) (hψ : IsCutMap ψ K.U) :
    CopyBound ψ (copyCap (cuffs S).ncard Φ.V.ncard K.V.ncard K.E.ncard) := by
  obtain ⟨m,b,i,hm,D⟩ := counted_feature hS Φ K h
  apply (line_copies hS D hY hψ).mono
  unfold copyCap
  omega

#print axioms feature_copies

end Rates.Features
end
end SCG.Hardy
