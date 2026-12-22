import HardyGM.Catalog
import GraphMinor.GM17.Section14b

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates
/- Quantitative adaptation of GraphMinor, GM17 §14.
   See ../GM/LICENSE-GraphMinor for attribution and licence. -/
open GraphMinor GraphMinor.GM10 GraphMinor.GM17 GraphMinor.Surface GraphMinor.Hypergraph
open Set Topology
variable {A B : Type} {H : Hypergraph A B} {p q v e : ℕ} {r : Quad}

/-- GM XVII (13.4) with the redundancy parameter used by GM XX.
It suffices to apply this to the simple skeleton. -/
def Portrays (H : Hypergraph A B) (r : Quad) : Prop :=
  r.2.2.1 < r.2.2.2 ∧ ∀ {X : Type} (G : Hypergraph X (Sym2 X)), G.IsGraph →
  ∀ (i : ℕ) T, IsTangle G i T → r.2.2.2 ≤ i →
  ControlsMinor G T H ∨ ∃ Z ⊆ G.vertexSet, Z.ncard ≤ r.2.2.1 ∧
    ∃ P : Portrayal (G.deleteVertices Z), P.warp ≤ r.1 ∧ (cuffs P.S).encard ≤ r.2.1 ∧
    ¬CanBeDrawn P.S H ∧ P.IsTrue (deleteVerticesTangle G Z T i) ∧
    P.IsRedundant (deleteVerticesTangle G Z T i) (i-Z.ncard) (2*r.1+7)

theorem portray_explicit {V : BoundFn} (hV : ∀ a b c k, GM07.vModel a b c k ≤ V a b c k)
    (hH : H.IsGraph) (hv : H.vertexSet.ncard ≤ v) (he : H.edgeSet.ncard ≤ e) :
    Portrays H (theorem_13_4_bound V sigmaCost v e) := by
  obtain ⟨z,h⟩ := theorem_13_4_explicit.{0,0} V hV H hH hv he
    (fun _ _ u _ => 2*u+7) (fun _ _ _ _ _ _ _ _ _ _ _ => rfl)
    sigmaCost (fun _ _ _ _ _ => le_rfl)
  exact ⟨z,fun G => h G⟩

/-- A quantitative version of the skeleton argument of GM XVII (14.2).
The output carries the original bounds on warp, cuffs and deletions. -/
theorem lift_portrait (hv : H.vertexSet.ncard ≤ v) (u : Portrays H r)
    {X Y : Type} {G : Hypergraph X Y} {i : ℕ} {T} (ht : IsTangle G i T)
    (h : wrapThreshold v r ≤ i) (hn : ¬ControlsMinor G T H) :
    ∃ Z ⊆ G.vertexSet, Z.ncard ≤ r.2.2.1 ∧
    ∃ P : Portrayal (quotientVertices G Z), P.warp ≤ r.1 ∧ (cuffs P.S).encard ≤ r.2.1 ∧
    ¬CanBeDrawn P.S H ∧ P.IsTrue (quotientTangle G T Z) ∧
    P.IsRedundant (quotientTangle G T Z) (i-Z.ncard) (2*r.1+7) := by
  obtain ⟨z,first⟩ := u
  let k := v+r.2.2.2+4*r.1+r.2.2.1+10
  have big : 3*k ≤ i := (le_max_left _ _).trans h
  have lower : v+r.2.2.2+4*r.1+r.2.2.1+10 = k := rfl
  have sk : IsTangle (oneSkeletonHypergraph G) k (oneSkeletonTangle G T k) :=
    theorem_14_1_proof (by omega) (by omega) ht
  rcases first _ (oneSkeleton_isGraph G) k _ sk (by omega) with m|⟨Z,a,b,P,c,d,e,f,g⟩
  · exact (hn (controlsMinor_of_oneSkeleton ht (by omega) m)).elim
  have one := P.one_le_warp.trans c
  have gz : Z ⊆ G.vertexSet := a
  let D := deleteVerticesTangle (oneSkeletonHypergraph G) Z (oneSkeletonTangle G T k) k
  let K := oneSkeletonHypergraph (quotientVertices G Z)
  have base : ∃ Q : Portrayal K, Nonempty (Q.S ≃ₜ P.S) ∧ IsTangle K (k-Z.ncard) D ∧
      Q.IsCentral D ∧ Q.IsRedundant D (k-Z.ncard) (2*r.1+7) ∧ Q.warp ≤ r.1 := by
    unfold K
    rw [oneSkeleton_quotient]
    exact ⟨P,⟨Homeomorph.refl _⟩,GM10.theorem_8_5_proof (oneSkeleton_isGraph G) sk a
      (by omega),f.1,g,c⟩
  obtain ⟨Q,⟨map⟩,sk',cent,red,warp⟩ := base
  obtain ⟨R,rcen,move⟩ := theorem_12_6_proof sk' (by omega) Q cent red warp
  have wr : R.warp ≤ r.1 := move.warp_eq.le.trans warp
  have full := GM10.theorem_6_2_proof ht gz (by omega)
  have rich : R.IsRedundant (quotientTangle G T Z) (i-Z.ncard) (2*r.1+7) := by
    refine Portrayal.IsRedundant.of_moved full sk' (by omega) rfl
      (edgesCovered_oneSkeleton _) (by omega) red warp move.warpLE ?_
    intro U _ a' A B t j
    unfold K
    rw [oneSkeleton_quotient]
    exact quotient_dom ht t (by omega)
  have central : R.IsCentral (quotientTangle G T Z) := by
    intro s hs
    obtain ⟨Y,mem⟩ := rcen s hs
    obtain ⟨U,W,pair,sub⟩ := embodiment_dom ht mem
    have l := R.cellGraph_le s hs
    have bound : separationOrder (R.cellGraph s)
        (complSubhypergraph (quotientVertices G Z) (R.cellGraph s)) ≤ max 3 (2*r.1+2) := by
      rw [separationOrder_complSubhypergraph]
      exact (ncard_le_ncard (R.attachments_cellGraph_subset_otherVertices hs)
        ((R.cellGraph s).vertexSet_finite.inter_of_left _)).trans (R.ncard_cell_inter_other_le wr hs)
    exact ⟨_,GM10.theorem_2_9_proof full pair (isSeparation_complSubhypergraph l)
      (by omega) (.inr (.inl sub))⟩
  obtain ⟨S,trueS,eqS,redS⟩ := exists_true_resembling full central rich
  obtain ⟨firstMap,_⟩ := id eqS
  obtain ⟨lastMap,_⟩ := id move
  let eq : S.S ≃ₜ P.S := firstMap.trans (lastMap.trans map)
  exact ⟨Z,gz,b,S,eqS.warp_eq.le.trans wr,(encard_cuffs_congr eq).le.trans d,
    fun draw => e (GM20.Draw.CanBeDrawn.map eq draw), trueS,redS⟩

#print axioms portray_explicit
#print axioms lift_portrait
end Rates

end
end SCG.Hardy
