import GM.Classes
import SCGClassify

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM18
namespace SmallBag
variable {α β Ω : Type} {j m n : ℕ} {P : Frame j} {Y : Family P Ω}
  {G H : Patchwork Ω α β} {c : Fin m ≃ G.G.vertexSet} {d : Fin m ≃ H.G.vertexSet}
  {e e' : β}
theorem in_bag (a : e ∈ G.dom) : ∀ v ∈ G.μ e, v ∈ G.G.vertexSet := by
  intro v h
  have k : v ∈ G.G.ends e := by rw [← G.μ_set e a]; exact h
  exact G.G.vertex_mem_of_inc k

abbrev TypeTag (m : ℕ) :=
  Set (Fin m) ⊕ (MarchIn m × Set ((⊤ : SimpleGraph (Fin m)).Subgraph))

def ordered (c : Fin m ≃ G.G.vertexSet) (a : e ∈ G.dom) : MarchIn m :=
  ⟨pullList c (G.μ e),pullList_nodup c (G.μ_nodup _ a) (in_bag a)⟩

def types (c : Fin m ≃ G.G.vertexSet) (e : β) : Set ((⊤ : SimpleGraph (Fin m)).Subgraph) :=
  marchMapSubgraph (G.μ e) (pullList c (G.μ e)) '' (G.Δ e).groupings

/-- The tag records the entire set of allowed groupings, not only its arity. -/
def tag (c : Fin m ≃ G.G.vertexSet) (e : β) : TypeTag m :=
  if h : e ∈ G.dom then .inr (ordered c h,types (G := G) c e)
  else .inl (toVal c ⁻¹' G.G.ends e)

def root (G : Patchwork Ω α β) (c : Fin m ≃ G.G.vertexSet) : MarchIn m :=
  ⟨pullList c G.G.roots,pullList_nodup c G.G.roots_nodup (fun _ h => G.G.roots_subset _ h)⟩

theorem dom (h : tag (G := G) c e = tag (G := H) d e') : e ∈ G.dom ↔ e' ∈ H.dom := by
  unfold tag at h
  split at h <;> split at h <;> simp_all

theorem ends (h : tag (G := G) c e = tag (G := H) d e') (a : e ∉ G.dom) :
    coordMap c d '' G.G.ends e = H.G.ends e' := by
  have b := (dom h).not.mp a
  unfold tag at h
  rw [dite_eq_right a,dite_eq_right b] at h
  exact image_coordMap_eq_of_preimage_eq c d
    (fun _ u => G.G.vertex_mem_of_inc u) (fun _ u => H.G.vertex_mem_of_inc u) (Sum.inl.inj h)

-- Adapted from GraphMinor/GM04/Patchwork/StarWQO.lean (μPull_ΔPull_imp).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.
theorem map_ordered (h : tag (G := G) c e = tag (G := H) d e') (a : e ∈ G.dom) :
    H.μ e' = (G.μ e).map (coordMap c d) ∧
      Set.MapsTo (marchMapSubgraph (G.μ e) (H.μ e')) (G.Δ e).groupings (H.Δ e').groupings := by
  have b := (dom h).mp a
  unfold tag at h
  rw [dite_eq_left a,dite_eq_left b] at h
  obtain ⟨p,t⟩ := Prod.mk.inj (Sum.inr.inj h)
  have eq : pullList c (G.μ e) = pullList d (H.μ e') := congrArg Subtype.val p
  refine ⟨(map_coordMap_eq_of_pullList_eq c d (in_bag a) (in_bag b) eq).symm,fun δ z => ?_⟩
  let ρ := pullList c (G.μ e)
  have nd : ρ.Nodup := (ordered c a).property
  have la : (G.μ e).length = ρ.length := by
    simpa [ρ] using (congrArg List.length (map_toVal_pullList c (in_bag a))).symm
  have lb : (H.μ e').length = ρ.length := by
    unfold ρ
    rw [eq]
    simpa using (congrArg List.length (map_toVal_pullList d (in_bag b))).symm
  have m : marchMapSubgraph (G.μ e) ρ δ ∈ types (G := H) d e' := by
    rw [← t]
    exact ⟨δ,z,rfl⟩
  unfold types at m
  rw [← eq] at m
  obtain ⟨δ',z',r⟩ := m
  have ha := marchMapSubgraph_comp nd la δ (π₃ := H.μ e')
  have hb := marchMapSubgraph_comp nd lb δ' (π₃ := H.μ e')
  have hv : δ'.verts ⊆ {v | v ∈ H.μ e'} := by
    rw [((H.Δ e').verts_eq δ' z').trans (H.Δ_verts _ (H.dom_subset b)),H.μ_set _ b]
  have e₂ := congrArg (marchMapSubgraph ρ (H.μ e')) r.symm
  rw [ha,hb,marchMapSubgraph_id hv] at e₂
  exact e₂ ▸ z'

#print axioms map_ordered

end SmallBag

end
end SCG.GMT
