import HardyGM.Width
import GraphMinor.GM19.Section6Two

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates
open GraphMinor GraphMinor.Surface GraphMinor.GM19 Set Topology
variable {S : Type} [TopologicalSpace S] [T2Space S] {a b d : ℕ}

open GraphMinor.GM11

-- Adapted from GraphMinor/GM19/Section6Six.lean.
-- GraphMinor commit 6b9cb9d, Apache-2.0, see ../GM/LICENSE-GraphMinor.
-- Use the explicit width above for GM XIX (6.6).
theorem block_width [ConnectedSpace S] (hT : IsClosedSurface S) (hb : bd S = ∅)
    (e : S ≃ₜ SurfaceModel a b 0) :
    ∀ G G' : GM19.Drawing S, G.IsGM19Drawing → G'.IsGM19Drawing → G.IsBlock → G'.IsBlock → (width a b : ℕ∞) < G.rep →
      ∀ (σv : S → GM19.Drawing S) (σe : Set S → Set S), IsEnlargement G G' σv σe →
        ∃ σv' : S → GM19.Drawing S, IsEnlargement G G' σv' σe ∧ (∀ v ∈ G.V, (σv v).IsSubdrawing (σv' v)) ∧
          (⋃ v ∈ G.V, (σv' v).V) = G'.V ∧ (∀ v ∈ G.V, ∀ e ∈ G'.E, tilde e ⊆ (σv' v).V → e ∈ (σv' v).E) ∧
          ∀ r ∈ G'.regions, ∀ v ∈ G.V, ((GM19.Drawing.adj ((σv' v).interSet (closure r))).induce ((σv' v).interSet (closure r)).V).Preconnected := by
  intro G G' hG hG' hb₁ hb₂ hrep σv σe hσ
  obtain ⟨τ, h1, h2, h3, h4⟩ := exists_full_enlargement (loopFree_of_gm19 hG) (loopFree_of_gm19 hG') ((preconnected_iff_connIn G' G'.V).mp hb₂.connected) hb₁.nonempty_V hσ
  refine ⟨τ, h1, h2, h3, h4, fun r hr v hv => (preconnected_iff_connIn _ _).mpr ?_⟩
  exact region_part hT hG hG' hb₁ hb₂ h1 h3 h4 (fun hsph u hu G'' hG'' σ₁ σ₂ hσ₁ =>
    width_pos hT hb hsph e (hG.sub (delete_subdrawing G {u})) (lt_rep_delete hT G (loopFree_of_gm19 hG) hu hrep) hG'' hσ₁) hr hv

-- Adapted from GraphMinor/GM19/Section6Two.lean.
-- GraphMinor commit 6b9cb9d, Apache-2.0, see ../GM/LICENSE-GraphMinor.
-- Explicit radius in GM XIX (6.2).
theorem linear_at_width {Shat : Type} [TopologicalSpace Shat] [T2Space Shat]
    (cap : IsCappedSurface S Shat) (hS : IsSurface S) (e : Shat ≃ₜ SurfaceModel a b 0) :
    ∀ (Φ : GM19.Frame S) (Γ₁ Γ₂ : GM19.Painting S) (rad : GM19.RadialDrawing cap Γ₁),
      Γ₁.Fits Φ → Γ₂.Fits Φ → ((width a b+1 : ℕ) : ℕ∞) ≤ GM19.Painting.rep rad →
      ∀ σv σe, IsInflation Γ₁ Γ₂ σv σe → RespectsFrame Φ Γ₁ σe →
        ∃ σv', IsLinearInflation Γ₁ Γ₂ σv' σe ∧ ∀ v ∈ Γ₁.V, σv v ⊆ σv' v := by
  have := cap.connected
  let k := width a b
  have hk := block_width cap.isClosedSurface cap.bd_empty e
  intro Φ Γ₁ Γ₂ rad hf₁ hf₂ hn σv σe hσ hresp
  have hinj := cap.isEmbedding.injective
  have h3₁ := hf₁.internally_three_connected
  have h3₂ := hf₂.internally_three_connected
  obtain ⟨D₁, hD₁⟩ := exists_isSkHat hS cap Γ₁
  obtain ⟨D₂, hD₂⟩ := exists_isSkHat hS cap Γ₂
  have rad₂ := (Painting.exists_radialDrawing hS cap Γ₂ (h3₂.hatRegions_isOpenDisc hS cap)).some
  obtain ⟨hb₁, hrep⟩ := theorem_6_7_proof rad hS hD₁ h3₁
  have hb₂ := sk_block rad₂ hS hD₂ h3₂
  have hl₁ := sk_loopFree hS hD₁
  have hl₂ := sk_loopFree hS hD₂
  obtain ⟨τv, τe, hτ, -, hτv⟩ := exists_enlargement hS hD₁ hD₂ hl₂ hσ
  have hlt : (k : ℕ∞) < D₁.rep := by
    rw [hrep]
    refine lt_of_lt_of_le ?_ hn
    exact_mod_cast Nat.lt_succ_self k
  obtain ⟨ρ, hρ, hsub, -, -, hreg⟩ := hk D₁ D₂ (gm19_of_loopFree cap.bd_empty hl₁)
    (gm19_of_loopFree cap.bd_empty hl₂) hb₁ hb₂ hlt τv τe hτ
  have hmemV : ∀ {v}, v ∈ Γ₁.V → cap.emb v ∈ D₁.V := fun hv => hD₁.hV ▸ mem_image_of_mem _ hv
  let ℓ : S → Set S := fun v => cap.emb ⁻¹' (ρ (cap.emb v)).V
  have hle : ∀ v ∈ Γ₁.V, σv v ⊆ ℓ v := by
    intro v hv a ha
    have h₁ : cap.emb a ∈ (τv (cap.emb v)).V := by
      rw [hτv v hv]
      exact mem_image_of_mem _ ha
    exact (hsub _ (hmemV hv)).1 h₁
  have hρsub : ∀ {v}, v ∈ Γ₁.V → (ρ (cap.emb v)).IsSubdrawing D₂ := fun hv =>
    hρ.vertex_subdrawing _ (hmemV hv)
  have hinfl : IsInflation Γ₁ Γ₂ ℓ σe := by
    refine ⟨hσ.edge_mem, hσ.edge_size, hσ.edge_injOn, fun v hv => (hσ.vertex_nonempty v hv).mono (hle v hv),
      ?_, ?_, ?_, ?_⟩
    · intro v hv a ha
      have h₁ : cap.emb a ∈ D₂.V := (hρsub hv).1 ha
      rw [hD₂.hV] at h₁
      obtain ⟨b, hb, hab⟩ := h₁
      exact hinj hab ▸ hb
    · intro v hv
      have : Nonempty S := ⟨v⟩
      have hleft : Function.LeftInverse (Function.invFun cap.emb) cap.emb :=
        Function.leftInverse_invFun hinj
      have hrange : ∀ {x}, x ∈ (ρ (cap.emb v)).V → ∃ a, cap.emb a = x := by
        intro x hx
        have h₁ := (hρsub hv).1 hx
        rw [hD₂.hV] at h₁
        obtain ⟨a, -, rfl⟩ := h₁
        exact ⟨a, rfl⟩
      refine preconnected_image (Function.invFun cap.emb) (hρ.vertex_connected _ (hmemV hv)) ?_ ?_
      · ext a
        constructor
        · intro ha
          exact ⟨cap.emb a, ha, hleft a⟩
        · rintro ⟨x, hx, rfl⟩
          obtain ⟨b, rfl⟩ := hrange hx
          show cap.emb (Function.invFun cap.emb (cap.emb b)) ∈ (ρ (cap.emb v)).V
          rw [hleft b]
          exact hx
      · intro x hx y hy hadj
        obtain ⟨a, rfl⟩ := hrange hx
        obtain ⟨b, rfl⟩ := hrange hy
        rw [hleft a, hleft b]
        obtain ⟨hne, hxV, hyV, e, he, hxe, hye⟩ := hadj
        exact adj_sk_of hS hD₂ ⟨hne, (hρsub hv).1 hxV, (hρsub hv).1 hyV, e, (hρsub hv).2 he, hxe, hye⟩
    · intro v₁ hv₁ v₂ hv₂ hne
      exact (hρ.vertex_disjoint _ (hmemV hv₁) _ (hmemV hv₂) fun h => hne (hinj h)).preimage cap.emb
    · intro e he i hi hi'
      have hmem : (Γ₁.γ e)[i] ∈ tilde e := by
        rw [← Γ₁.γ_set e he]
        exact List.getElem_mem hi
      exact hle _ (Γ₁.tilde_subset_V he hmem) (hσ.ends e he i hi hi')
  have hside : ∀ e ∈ Γ₁.E, ∀ Θ ∈ cuffs S, (e ∩ Θ).Nonempty →
      Painting.IsBorder e ∧ ∃ s ∈ Φ.sides, e ⊆ s ∧ s ⊆ Θ := by
    rintro e he Θ hΘ ⟨x, hxe, hxΘ⟩
    have hb : Painting.IsBorder e := ⟨x, hxe, cuff_sub_bd hΘ hxΘ⟩
    have hebd := (Γ₁.border_edge e he hb).2
    obtain ⟨s, hs, hes⟩ := exists_arcComp_superset he.2.2.1 (F := bd S \ Φ.V)
      fun y hy => ⟨hebd hy, fun hyΦ => Γ₁.disjoint_V he hy (hf₁.V_subset hyΦ)⟩
    refine ⟨hb, s, hs, hes, sub_cuff hΘ hs.2.2.1.isConnected.isPreconnected
      (hs.2.1.trans sdiff_subset) ⟨x, hes hxe, hxΘ⟩⟩
  have hmove : ∀ e ∈ Γ₁.E, ∀ Θ ∈ cuffs S, (e ∩ Θ).Nonempty → σe e ⊆ Θ := by
    intro e he Θ hΘ hm
    obtain ⟨hb, s, hs, hes, hsΘ⟩ := hside e he Θ hΘ hm
    exact ((hresp e he hb).2 s hs).1 hes |>.trans hsΘ
  have hcover : ∀ {Θ f : Set S}, Θ ∈ cuffs S → f ∈ Γ₂.E → f ⊆ Θ →
      (∃ v ∈ Γ₁.V, tilde f ⊆ ℓ v) ∨ ∃ e ∈ Γ₁.E, (e ∩ Θ).Nonempty ∧ f = σe e := by
    intro Θ f hΘ hf hfΘ
    refine cuff_cover hS hinfl ?_ hmove hΘ hf hfΘ
    intro Θ' hΘ' v hv f₁ h₁ f₂ h₂ f₃ h₃ h12 h13 h23 hs₁ hs₂ hs₃ hm₁ hm₂ hm₃
    exact three_mixed hS hD₂ hl₂ (hρsub hv) (fun r hr => hreg r hr _ (hmemV hv)) hΘ' h₁ h₂ h₃ h12 h13 h23
      hs₁ hs₂ hs₃ hm₁ hm₂ hm₃
  refine ⟨ℓ, { hinfl with borders_iff := ?_, border_edge := ?_, orientation := ?_ }, hle⟩
  · intro e he Θ hΘ
    constructor
    · intro hm
      obtain ⟨y, hy⟩ := (hσ.edge_mem e he).2.2.1.nonempty
      exact ⟨y, hy, hmove e he Θ hΘ hm hy⟩
    · rintro ⟨y, hy, hyΘ⟩
      have hE := hσ.edge_mem e he
      obtain ⟨hs, h2⟩ := edge_sub_cuff Γ₂ hΘ hE ⟨y, hy, hyΘ⟩
      rcases hcover hΘ hE hs with ⟨v, hv, hsub'⟩ | ⟨e₀, he₀, hm, heq⟩
      · exfalso
        have h2' : (tilde e).ncard = 2 := by rw [← hσ.edge_size e he, h2]
        obtain ⟨u, w, huw, ht⟩ := ncard_eq_two.mp h2'
        have hsame : ∀ {x}, x ∈ tilde e → x = v := by
          intro x hx
          obtain ⟨a, hat, ha⟩ := (infl_ends hinfl he).2 x hx
          by_contra hne
          exact disjoint_left.mp (hinfl.vertex_disjoint x (Γ₁.tilde_subset_V he hx) v hv hne) ha (hsub' hat)
        exact huw ((hsame (ht ▸ .inl rfl)).trans (hsame (ht ▸ .inr rfl)).symm)
      · rw [hσ.edge_injOn he he₀ heq]
        exact hm
  · rintro e' hE ⟨x, hxe, hxb⟩ hnot
    have hΘ : connectedComponentIn (bd S) x ∈ cuffs S := ⟨x, hxb, rfl⟩
    have hx := mem_connectedComponentIn hxb
    rcases hcover hΘ hE (edge_sub_cuff Γ₂ hΘ hE ⟨x, hxe, hx⟩).1 with ⟨v, hv, hs⟩ | ⟨e, he, -, rfl⟩
    · exact ⟨v, hv, hs⟩
    · exact absurd ⟨e, he, rfl⟩ hnot
  · intro e he Θ hΘ hm f n n' hn₁ hn₂ hpre
    obtain ⟨hb, s, hs, hes, hsΘ⟩ := hside e he Θ hΘ hm
    have hE := hσ.edge_mem e he
    have hes' : σe e ⊆ s := ((hresp e he hb).2 s hs).1 hes
    have hO : IsOArc Θ := (cuff_statement S hS).2.2 Θ hΘ
    have hclS : closure s ⊆ Θ := closure_minimal hsΘ hO.isCompact.isClosed
    obtain ⟨u, w, huw, ht⟩ := ncard_eq_two.mp (Φ.side_shape s hs).1
    have hspre : IsPreconnected s := hs.2.2.1.isConnected.isPreconnected
    obtain ⟨p, hpΘ, hp⟩ := exists_notMem_closure hO huw hspre hsΘ hclS ht
    have h2 := (edge_sub_cuff Γ₁ hΘ he hm).2
    have h2' : (tilde (σe e)).ncard = 2 := by rw [hσ.edge_size e he, h2]
    exact precedes_of_dirAgrees f hclS hpΘ hp (hf₁.border_dir e he hb s hs hes)
      (hf₂.border_dir (σe e) hE (hresp e he hb).1 s hs hes') (edge_preconnected Γ₁ he)
      (edge_preconnected Γ₂ hE) (fun a b ha hb' => tilde_of_march Γ₁ he h2 ha hb')
      (fun a b ha hb' => tilde_of_march Γ₂ hE h2' ha hb') hn₁ hn₂ hpre

#print axioms block_width
#print axioms linear_at_width
end Rates

end
end SCG.Hardy
