import HardyGM.Triang
import HardyGM.Outer
import GraphMinor.GM07.Section9CoreProved
import GraphMinor.GM19.Section6aProved
import GraphMinor.GM19.Section6Five

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates
open GraphMinor GraphMinor.Surface GraphMinor.GM19 Set Topology
variable {S : Type} [TopologicalSpace S] [T2Space S] {a b d : ℕ}

def forced (a b d : ℕ) :=
  let k := 2*d+1
  42*k*5^d*GM07.vModelExplicit a b (d+1) k

open GraphMinor.GM07 in
theorem force_minor (hS : IsSurface S) (e : S ≃ₜ SurfaceModel a b 0) (u : 1 ≤ a+b)
    (H G : SurfaceDigraph S) (w : H.G.V.ncard+H.G.E.ncard ≤ d)
    (h : forced a b d ≤ alpha G.G) : IsDigraphMinor H G := by
  obtain ⟨hcuffs,hbd⟩ := bd_eq_empty_of_homeomorph_surfaceModel_zero ⟨e⟩
  have z : numInternalIsolatedVertices H.G ≤ H.G.V.ncard :=
    ncard_le_ncard ((sep_subset _ _).trans sdiff_subset) H.G.finite_V
  have j : numInternalIsolatedVertices H.G + H.G.E.ncard ≤ d := by omega
  refine ⟨hbd,theorem_9_1_proof hS a b 0 (by omega) ⟨e⟩ H
    (isProper_of_bd_eq_empty hbd _) (2*d+1) (d+1) ?_ (by omega) G
    (isProper_of_bd_eq_empty hbd _) ?_ (isBoundaryLinked_of_bd_eq_empty hcuffs hbd _) ?_⟩
  · rw [hbd,inter_empty,ncard_empty]
    omega
  · rw [hbd,inter_empty,inter_empty]
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0<5) j))
    (v_cert _ _ _ _)).trans h

def quota (a b : ℕ) := 227*(2*a+b)+226
def width (a b : ℕ) := forced a b (quota a b)

theorem force_enlarge [ConnectedSpace S] (hS : IsSurface S) (hb : bd S = ∅)
    (ns : ¬IsSphere S) (e : S ≃ₜ SurfaceModel a b 0)
    (H G : GM19.Drawing S) (w : H.V.ncard+H.E.ncard ≤ d)
    (h : (forced a b d : ℕ∞) ≤ G.rep) :
    ∃ v e, IsEnlargement H G v e := by
  have u : 1 ≤ a+b := by
    by_contra! q
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    obtain ⟨r⟩ := GM19.isSphere_model
    exact ns ⟨e.trans r⟩
  obtain ⟨DH,rfl⟩ := exists_directed H
  obtain ⟨DG,rfl⟩ := exists_directed G
  exact isEnlargement_of_minor (force_minor hS e u DH DG w (le_alpha_of_le_rep hS hb ns _ h))

theorem width_pos [ConnectedSpace S] (hS : IsClosedSurface S) (hb : bd S = ∅)
    (ns : ¬ IsSphere S) (e : S ≃ₜ SurfaceModel a b 0)
    {G G' : GM19.Drawing S} (hG : G.IsGM19Drawing) (hr : (width a b : ℕ∞) ≤ G.rep)
    (hG' : G'.IsGM19Drawing) {v t} (u : IsEnlargement G G' v t) : 1 ≤ G'.rep := by
  obtain ⟨H,p,q,l,s,x,y,c,hE⟩ := Polygon.small_triangulation hS e
  have lo : H.V.ncard+H.E.ncard ≤ quota a b := by unfold quota;omega
  obtain ⟨τv,τe,hτ⟩ := force_enlarge hS.isSurface hb ns e H G lo hr
  obtain ⟨ρv,hρ,-⟩ := IsEnlargement.comp (loopFree_of_gm19 hG) (loopFree_of_gm19 hG') hτ u
  exact rep_pos_of_enlargement hS l s x y c (card_kCl_of_model e) hE hG' hρ

#print axioms width_pos
end Rates

end
end SCG.Hardy
