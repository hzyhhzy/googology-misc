import GM.RimBounds
import GM.Static
import GM.FlawClasses
import GraphMinor.GM19.Section14ag

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM19 GraphMinor.Surface Set
namespace Paint
open SCG.Buchholz Topology GM10 GM11 GM19.TangleDatum
namespace Rim
variable {b0 : Charge} {j k θ : ℕ} {P : SCG.Upper.Frame j} {Q : SCG.Upper.Frame k}
  {S Shat : Type} [TopologicalSpace S] [TopologicalSpace Shat] [T2Space S] [T2Space Shat]
  {α β I : Type} {χ : ColourScheme S α} {cap : IsCappedSurface S Shat}
  {hd : χ.IsDisjoint} {Ω : QuasiOrder β} {A : Set (ColouredPainting χ)}
  {D D' : TangleDatum cap χ} {F : Set S} {Z : Set ↥Fᶜ} {Φ : GM19.Frame ↥Fᶜ}
  {ε : Set ↥Fᶜ → Bool} {p : GM19.Slice F D} {r : GM19.Slice F D'}
  {b n : ℕ} {W : SCG.Upper.Family P β} {a₀ : α} {s : P.Pt}
  {T : Palette P χ} {d : O}

variable {d' : O} {q : α ⊕ α} {K : GM19.Drawing S}
-- Adapted from GraphMinor/GM19/Section14ag.lean (rowPlaces_wellBehaved).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

def rows (cap : IsCappedSurface S Shat) (hd : χ.IsDisjoint) (T : Palette P χ)
    (A : Set (ColouredPainting χ)) (q : α ⊕ α) (K : GM19.Drawing S) (b : ℕ) :
    SCG.Upper.Family P (Place χ) where
  on s x := ∃ D : TangleDatum cap χ, (T.accepted A).on s D.P ∧
    ∃ r : Row D (label q) K b, x = r.place hd
  grow e := by
    rintro ⟨D,h,y⟩
    exact ⟨D,(T.accepted A).grow e h,y⟩

theorem limits (r : Row D (label q) K b) (h : r.T = F) :
    (r.slice h).markN ⊆ Subtype.val ⁻¹' K.V ∧ (r.slice h).markZ ⊆ Subtype.val ⁻¹' K.V := by
  let s := r.slice h
  constructor
  · intro x hx
    obtain ⟨W, hx⟩ := mem_iUnion.mp hx
    obtain ⟨p, hp, hx⟩ := mem_iUnion₂.mp hx
    rcases hx with rfl | hx
    · exact r.hV W p hp.1 hp.2 _ (.inl (s.e_vx W p))
    · exact r.hV W p hp.1 hp.2 _ (.inr (.inl ((mem_singleton_iff.mp hx) ▸ s.e_vx W (p + 1))))
  · intro x hx
    obtain ⟨W, hx⟩ := mem_iUnion.mp hx
    obtain ⟨p, hp, rfl⟩ := mem_iUnion₂.mp hx
    exact r.hV W p hp.1 hp.2 _ (.inr (.inr (s.e_zx W p)))

theorem priced_rows [Infinite α] (hd : χ.IsDisjoint)
    (cl : IsPaintingClass χ A) (l : legal χ q)
    (v : Meter (T.cut q) (insideRel χ) d) (k : BeforeCost d')
    (u : d < Λ) (e : cost cap d < d') (w : (internal (cost cap d)).start ≤ b0.start)
    (K : GM19.Drawing S) (b : ℕ) : Priced b0 (rows cap hd T A q K b) := by
  intro _ Q f β Ω W z
  by_cases h : ∃ D : TangleDatum cap χ, Nonempty (Row D (label q) K b)
  case neg =>
    apply Paid.vacuous z.cost.vis
    rintro s x ⟨⟨D,_,r,_⟩,_⟩
    exact h ⟨D,⟨r⟩⟩
  obtain ⟨D,⟨r⟩⟩ := h
  have hprop : K.IsProper := by
    rintro x ⟨hxb, hxU⟩
    exfalso
    exact disjoint_left.mp r.T_inter ((r.slice rfl).bd_sub_T hxb) hxU
  have : ConnectedSpace S := χ.connected
  have hR : K.R.Finite := GM07.finite_regions_of_isProper χ.isSurface hprop
  let M := sUnion '' 𝒫 K.R
  have : Finite ↥M := (hR.finite_subsets.image sUnion).to_subtype
  let V (i : ↥M) := (Subtype.val : ↥i.valᶜ → S) ⁻¹' K.V
  let L (i : ↥M) := charts cap Ω (T.pull f) q A W b (V i)
  have pay : ∀ i, Paid b0 (L i) (cmp hd) :=
    fun i => chart_bound hd cl l (T := T.pull f) (v.pull f) k u e w z
      (K.finite_V.preimage Subtype.val_injective.injOn)
  refine (Paid.sigma z.cost.vis pay).represent (fun x c => x = c.2.view hd) ?_ ?_
  · rintro s ⟨Y,ξ⟩ ⟨m,g⟩
    change ∃ D : TangleDatum cap χ, (T.accepted A).on (f.atP s) D.P ∧
      ∃ r : Row D (label q) K b, Y = r.place hd at m
    obtain ⟨U,r₀,r',rfl⟩ := m
    let i : ↥M := ⟨r'.T,_,sep_subset _ _,r'.T_eq.symm⟩
    let x : Chart cap χ Ω i.val b :=
      ⟨U,r'.slice rfl,ξ,r'.hb,fun A h => z.valid _ _ (g A h)⟩
    exact ⟨⟨i,x⟩,⟨r₀,r'.cov,g,limits r' rfl⟩,rfl⟩
  rintro _ _ _ _ rfl rfl a
  cases a
  assumption

#print axioms priced_rows

end Rim
end Paint

end
end SCG.GMT
