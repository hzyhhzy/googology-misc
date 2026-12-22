import GM.PivotHearts
import GM.OrbitTangles

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM19 GraphMinor.Surface Set
namespace Paint
variable {b0 : Charge} {j k θ : ℕ} {P : SCG.Upper.Frame j} {Q : SCG.Upper.Frame k}
  {S : Type} [TopologicalSpace S] {α β I : Type} {χ : ColourScheme S α}
  {D : Family P I} {L L₁ L₂ : Family P (Place χ)} {Ω : QuasiOrder β}
  {Z : Family P β} {s : P.Pt}

variable {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}
  {hd : χ.IsDisjoint} {F : Family P (ColouredPainting χ)} {Y : Family P α}
  {x y : ColouredPainting χ} {n B : ℕ} {ω : Set S → List α}

variable [T2Space S] [T2Space Shat]
namespace Pivot
variable {M : Pivot χ.Ω3} {t u : Set S → Spin} {e : Set S}

theorem settled_bound (hd : χ.IsDisjoint) (h : 1 ≤ θ)
    {Y : Family P α} (y : Paid b0 Y χ.unionLE) (w : IsWellBehavedPlaces (support L))
    (l : Priced M b0 L) {F : Family P (ColouredPainting χ)}
    (u : ∀ s x, F.on s x → colours Y s x)
    (a : ∀ s x, F.on s x → Settled cap hd L θ s x) :
    Paid b0 F M.loose := by
  by_cases h0 : Nonempty (ColouredPainting χ)
  · have := infinite_edges h0.some
    have m := Motion.tangles (D := F) (H := fun x => x.toPatchwork hd) h
      (price_hearts hd l θ) (M.compatible hd) inferInstance (wb_hearts hd w θ)
      (quota_paid hd y) (fun s x d => quota_used hd (u s x d))
      (fun _ _ _ => by
        ext v
        simp [RootedHypergraph.rootSet, ColouredPainting.toPatchwork, Hypergraph.toRooted])
      (fun _ x _ => x.toPatchwork_isRobust hd)
      (fun s x d => (a s x d).isolated)
    exact m.rename (f := id) (fun _ _ t => t) (fun _ _ _ _ _ e => recover (hd := hd) e)
  exact Paid.vacuous y.vis _ (fun _ x _ => h0 ⟨x⟩)

#print axioms settled_bound

end Pivot

end Paint

end
end SCG.GMT
