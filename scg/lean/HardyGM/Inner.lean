import HardyGM.Outer
import HardyGM.Paint

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates
open GraphMinor GraphMinor.GM19 GraphMinor.Surface GraphMinor.GM11 GraphMinor.GM10
open GraphMinor.GM14 GraphMinor.Hypergraph Set Topology SCG.GMT.Paint
variable {S Shat : Type} [TopologicalSpace S] [T2Space S] [TopologicalSpace Shat] [T2Space Shat]
    {β : Type} {χ : ColourScheme S β} {V : BoundFn} {a₀ b₀ c₀ : ℕ}

open Size in
theorem LowV.envelope (u : LowV V) :
    ∃ h, ∀ m a b d t, a ≤ m → b ≤ m → d ≤ m → t ≤ m → V a b d t ≤ tower h m := by
  let fee (x : ℕ × ℕ × ℕ × ℕ) := V x.1 x.2.1 x.2.2.1 x.2.2.2
  choose x i j using fun n => Finset.exists_max_image (pool n) fee (nonempty n)
  have e (n) : max (x n).1 (max (x n).2.1 (max (x n).2.2.1 (x n).2.2.2)) ≤ n :=
    (mem n _).mp (i n)
  have r : Elementary (fun n => fee (x n)) :=
    u (Elementary.var.of_le fun n => (le_max_left ..).trans (e n))
      (Elementary.var.of_le fun n => (le_max_left ..).trans ((le_max_right ..).trans (e n)))
      (Elementary.var.of_le fun n => (le_max_left ..).trans
        ((le_max_right ..).trans ((le_max_right ..).trans (e n))))
      (Elementary.var.of_le fun n => (le_max_right ..).trans
        ((le_max_right ..).trans ((le_max_right ..).trans (e n))))
  obtain ⟨h,r⟩ := r
  refine ⟨h,fun m a b d t i₁ i₂ i₃ i₄ => ?_⟩
  exact (j m (a,b,d,t) ((mem _ _).mpr (max_le i₁ (max_le i₂ (max_le i₃ i₄))))).trans (r m)

omit [T2Space S] in
theorem border_length {s : Set S} {w : List β} {x : ColouredPainting χ}
    (v : IsBorderLabels x s w) : w.length ≤ x.Γ.E.ncard := by
  obtain ⟨_,_,c,f,u₀,u₁,_,_,d,_,_⟩ := v
  have h : range f ⊆ x.Γ.E := by
    rintro _ ⟨i,rfl⟩
    exact (d.2.2.2.1 i).1
  have e := ncard_le_ncard h x.Γ.finite_edges
  rwa [ncard_range_of_injective d.2.2.1,Nat.card_fin] at e

def PaintCostAt (h : ℕ) :=
  ∀ m a b d t, a ≤ m → b ≤ m → d ≤ m → t ≤ m →
    paintCost GM07.vModelExplicit a b d t ≤ tower h m

theorem height_exists : ∃ h, PaintCostAt h := paint_low.envelope

def paintHeight := height_exists.choose

theorem painting_common {m : ℕ} (cap : IsCappedSurface S Shat)
    (e : S ≃ₜ SurfaceModel a₀ b₀ c₀) (ha : a₀ ≤ m) (hb : b₀ ≤ m) (hc : c₀ ≤ m)
    (x : ColouredPainting χ) :
    ∃ (n : ℕ) (ω : Set S → List β), 8 ≤ n ∧ Even n ∧
      5^(2*x.Γ.E.ncard+2)*n ≤ tower paintHeight (m+x.Γ.E.ncard) ∧
      (∀ s ∈ χ.Φ.longSides, IsBorderLabels x s (ω s)) ∧
      (∀ s ∈ χ.Φ.longSides, (ω s).length ≤ x.Γ.E.ncard) ∧
      ∀ D : TangleDatum cap χ, Together {x,D.P} → ¬infl x D.P → missed cap x n ω D := by
  obtain ⟨w,v,ω,hw,l⟩ := threshold152 v_cert cap e x
  refine ⟨_,ω,w,v,?_,hw,fun s u => border_length (hw s u),l⟩
  have z := disc_count_le e x
  exact height_exists.choose_spec (m+x.Γ.E.ncard) a₀ b₀ (discCount x) x.Γ.E.ncard
    (by omega) (by omega) (by omega) (by omega)

#print axioms painting_common
#print axioms border_length
end Rates

end
end SCG.Hardy
