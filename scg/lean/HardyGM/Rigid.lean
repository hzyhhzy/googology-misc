import HardyGM.Linear
import HardyGM.Residual

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates
open GraphMinor GraphMinor.GM19 GraphMinor.Surface GraphMinor.GM11 GraphMinor.GM10
open GraphMinor.GM14 GraphMinor.Hypergraph Set Topology SCG.GMT.Paint
variable {S Shat : Type} [TopologicalSpace S] [T2Space S] [TopologicalSpace Shat] [T2Space Shat]
    {β : Type} {χ : ColourScheme S β} {V : BoundFn} {a₀ b₀ c₀ : ℕ}

open Elementary (const)

theorem width_low : LowV (fun a b _ _ => width a b + 1) := by
  intro a b c k ha hb hc hk
  have q := ((const 2).mul ha).add hb
  have d := ((const 227).mul q).add (const 226)
  have k := ((const 2).mul d).add (const 1)
  have v := v_low ha hb (d.add (const 1)) k
  exact ((((const 42).mul k).mul ((const 5).pow d)).mul v).add (const 1)

theorem width_envelope : ∃ h, ∀ m a b, a ≤ m → b ≤ m → width a b + 1 ≤ tower h m := by
  obtain ⟨h,p⟩ := width_low.envelope
  exact ⟨h,fun m a b ha hb => p m a b 0 0 ha hb (Nat.zero_le _) (Nat.zero_le _)⟩

def rigidHeight := width_envelope.choose

theorem rigid (cap : IsCappedSurface S Shat) (e : S ≃ₜ SurfaceModel a₀ b₀ c₀)
    {r : ℕ} (p : width a₀ b₀ + 1 ≤ r) {x : ColouredPainting χ}
    (h : Wide cap r x) : Rigid x := by
  obtain ⟨g⟩ := capModel a₀ b₀ c₀ Shat (cap.ofHomeo e.symm)
  rintro y ⟨v,t,i⟩
  obtain ⟨rad,w,_⟩ := h
  obtain ⟨v',a,_⟩ := linear_at_width cap χ.isSurface g χ.Φ x.Γ y.Γ rad x.fits y.fits
    ((Nat.cast_le.mpr p).trans w.le) v t i.isInflation i.respects
  exact ⟨v',t,⟨⟨a.toIsInflation,i.respects,i.le_internal_2,i.le_internal_3,i.le_border⟩,a⟩⟩

theorem rigid_common {m : ℕ} (cap : IsCappedSurface S Shat)
    (e : S ≃ₜ SurfaceModel a₀ b₀ c₀) (ha : a₀ ≤ m) (hb : b₀ ≤ m) :
    ∀ x : ColouredPainting χ, Wide cap (tower rigidHeight m) x → Rigid x :=
  fun _ => rigid cap e (width_envelope.choose_spec m a₀ b₀ ha hb)

/-- One absolute height works for both the initial and residual cutoffs. -/
def commonHeight := max rigidHeight paintHeight
def stageBound (m t : ℕ) := tower commonHeight (m+t)

theorem initial_common {m : ℕ} (cap : IsCappedSurface S Shat)
    (e : S ≃ₜ SurfaceModel a₀ b₀ c₀) (ha : a₀ ≤ m) (hb : b₀ ≤ m) :
    ∀ x : ColouredPainting χ, Wide cap (stageBound m 0) x → Rigid x :=
  fun _ => rigid cap e ((width_envelope.choose_spec m a₀ b₀ ha hb).trans
    (tower.height (le_max_left ..) _))

omit [T2Space S] in
theorem residual_common (m : ℕ) (x : ColouredPainting χ) :
    highBound m x ≤ stageBound m x.Γ.E.ncard :=
  tower.height (le_max_right ..) _

#print axioms rigid_common
#print axioms initial_common
#print axioms residual_common
end Rates

end
end SCG.Hardy
