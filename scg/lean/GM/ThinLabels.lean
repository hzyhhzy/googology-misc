import GM.Vast
import GraphMinor.GM19.Section2Proved

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM19 GraphMinor.Surface Set
namespace Paint
namespace Bare

variable {b0 : Charge} {j k : ℕ} {P : SCG.Upper.Frame j} {Q : SCG.Upper.Frame k}
  {S : Type} [TopologicalSpace S] {Ω I : Type} [Preorder Ω]
  {Y : Family P Ω} {D : Family P I} {s : P.Pt}
  {hS : IsSurface S} {hc : ConnectedSpace S} {Φ : GM19.Frame S}
  {x₀ : Ω} {Γ Γ' : GM19.Painting S} {h : S ≃ₜ S} {a : Set S → Set S} {φ : Set S → Ω}

def tagged (Y : Family P Ω) (x₀ : Ω) : Family P (Ω × Fin 6) where
  on s x := Y.on s x.1 ∨ x.1 = x₀
  grow e h := h.imp_left (Y.grow e)

theorem tag_paid (y : Paid b0 Y (· ≤ ·)) (x₀ : Ω) :
    Paid b0 (tagged Y x₀) (QuasiOrder.labelOrder Ω).le := by
  let D : Family P Ω := ⟨fun _ x => x = x₀,fun _ h => h⟩
  have t : Paid b0 D (· ≤ ·) := (Paid.finite y.vis (allOf P Unit) Eq (fun _ => rfl)).rename
    (f := fun _ => ()) (fun _ _ _ => trivial) (fun _ _ _ a b _ => le_of_eq (Eq.trans a (Eq.symm b)))
  have h : Paid b0 (⟨fun s x => Y.on s x ∨ x = x₀,fun e h => h.imp_left (Y.grow e)⟩ : Family P Ω)
      (· ≤ ·) := fixed_union y t (fun _ _ m => m)
  exact (h.product (Paid.finite y.vis (allOf P (Fin 6)) Eq (fun _ => rfl))).rename
    (f := id) (fun _ _ u => ⟨u,trivial⟩) (fun _ _ _ _ _ h => h)

omit [Preorder Ω] in
theorem tag_mem (m : ∀ e ∈ Γ.E, Y.on s (φ e)) (e : Set S) :
    (tagged Y x₀).on s (thinColour Φ Γ Γ' h a φ x₀ e) := by
  unfold thinColour
  split
  · rename_i g
    exact Or.inl (m _ g.choose_spec.1)
  split
  · exact Or.inr rfl
  split
  · rename_i g
    exact Or.inl (m _ g.choose_spec.1)
  exact Or.inr rfl

variable [WellQuasiOrderedLE Ω]

def colors (Y : Family P Ω) (hS : IsSurface S) (hc : ConnectedSpace S) (Φ : GM19.Frame S)
    (x₀ : Ω) : Palette P (thinScheme hS hc Φ x₀) where
  main := (tagged Y x₀).sum (tagged Y x₀)
  rim _ := tagged Y x₀

theorem rim_paid (y : Paid b0 Y (· ≤ ·)) (t : Φ.longSides) :
    Paid b0 ((colors Y hS hc Φ x₀).rim t) ((thinScheme hS hc Φ x₀).ΩS t.val).le := by
  have u : t.val ∉ Φ.shortSides := fun h => h.2 t.property.2
  change Paid b0 (tagged Y x₀) (if t.val ∈ Φ.shortSides then
    QuasiOrder.pointOrder (x₀,(5 : Fin 6)) else QuasiOrder.labelOrder Ω).le
  rw [ite_eq_right u]
  exact tag_paid y _

theorem allowed (T : IsThinning Φ Γ h Γ' a) (m : ∀ e ∈ Γ.E, Y.on s (φ e)) :
    (colors Y hS hc Φ x₀).Allows s (thinPainting T hS hc φ x₀) :=
  ⟨fun _ _ _ _ => tag_mem m _,fun _ _ _ _ => tag_mem m _,fun _ _ _ _ => tag_mem m _⟩

theorem thin_paid (y : Paid vast Y (· ≤ ·)) :
    Paid vast ((colors Y hS hc Φ x₀).accepted Set.univ) linear := by
  obtain ⟨Shat,_,⟨cap⟩⟩ := exists_cappedSurface _ S hS hc rfl
  have a := tag_paid y x₀
  exact all_vast cap (a.sum a) (rim_paid y)

#print axioms thin_paid

end Bare
end Paint

end
end SCG.GMT
