import GM.ThinBudget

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

open SCG.Buchholz Pins
variable {H : Family P Ω} {A : Motion Ω} {q : Ω} {N : ℕ} {t : Set S → Spin} {e : Set S}

structure Action (A : Motion Ω) (H : Family P Ω) (q : Ω) : Prop where
  compat : A.Compatible (· ≤ ·)
  rigid : ¬A.active q
  live : ∀ s x, H.on s x → A.active x
  swap : ∀ s x, H.on s x → ∃ p, Pivot.Flip p ∧ H.on s (A.act p x)

def axis (a : A.Compatible (· ≤ ·)) : Pivot (QuasiOrder.labelOrder Ω) where
  active x := A.active x.1
  act p x := (A.act p x.1,x.2)
  one := fun _ => Prod.ext (A.one _) rfl
  comp := fun p u _ => Prod.ext (A.comp p u _) rfl
  stays := fun p _ => A.stays p _
  still := fun p _ h => Prod.ext (A.still p _ h) rfl
  compat := fun _ _ m =>
    ⟨(a _ _ m.1).1,fun p => ⟨(a _ _ m.1).2 p,m.2⟩⟩
  valid := fun _ _ _ => mem_univ _

variable [WellQuasiOrderedLE Ω]

theorem access (c : Core Y H) (b : Action A H q) :
    Pivot.Guests.Access (axis b.compat) (focus Y H hS hc Φ q) (markers q) := by
  refine ⟨c.budget,?_,?_,?_⟩
  · rintro s x ⟨u,v⟩ k
    have z : H.on s x.1 := Or.resolve_right u (fun m => b.rigid ((b.compat _ _ m.2).1.mpr k))
    obtain ⟨p,f,m⟩ := b.swap _ _ z
    exact ⟨p,f,Or.inl m,v⟩
  · simp only [markers,List.mem_cons,List.not_mem_nil,Sum.inr.injEq,reduceCtorEq,
      false_or,or_false]
    rintro x rfl
    exact b.rigid
  exact fun _ _ h => b.live _ _ (survive h).1

#print axioms access

end Bare
end Paint

end
end SCG.GMT
