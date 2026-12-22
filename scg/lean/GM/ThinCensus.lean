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

structure Plan (Y H : Family P Ω) (s : P.Pt) (N : ℕ) (q : Ω) (Γ : GM19.Painting S)
    (φ : Set S → Ω) : Prop where
  all : ∀ e ∈ Γ.E, Y.on s (φ e)
  inner : ∀ e ∈ Γ.E, Painting.IsInternal e → q ≤ φ e ∨ (tilde e).ncard = 3 ∧ H.on s (φ e)
  rare : ∀ f : Fin N → Set S, Function.Injective f →
    (∀ i, f i ∈ Γ.E ∧ Painting.IsInternal (f i) ∧ q ≤ φ (f i)) → False

variable {T : IsThinning Φ Γ h Γ' a}

theorem pairs (T : IsThinning Φ Γ h Γ' a) (φ : Set S → Ω) (q : Ω)
    (u : Painting.IsInternal e) (b : (tilde e).ncard = 2) :
    thinColour Φ Γ Γ' h a φ q e = (q,1) ∨
    ∃ c ∈ Γ.E, Painting.IsInternal c ∧ (tilde c).ncard = 2 ∧ h '' c = e ∧
      thinColour Φ Γ Γ' h a φ q e = (φ c,3) := by
  have g : e ∉ Φ.shortSides := by
    intro m
    obtain ⟨x,r⟩ := m.1.1
    exact isInternal_iff_not_border.mp u ⟨x,r,(m.1.2.1 r).1⟩
  by_cases z : ∃ c ∈ Γ.E, (tilde c).ncard = 2 ∧ h '' c = e
  · obtain ⟨c,m,v,rfl⟩ := z
    refine Or.inr ⟨c,m,isInternal_iff_not_border.mpr (fun k =>
      isInternal_iff_not_border.mp u ((isBorder_image h).mpr k)),v,rfl,?_⟩
    rw [thinColour_two T m v g,ite_eq_left u]
  left
  rw [thinColour,dite_eq_right (no_three_of_size T b),ite_eq_right g,dite_eq_right z]

variable [WellQuasiOrderedLE Ω]

theorem Plan.fits (l : Plan Y H s N q Γ φ) (T : IsThinning Φ Γ h Γ' a) :
    (focus Y H hS hc Φ q).Allows s (thinPainting T hS hc φ q) := by
  refine ⟨?_,?_,fun _ _ _ _ => tag_mem l.all _⟩
  · intro e _ u b
    change (twos Y q).on s (thinColour Φ Γ Γ' h a φ q e)
    rcases pairs T φ q u b with g|⟨c,m,i,v,_,g⟩
    · exact Or.inl g
    rw [g]
    exact Or.inr ⟨l.all _ m,(l.inner c m i).resolve_right (fun h => by omega),rfl⟩
  intro e k u b
  change (threes Y H q).on s (thinColour Φ Γ Γ' h a φ q e)
  obtain ⟨c,m,v,rfl⟩ := T.three_surj _ k b
  rw [thinColour_three T m v]
  exact ⟨(l.inner c m (internal_of_three Γ m v)).elim
    (fun w => Or.inr ⟨l.all _ m,w⟩) (fun w => Or.inl w.2),rfl⟩

theorem Plan.few (l : Plan Y H s N q Γ φ) (T : IsThinning Φ Γ h Γ' a) :
    ∀ p ∈ markers q, Few N p (thinPainting T hS hc φ q) := by
  intro p k f i data
  simp only [markers,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl|rfl
  · have source : ∀ j, ∃ c ∈ Γ.E, Painting.IsInternal c ∧ q ≤ φ c ∧ h '' c = f j := by
      intro j
      obtain ⟨_,u,b,z⟩ := data j
      change q ≤ (thinColour Φ Γ Γ' h a φ q (f j)).1 ∧
        (3 : Fin 6) = (thinColour Φ Γ Γ' h a φ q (f j)).2 at z
      rcases pairs T φ q u b with g|⟨c,m,v,_,r,g⟩
      · simp [g] at z
      rw [g] at z
      exact ⟨c,m,v,z.1,r⟩
    choose d m v z r using source
    exact l.rare d (fun j k e => i ((r j).symm.trans ((congrArg (Set.image h) e).trans (r k))))
      (fun j => ⟨m j,v j,z j⟩)
  have source : ∀ j, ∃ c ∈ Γ.E, Painting.IsInternal c ∧ q ≤ φ c ∧ a c = f j := by
    intro j
    obtain ⟨w,_,b,z⟩ := data j
    obtain ⟨c,m,v,r⟩ := T.three_surj _ w b
    have g : q ≤ (thinColour Φ Γ Γ' h a φ q (f j)).1 := z.1
    rw [← r,thinColour_three T m v] at g
    exact ⟨c,m,internal_of_three Γ m v,g,r⟩
  choose d m v z r using source
  exact l.rare d (fun j k e => i ((r j).symm.trans ((congrArg a e).trans (r k))))
    (fun j => ⟨m j,v j,z j⟩)

#print axioms Plan.few

end Bare
end Paint

end
end SCG.GMT
