import GM.GuestProof
import GM.BareBound
import GM.BareTopology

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

/-- The high alphabet can have full capacity Ω₃. The other internal
letters, above q, will have bounded multiplicity. -/
structure Core (Y H : Family P Ω) : Prop where
  full : Paid highCharge Y (· ≤ ·)
  incl : ∀ s x, H.on s x → Y.on s x
  meter : Nonempty (Meter H (· ≤ ·) Ω₃)

def markers (q : Ω) : List ((Ω × Fin 6) ⊕ (Ω × Fin 6)) :=
  [.inl (q,3),.inr (q,4)]

def twos (Y : Family P Ω) (q : Ω) : Family P (Ω × Fin 6) where
  on s x := x = (q,1) ∨ Y.on s x.1 ∧ q ≤ x.1 ∧ x.2 = 3
  grow e u := u.imp_right fun h => ⟨Y.grow e h.1,h.2⟩

def threes (Y H : Family P Ω) (q : Ω) : Family P (Ω × Fin 6) where
  on s x := (H.on s x.1 ∨ Y.on s x.1 ∧ q ≤ x.1) ∧ x.2 = 4
  grow e u := ⟨u.1.imp (H.grow e) (fun h => ⟨Y.grow e h.1,h.2⟩),u.2⟩

variable [WellQuasiOrderedLE Ω]

def focus (Y H : Family P Ω) (hS : IsSurface S) (hc : ConnectedSpace S)
    (Φ : GM19.Frame S) (q : Ω) : Palette P (thinScheme hS hc Φ q) where
  main := (twos Y q).sum (threes Y H q)
  rim _ := tagged Y q

theorem survive {x : Ω × Fin 6}
    (p : (erase (focus Y H hS hc Φ q) (markers q)).tri.on s x) : H.on s x.1 ∧ x.2 = 4 := by
  obtain ⟨⟨u,b⟩,v⟩ := p
  refine ⟨u.resolve_right (fun d => ?_),b⟩
  exact v (.inr (q,4)) (by simp [markers]) (.right ⟨d.2,b.symm⟩)

theorem auxiliary {x : Ω × Fin 6}
    (p : (erase (focus Y H hS hc Φ q) (markers q)).bin.on s x) : x = (q,1) := by
  obtain ⟨u,v⟩ := p
  apply Or.resolve_right u
  exact fun d => v (.inl (q,3)) (by simp [markers]) (.left ⟨d.2.1,d.2.2.symm⟩)

theorem Core.budget (c : Core Y H) :
    Budget (focus Y H hS hc Φ q) (markers q) := by
  have a := tag_paid c.full q
  refine ⟨⟨(a.sum a).sub ?_,rim_paid c.full⟩,?_,⟨⟨?_,?_⟩⟩⟩
  · rintro s (x|x) h
    · rcases h with rfl|h
      · exact Or.inr rfl
      exact Or.inl h.1
    exact Or.inl (h.1.elim (c.incl _ _) (·.1))
  · rintro (x|x) _ <;> exact mem_univ _
  · intro s t u v du dv
    rw [auxiliary du,auxiliary dv]
    exact ⟨le_rfl,rfl⟩
  exact c.meter.some.map Prod.fst (fun _ _ h => (survive h).1)
    (fun _ _ _ u v a => ⟨a,(survive u).2.trans (survive v).2.symm⟩)

#print axioms Core.budget

end Bare
end Paint

end
end SCG.GMT
