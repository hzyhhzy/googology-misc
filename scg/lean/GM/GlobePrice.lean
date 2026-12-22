import GM.Tint

namespace SCG.GMT
noncomputable section
open scoped Classical
open SCG.Graph Set
namespace Cubic
variable {V W : Type} [Fintype V] [Fintype W] {G : SCG.Graph V}
  {v w x y z r a b c : V}
  {i j k : Slot} {σ τ : Spin}
open GraphMinor.Surface GraphMinor Topology
variable {d e : Dart V} {u t : Globe}

namespace Mosaic
variable {m : Mosaic G} {L : Slot → Set V} {l : Link G v r σ L}
open GM19
variable {K H J : Set Globe} {s : V → Spin}

open SCG.Upper Paint Paint.Bare Paint.Pins
variable {Ω : Type} [Preorder Ω] [WellQuasiOrderedLE Ω] {q : Ω} {f : V → Ω}
  {o : SurfaceOrientation Globe}

variable {n : ℕ} {P : SCG.Upper.Frame n} {Y Z : Family P Ω} {a : P.Pt}

def oriented (o : SurfaceOrientation Globe) (q : Ω) : Set (ColouredPainting (scheme q)) :=
  {x | Paint.positive o x ∧ Companions x.Γ ∧ ∀ p ∈ markers q, Few 2 p x}

def pool (Y Z : Family P Ω) (o : SurfaceOrientation Globe) (q : Ω) :=
  (focus Y Z surface connected border q).accepted (oriented o q)

theorem price (c : Paint.Bare.Core Y Z) (o : SurfaceOrientation Globe) (q : Ω) :
    Paid highCharge (pool Y Z o q) linear := by
  obtain ⟨Shat,_,⟨cap⟩⟩ := exists_cappedSurface _ Globe surface connected rfl
  exact Pins.paid (N := 2) cap ⟨o⟩ c.budget (Or.inr ⟨o,fun _ h => h.1⟩)
    (fun _ h => h.2.1) (fun _ h => h.2.2)

theorem member (m : Mosaic G) (s : V → Spin) (f : V → Ω) (q : Ω)
    (p : ∀ v, m.aligned o v (s v)) (r : {v | q ≤ f v}.Subsingleton)
    (b : ∀ v, Z.on a (f v) ∨ Y.on a (f v) ∧ q ≤ f v) :
    (pool Y Z o q).on a (m.tint s f q) := by
  refine ⟨⟨m.positive p f q,m.companion s,m.rare s q f r⟩,?_,?_,
    fun _ _ t _ => (empty_side border t.property.1).elim⟩
  · intro K _ _ h
    rw [m.tint_two s f q h]
    exact Or.inl rfl
  intro K u _ h
  obtain ⟨v,rfl⟩ := m.all_hubs (s := s) u h
  rw [m.tint_hub]
  exact ⟨b v,rfl⟩

#print axioms price
#print axioms member

end Mosaic

end Cubic

end
end SCG.GMT
