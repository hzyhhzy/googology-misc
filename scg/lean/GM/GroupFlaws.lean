import GM.Parcel
import GM.Normalize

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

open SCG.Buchholz
variable {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}
  {d d' : O} {x y : ColouredPainting χ}

variable {T : Palette P χ} {m : Account T d} {f : Base P Q}
  {A : Set (ColouredPainting χ)} [T2Space S]
  {K H U : GM19.Drawing S} {g : S ≃ₜ S} {n : ℕ}

variable [T2Space Shat] {hd : χ.IsDisjoint}
  {F : Family P (ColouredPainting χ)} {test : TangleDatum cap χ → Prop}
open Topology GM11

theorem collect [Finite I] (p : I → TangleDatum cap χ → Prop)
    (g : ∀ i, Repair b0 hd F θ (p i)) (h : ∀ D, test D → ∃ i, p i D) :
    Repair b0 hd F θ test := by
  choose W e r using g
  refine ⟨join W,Good.join e,?_⟩
  intro s D d a
  obtain ⟨i,b⟩ := h D a
  obtain ⟨M,k,u⟩ := r i s D d b
  exact ⟨M,k,i,u⟩

theorem group_flaws (n : ℕ) (q : GM19.Drawing S → Prop)
    (r : GM19.Drawing S → TangleDatum cap χ → Prop)
    (g : ∀ K, q K → Repair b0 hd F θ (r K))
    (w : ∀ D, test D → ∃ K, IsFeature χ.Φ K ∧ K.V.ncard + K.E.ncard ≤ n ∧ q K ∧
      ∀ H, FeatureEquiv χ.Φ H K → r H D) : Repair b0 hd F θ test := by
  obtain ⟨U,e,z⟩ := GM19.theorem_5_2_proof S χ.isSurface χ.connected χ.Φ n
  have : Finite U := e.to_subtype
  let J := {u : U // ∃ K, q K ∧ FeatureEquiv χ.Φ u.val K}
  refine collect (I := J) (fun i => r i.property.choose)
    (fun i => g _ i.property.choose_spec.1) ?_
  intro D h
  obtain ⟨K,k,m,p,a⟩ := w _ h
  obtain ⟨H,t,b⟩ := z K k m
  let i : J := ⟨⟨H,t⟩,K,p,b⟩
  exact ⟨i,a _ (common i.property.choose_spec.2 b)⟩

#print axioms group_flaws

end Paint

end
end SCG.GMT
