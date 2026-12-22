import GM.PinMap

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

variable {T : Palette P χ} {m : Account T d} {a b l : O}
  {f : Base P Q} {A : Set (ColouredPainting χ)}
  {S' Shat' : Type} [TopologicalSpace S'] [TopologicalSpace Shat']
  {χ' : ColourScheme S' β} {T' : Palette P χ'} {cap' : IsCappedSurface S' Shat'}


namespace Pins
variable {N : ℕ} {q : α ⊕ α} {v : List (α ⊕ α)} {e : Set S}
  {z : ColouredPainting χ'} {q' : β ⊕ β} {u : List (β ⊕ β)}

theorem Recode.paid {map : α ⊕ α → β ⊕ β} (r : Recode χ χ' map)
    (h : ∀ s a, T'.main.on s a → ∃ b, T.main.on s b ∧ map b = a)
    (p : Paid b0 T.main (insideRel χ)) : Paid b0 T'.main (insideRel χ') :=
  p.represent (fun a b => map b = a) h (by rintro _ _ _ _ rfl rfl u; exact r.mono u)

open Separate

def tagging (χ : ColourScheme S α) (t : Set S → ℕ) : Recode χ (scheme χ t) move :=
  ⟨put 0,put 1,put_inj _,put_inj _,fun _ => rfl,fun _ => rfl,rfl,rfl⟩

theorem Budget.tag (b : Budget T v) (t : Set S → ℕ) :
    Budget (adjust t T) (v.map move) := by
  have h : ∀ s a, (adjust t T).main.on s a → ∃ z, T.main.on s z ∧ move z = a := by
    rintro _ _ ⟨_,i,_,rfl⟩
    exact ⟨_,i,rfl⟩
  refine ⟨⟨(tagging χ t).paid h b.funded.main,?_⟩,(tagging χ t).legal b.legal,
    ⟨(tagging χ t).transfer b.clean.some h⟩⟩
  intro k
  apply (b.funded.rim k).represent (fun a z => put (2+t k.val) z = a)
  · rintro _ _ ⟨_,i,_,rfl⟩
    exact ⟨_,i,rfl⟩
  rintro _ _ _ _ rfl rfl u
  exact ⟨_,_,rfl,rfl,u⟩

theorem Few.tag (w : Few N q x) (t : Set S → ℕ) : Few N (move q) ((mark χ t).map x) := by
  refine w.transport id ?_
  rintro e ⟨i,u,k⟩
  refine ⟨e,⟨i,u,?_⟩,rfl⟩
  change matchAt (scheme χ t) (move q) _ ((mark χ t).col x e) at k
  cases q with
  | inl a =>
    change (tilde e).ncard = 2 ∧ (scheme χ t).Ω2.le (put 0 a) _ at k
    rw [LabelMap.col_two _ _ u k.1] at k
    exact ⟨k.1,(tagging χ t).le₂.mp k.2⟩
  | inr a =>
    change (tilde e).ncard = 3 ∧ (scheme χ t).Ω3.le (put 1 a) _ at k
    rw [LabelMap.col_three _ _ u k.1] at k
    exact ⟨k.1,(tagging χ t).le₃.mp k.2⟩

theorem Scarce.tag (r : Scarce A N v) (t : Set S → ℕ) :
    Scarce ((mark χ t).map '' A) N (v.map move) := by
  rintro _ ⟨x,i,rfl⟩ q k
  obtain ⟨p,l,rfl⟩ := List.mem_map.mp k
  exact (r _ i _ l).tag _

#print axioms Scarce.tag
#print axioms Budget.tag

end Pins

end Paint

end
end SCG.GMT
