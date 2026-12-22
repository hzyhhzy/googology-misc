import HardyGM.FlexVacant

namespace SCG.Hardy
open scoped Classical
noncomputable section
open Upper Buchholz GraphMinor GraphMinor.GM04 GraphMinor.GM18
open SCG.GMT TreesOf Costs GraphMinor.Surface
namespace Flex
open PaintCost.Wallet

variable {j k c i m n d : ℕ} {P : Frame j} {Q : Frame k}
  {I J α β Ω Φ : Type} [Preorder Ω] [Preorder Φ]
  {F G : Fare} {w : Lane} {A : Motion Ω} {V : Motion Φ}
  {D : Family P I} {M : P.Pt → ℕ} {time z L : I → ℕ}
  {Y U : Family P (Stamped Ω)} {value h : Stamped Ω → ℕ}
  {s : P.Pt} {a : O} {q : Ω} {x : I}

open Halls Halls.Marked Set
variable {r b e : ℕ} {𝓕 𝓗 𝓚 : ℕ → Set (Form α β)}
    {H : I → Patchwork Ω α β} {J₀ : I → Set β}
    {T : Stock P A} {T' : Stock P V}

open GraphMinor.GM20 GraphMinor.GM10 Hypergraph

variable {X₀ : GradedSurface} {S : Type} [TopologicalSpace S]
  {C : CuffParam X₀.S} {R : Patchwork Ω α β} {B : Side X₀ C R}
  {Γ : I → GM20.Painting S} {φ : I → Set S → Ω}
  {g : ℕ → ℕ} {N : ℕ}

open GM20.Thin

/-- GM XX §8: chord replacement neither adds nodes nor increases the
number of cells. This preserves the source size and each input cost. -/
theorem Sharp.compress [WellQuasiOrderedLE Ω] (a : Sharp m F)
    (hs : IsSurface S) (hc : ConnectedSpace S)
    {a₀ b₀ c₀ : ℕ} (na : a₀ ≤ m) (nb : b₀ ≤ m) (nc : c₀ ≤ m) (nm : n ≤ m)
    (model : Nonempty (S ≃ₜ SurfaceModel a₀ b₀ c₀))
    (v : Ready F P M w c) (u : Funds T w c M i) (d : Clocked k F w D time L z)
    (rigid : ¬A.active q)
    (sz : ∀ s x, D.on s x → (Γ x).N.ncard ≤ z x ∧ (Γ x).C.ncard ≤ z x)
    (scheme : ∀ s x, D.on s x → Halls.Plan
      (T.full (time x) (L x)) (T.live (time x) (L x)) s n q (Γ x) (φ x))
    (l : ∀ x, (Γ x).IsThreeConnected) :
    Posted w c (D.subset (fun x => (Γ x).C.Nonempty)) (Records (Halls.loose A Γ φ) time)
      M (i+F.steps) (fun x => F.gain (z x)*L x) := by
  have : T2Space S := hs.2.1
  choose Z hZ using fun x => exists_chordData (Γ x)
  let p x := (Γ x).C.Nonempty
  let Γ' (x : Subtype p) := GM20.Thin.painting (Γ x.val) (Z x.val) (hZ x.val)
  let φ' (x : Subtype p) (e : Set S) := φ x.val (back (Γ x.val) (Z x.val) e)
  have room (s) (x : Subtype p) (e : (D.cut p).on s x) :
      F.initial w.top ≤ z x.val ∧
      (Γ' x).V.ncard ≤ z x.val ∧ (Γ' x).E.ncard ≤ z x.val := by
    obtain ⟨h,t⟩ := sz s x.val e
    refine ⟨d.start _ _ e,h,?_⟩
    unfold Γ'
    rw [painting_E]
    exact (ncard_image_le (Γ x.val).finite_cells).trans t
  obtain ⟨b,t,r⟩ := u.meter
  have y := a (D := D.cut p) (L := L ∘ Subtype.val) (A := A) (q := q)
    hs hc na nb nc nm model Γ' φ' v u.stage u.paid r t
    (fun m h => ⟨u.compat,rigid,u.active m h,u.flip m h⟩)
    (d.size.pre Subtype.val) (fun x => d.pos x.val) room
    (fun s x g => (scheme s x.val g).compress (hZ _))
    (fun x => isInternallyThreeConnected hs (hZ _) (l _) x.property)
  refine y.represent (fun x j => x = j.val)
    (fun s x e => ⟨⟨x,e.2⟩,e.1,rfl,le_rfl⟩) ?_
  rintro _ _ x y rfl rfl (⟨t,v,e,o,g⟩|b)
  · left
    refine ⟨_,v,_,transfer_roll A t (φ x.val) (hZ _) (hZ _) o,fun c hc => ?_⟩
    have h := g (τ (Z x.val) c) (by unfold Γ'; rw [painting_E]; exact ⟨_,hc,rfl⟩)
    simp only [Paint.Bare.act, Paint.Pivot.step,φ',tilde_τ (hZ x.val) hc,
      back_τ (hZ x.val) hc,Function.comp_apply] at h ⊢
    exact h
  exact Or.inr b

#print axioms Sharp.compress

end Flex
end
end SCG.Hardy
