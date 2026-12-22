import GM.MarkedOffer

namespace SCG.GMT
noncomputable section
open scoped Classical
open GraphMinor GraphMinor.GM04

open SCG.Upper GraphMinor.GM18
variable {b0 : Charge}
variable {α β Ω Φ I : Type} [Preorder Ω] [Preorder Φ] {j k : ℕ}
  {P : Frame j} {Q : Frame k} {D : Family P I}
  {C C₁ C₂ : Family P (PartialPatchwork Ω α β)} {Y : Family P Ω}
  {Z : Family P Φ} {ι : Ω ↪o Φ} {s s' : P.Pt}
open GraphMinor.GM20 GraphMinor.Surface Set
open Paint (vast)
namespace Halls
variable {S : Type} [TopologicalSpace S] {X : GradedSurface} {K θ : ℕ}
  {G : I → Patchwork Ω α β} {F : CuffParam X.S} {H : Patchwork Ω α β}

open SCG.Buchholz (Ω₃)
open GraphMinor.GM10 Hypergraph
namespace Marked
variable {A : Motion Ω} {B : Motion Φ} {U : Family P Ω} {V : Family P Φ}
  {R T : Patchwork Ω α β} {N : ℕ} {J J' L L' : Set β} {t : β → Spin}
  {M : I → Set β} {e : β}

variable {𝓕 𝓗 𝓚 : Set (Marked.Form α β)} {W : Form α β}

theorem Rated.tracked_price [Nonempty β] (h : Rated 𝓕) (a : Offer A Y U) :
    A.Price highCharge (tracked U 𝓕) := by
  intro k Q g Φ _ ι Z z w B b d
  have y := a.move g z b d
  apply h.bridge 0 y (fun R T _ => B.flex R T ∧ B.flex T R)
  · rintro s R ⟨q,X,⟨W,m,f,t,c,r⟩,l⟩
    have p := c.finish l
    have u : ∀ e ∈ W.marks, (embed (U.pull g) ι).on s (R.φ (f e)) := by
      intro e j
      obtain ⟨x,h,v⟩ := r e j
      exact ⟨x,h,trivial,(l.φ_eq (c.mem (W.subset j)) v).symm⟩
    refine ⟨corrected B W R f t, W.marks, ⟨W,m,isCompletionOf_relabel _ _,Leaves.refl _⟩,
      ⟨?_,?_⟩,p.flex b (fun e j => y.live _ _ (u _ j))⟩
    · intro e j
      exact ⟨_,(t e).symm,q _ (p.mem j),rfl⟩
    intro e j
    refine ⟨t e,?_⟩
    change (embed (U.pull g) ι).on s (B.act (t e) (B.act (t e).symm (R.φ (f e))))
    rw [B.comp,Equiv.self_trans_symm]
    rw [show B.act (Equiv.refl _) (R.φ (f e)) = R.φ (f e) from B.one _]
    exact u _ j
  rintro R T V W _ _ ⟨m,_⟩ ⟨_,n⟩ ⟨t,_,p⟩
  exact Motion.trans b m (Motion.trans b ⟨t,p⟩ n)

#print axioms Rated.tracked_price

end Marked

end Halls

end
end SCG.GMT
