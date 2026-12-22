import GM.MarkedStatic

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

def spins (A : Motion Ω) (Y : Family P Ω) : Family P Ω where
  on s x := ∃ a p, Y.on s a ∧ x = A.act p a
  grow := by
    rintro s t x h ⟨a,p,m,rfl⟩
    exact ⟨a,p,Y.grow h m,rfl⟩

theorem spins_paid (c : A.Compatible (· ≤ ·)) (y : Paid highCharge Y (· ≤ ·)) :
    Paid highCharge (spins A Y) (· ≤ ·) := by
  have f := Paid.finite y.vis (allOf P Spin) Eq (fun _ => rfl)
  apply (y.product f).represent (fun x z => x = A.act z.2 z.1)
  · rintro s _ ⟨a,p,m,rfl⟩
    exact ⟨(a,p),⟨m,trivial⟩,rfl⟩
  rintro _ _ ⟨x,p⟩ ⟨y,q⟩ rfl rfl ⟨g,h⟩
  change p = q at h
  subst q
  exact (c _ _ g).2 _

def embed (U : Family P Ω) (ι : Ω ↪o Φ) := U.send ι (fun _ => True)

theorem Offer.move {Z : Family Q Φ} (a : Offer A Y U) (f : Base P Q) (z : Paid highCharge Z (· ≤ ·))
    (c : B.Compatible (· ≤ ·)) (d : A.Extends B ι) :
    Offer B (spins B Z) (embed (U.pull f) ι) := by
  refine ⟨c,spins_paid c z,⟨(a.meter.some.pull f).send ι.injective (fun _ => True)
    (fun _ _ _ _ r => ι.monotone r)⟩,?_,?_⟩
  · rintro s _ ⟨x,m,_,rfl⟩
    exact (d _).1.mpr (a.live _ _ m)
  rintro s _ ⟨x,m,_,rfl⟩
  obtain ⟨p,h,g⟩ := a.swap _ _ m
  exact ⟨p,h,_,g,trivial,(d _).2 p |>.symm⟩

def corrected (A : Motion Ω) (W : Form α β) (R : Patchwork Ω α β) (f : β → β) (t : β → Spin) :=
  W.base.relabel (fun e => A.act (t e).symm (R.φ (f e)))

variable {f : β → β}

theorem Copy.flex [Nonempty β] (c : Copy W R f t) (d : A.Compatible (· ≤ ·))
    (u : ∀ e ∈ W.marks, A.active (R.φ (f e))) :
    A.flex R (corrected A W R f t) ∧ A.flex (corrected A W R f t) R := by
  let S := corrected A W R f t
  have b : Simulated (A.roll t S) R ∧ Simulated R (A.roll t S) := by
    refine c.both rfl rfl ?_ (fun _ _ => rfl) ?_
    · intro e _
      rw [Motion.μ]
      by_cases m : e ∈ W.marks
      · exact ite_eq_left ((A.stays _ _).mpr (u e m))
      rw [c.off _ m,Motion.word_one,Spin.one]
      rfl
    intro e _
    change A.act (t e) (A.act (t e).symm (R.φ (f e))) = _
    rw [A.comp,Equiv.self_trans_symm]
    exact A.one _
  refine ⟨Motion.both (t := fun _ => 1) (u := t) d ?_,t,b.1⟩
  rw [Motion.roll_one]
  exact b.2

#print axioms Offer.move
#print axioms Copy.flex

end Marked

end Halls

end
end SCG.GMT
