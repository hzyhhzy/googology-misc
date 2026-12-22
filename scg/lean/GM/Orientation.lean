import GM.Separate
import GraphMinor.GM19.Section15a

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

def positive (o : SurfaceOrientation S) (x : ColouredPainting χ) :=
  ∀ e ∈ x.Γ.E, (tilde e).ncard = 3 → ∀ a b c : S, x.Γ.γ e = [a,b,c] → o.pos (closure e) a b c

def Together (A : Set (ColouredPainting χ)) :=
  ¬IsOrientableSurface S ∨ ∃ o : SurfaceOrientation S, ∀ x ∈ A, positive o x

def classOf (A : Set (ColouredPainting χ)) : Set (ColouredPainting χ) :=
  {y | ∃ x ∈ A, ∃ f : S ≃ₜ S, IsFramePreservingHomeo χ.Φ f ∧ IsColouredImage f x y}

variable {A : Set (ColouredPainting χ)} {T : Palette P χ}

theorem Together.map {χ' : ColourScheme S β} (h : Together A)
    (m : LabelMap χ χ') : Together (m.map '' A) := by
  rcases h with u|⟨o,g⟩
  · exact Or.inl u
  exact Or.inr ⟨o,by rintro _ ⟨z,k,rfl⟩; exact g z k⟩

variable [T2Space S]

theorem in_class (h : x ∈ A) : x ∈ classOf A :=
  ⟨x,h,_,IsFramePreservingHomeo.refl' _,IsColouredImage.refl' _⟩

-- Adapted from GraphMinor/GM19/Section15a.lean (isPaintingClass_imageClass).
-- GraphMinor commit 6b9cb9d, Apache-2.0, see LICENSE-GraphMinor.
-- Reworked for arbitrary indexed families and pairwise rank transfer.

theorem Together.closed (h : Together A) : IsPaintingClass χ (classOf A) := by
  refine ⟨?_,?_⟩
  · rcases h with u|⟨o,g⟩
    · exact Or.inl u
    refine Or.inr ⟨o,?_⟩
    rintro y ⟨x,b,f,hf,i⟩ e he h3 u v w hγ
    exact i.oriented hf (g x b) he h3 hγ
  rintro y ⟨x,b,f,hf,i⟩ g z hg l
  exact ⟨x,b,f.trans g,hf.comp hg,i.comp l⟩

def Due (a : Account T d) (cap : IsCappedSurface S Shat) (b0 : Charge) :=
  ticket b0 j (a.level cap + 1)

def Solved (a : Account T d) (cap : IsCappedSurface S Shat) (b0 : Charge) :=
  ∀ A, Together A → Ranked (T.accepted A) linear (Due a cap b0)

theorem separate (a : Account T d) (cap : IsCappedSurface S Shat)
    (h : ∀ t : Set S → ℕ, (Separate.scheme χ t).IsDisjoint →
      ∀ A, IsPaintingClass (Separate.scheme χ t) A →
      Ranked ((Separate.adjust t T).accepted A) linear (Due (Separate.account t a) cap b0)) :
    Solved a cap b0 := by
  intro A g
  obtain ⟨t,e⟩ := Set.countable_iff_exists_injOn.mp χ.Φ.finite_sides.countable
  let m := Separate.mark χ t
  obtain ⟨r⟩ := h t (Separate.apart χ e) _ (g.map m).closed
  refine ⟨r.map m.map ?_ (fun _ _ _ _ _ k => Separate.back t k)⟩
  exact fun s x u => ⟨in_class (mem_image_of_mem _ u.1),Separate.allowed t u.2⟩

#print axioms separate

end Paint

end
end SCG.GMT
