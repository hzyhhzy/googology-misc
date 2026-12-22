import GM.MarkedHull
import GM.MarkedCode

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

structure Spots (Γ : GM20.Painting S) (f : Set S → β) (J : Set β) (n : ℕ) : Prop where
  three : ∀ c ∈ Γ.C, ¬GM20.Painting.IsBorder c → f c ∈ J → (tilde c).ncard = 3
  bound : ∃ b : Set β, b.Finite ∧ b.ncard ≤ n ∧
    ∀ c ∈ Γ.C, ¬GM20.Painting.IsBorder c → f c ∉ J → f c ∈ b

variable {Γ : GM20.Painting S} {f : Set S → β}

theorem Spots.delete (a : Spots Γ f L K) (m : Leaves L J N) (l : L.Finite) :
    Spots Γ f J (K + N) := by
  obtain ⟨b,d,q,u⟩ := a.bound
  refine ⟨fun _ g k z => a.three _ g k (m.sub z),b ∪ (L \ J),d.union l.sdiff,
    (Set.ncard_union_le _ _).trans (Nat.add_le_add q m.few),?_⟩
  intro c i j h
  by_cases w : f c ∈ L
  · exact Or.inr ⟨w,h⟩
  exact Or.inl (u _ i j w)

theorem Spots.rare (a : Spots Γ f J N) (z : InjOn f Γ.C)
    (g : Fin (N+1) → Set S) (i : Function.Injective g)
    (r : ∀ k, g k ∈ Γ.C ∧ ¬GM20.Painting.IsBorder (g k) ∧ f (g k) ∉ J) : False := by
  obtain ⟨b,d,q,u⟩ := a.bound
  let m : Fin (N+1) → b := fun k => ⟨f (g k),u _ (r k).1 (r k).2.1 (r k).2.2⟩
  have w : Function.Injective m := fun x y h =>
    i (z (r x).1 (r y).1 (congrArg Subtype.val h))
  have : Finite b := d.to_subtype
  have p := Nat.card_le_card_of_injective m w
  rw [Nat.card_fin,Nat.card_coe_set_eq] at p
  omega

def SurfaceSet (X : GradedSurface) (K : ℕ) : Set (Form α β) :=
  {W | ∃ (Γ : GM20.Painting X.S) (h : GM20.Hull (X := X) Γ W.base.G.toHypergraph),
    IsHulledBy W.base h ∧ Spots Γ h.cell W.marks K}

theorem surface_static : GM20.WellBehaved (covers (SurfaceSet (α := α) (β := β) X K)) := by
  apply (theorem_9_1_proof X).mono
  rintro _ ⟨W,⟨Γ,h,b,_⟩,rfl⟩
  exact ⟨Γ,h,b⟩

omit [Preorder Ω] in
theorem Fits.choose_side (d : Fits (SurfaceSet X K) N R J) (F : CuffParam X.S) :
    ∃ B : Side X F (mark J R), Spots B.Γ B.h.cell J (K+N) := by
  obtain ⟨W,⟨Γ,h,b,z⟩,m,u⟩ := d
  obtain ⟨B,g,l⟩ := exact_side X F b (m.trans (isCompletionOf_relabel R _))
  refine ⟨B,?_⟩
  rw [l,g]
  exact z.delete u (W.base.G.edgeSet_finite.subset W.subset)

#print axioms Fits.choose_side

end Marked

end Halls

end
end SCG.GMT
