import GM.Hulled
import GraphMinor.GM20.Section4d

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

open GraphMinor.GM10 Hypergraph
variable {𝓕 𝓕₁ 𝓕₂ : Set (UnlabeledPatchwork α β)}

structure Steady (b0 : Charge) (𝓕 : Set (UnlabeledPatchwork α β)) : Prop where
  static : GM20.WellBehaved 𝓕
  pay : Behaves b0 𝓕

namespace Steady

theorem mono (h : Steady b0 𝓕₁) (e : 𝓕₂ ⊆ 𝓕₁) : Steady b0 𝓕₂ := by
  refine ⟨h.static.mono e,?_⟩
  intro _ _ _ _ _ _ _ _ y G u a
  refine h.pay y G u ?_
  intro s i d
  obtain ⟨g,m,c⟩ := a s i d
  exact ⟨g,e m,c⟩

theorem completions (h : Steady b0 𝓕) : Steady b0 (GM20.completions Unit 𝓕) := by
  refine ⟨h.static.completions,?_⟩
  intro _ _ _ _ _ _ _ _ y G u a
  refine h.pay y G u ?_
  intro s i d
  obtain ⟨_,⟨g,m,c⟩,l⟩ := a s i d
  exact ⟨g,m,c.trans l⟩

theorem unite (h : Steady b0 𝓕₁) (g : Steady b0 𝓕₂) :
    Steady b0 (𝓕₁ ∪ 𝓕₂) := by
  refine ⟨h.static.union g.static,?_⟩
  intro j P Ω I _ _ Y D y G u a
  let V (S : Set (UnlabeledPatchwork α β)) :=
    D.subset (fun i => G i ∈ GM20.completions Ω S)
  have v {S} (k : Steady b0 S) : Paid b0 (V S) (Grove.sim G) :=
    k.pay y G (fun _ _ m => u _ _ m.1) (fun _ _ m => m.2)
  refine fixed_union (v h) (v g) ?_
  intro s i d
  obtain ⟨p,m|m,c⟩ := a s i d
  · exact Or.inl ⟨d,p,m,c⟩
  exact Or.inr ⟨d,p,m,c⟩

theorem iUnion_lt {𝓕 : ℕ → Set (UnlabeledPatchwork α β)} (n : ℕ)
    (h : ∀ i < n, Steady b0 (𝓕 i)) : Steady b0 (⋃ i, ⋃ _ : i < n, 𝓕 i) := by
  refine ⟨GM20.WellBehaved.iUnion_lt n (fun i j => (h i j).static),?_⟩
  intro j P Ω I _ _ Y D y G u a
  refine Paid.tile y.vis (fun i (k : Fin n) => G i ∈ GM20.completions Ω (𝓕 k.val))
    (fun k => (h k.val k.isLt).pay y G (fun _ _ m => u _ _ m.1) (fun _ _ m => m.2)) ?_
  intro s i d
  obtain ⟨p,m,c⟩ := a s i d
  simp only [mem_iUnion,exists_prop] at m
  obtain ⟨t,e,g⟩ := m
  exact ⟨⟨t,e⟩,p,g,c⟩

theorem by_code (h : Steady b0 𝓕₁) (w : GM20.WellBehaved 𝓕₂)
    (a : ∀ (Ω₂ : Type) [Preorder Ω₂], WellQuasiOrderedLE Ω₂ →
      ∃ (Ω₁ : Type) (_ : Preorder Ω₁) (_ : WellQuasiOrderedLE Ω₁)
        (R : Patchwork Ω₂ α β → Patchwork Ω₁ α β → Prop),
        (∀ Q ∈ GM20.completions Ω₂ 𝓕₂, ∃ Q' ∈ GM20.completions Ω₁ 𝓕₁, R Q Q') ∧
        (∀ Q ∈ GM20.completions Ω₂ 𝓕₂, ∀ Q' ∈ GM20.completions Ω₂ 𝓕₂,
          ∀ S S', R Q S → R Q' S' → Simulated S S' → Simulated Q Q') ∧
        ∀ {j} {P : SCG.Upper.Frame j} {Y : Family P Ω₂}, Paid b0 Y (· ≤ ·) →
          ∃ V : Family P Ω₁, Paid b0 V (· ≤ ·) ∧
            ∀ s Q S, R Q S → uses Y s Q → uses V s S) :
    Steady b0 𝓕₂ := by
  refine ⟨w,?_⟩
  intro j P Ω I o m Y D y G u d
  obtain ⟨Φ,o',m',R,f,r,t⟩ := a Ω m
  obtain ⟨V,v,k⟩ := t y
  let E : Family P (Patchwork Φ α β) := {
    on s x := x ∈ GM20.completions Φ 𝓕₁ ∧ uses V s x
    grow h e := ⟨e.1,e.2.grow h⟩ }
  have z : Paid b0 E Simulated :=
    h.pay v id (fun _ _ c => c.2) (fun _ _ c => c.1)
  refine z.represent (fun i x => G i ∈ GM20.completions Ω 𝓕₂ ∧ R (G i) x) ?_ ?_
  · intro s i p
    obtain ⟨X,m,l⟩ := f _ (d s i p)
    exact ⟨X,⟨m,k _ _ _ l (u _ _ p)⟩,d s i p,l⟩
  exact fun _ _ _ _ p q => r _ p.1 _ q.1 _ _ p.2 q.2

end Steady

#print axioms Steady.by_code

end Halls

end
end SCG.GMT
