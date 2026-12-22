import GM.SideBack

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

namespace Siding

variable {A : Motion Ω} {U : Family P Ω} {q : Ω} {N : ℕ} {B : Side X F H}
  {c : Set X.S} {t : Set X.S → Spin} {w : β → Spin}

def post (U : Family P Ω) (K : ℕ) : Family P (LabelOrder Ω K) :=
  U.send Sum.inl (fun _ => True)

theorem core (a : Paint.Bare.Core Y U) (K : ℕ) :
    Paint.Bare.Core (labels Y K) (post U K) := by
  refine ⟨labels_paid a.full K,?_,⟨a.meter.some.send Sum.inl_injective (fun _ => True)
    (fun _ _ _ _ m => DisjointUnionLE.inl m)⟩⟩
  rintro s _ ⟨x,m,_,rfl⟩
  exact a.incl _ _ m

theorem action (b : Paint.Bare.Action A U q) (K : ℕ) :
    Paint.Bare.Action (Axis A K) (post U K) (Sum.inl q) := by
  refine ⟨b.compat.plus _,b.rigid,?_,?_⟩
  · rintro s _ ⟨x,m,_,rfl⟩
    exact b.live _ _ m
  rintro s _ ⟨x,m,_,rfl⟩
  obtain ⟨p,g,h⟩ := b.swap _ _ m
  exact ⟨p,g,_,h,trivial,rfl⟩

structure Scheme (Y U : Family P Ω) (s : P.Pt) (N : ℕ) (q : Ω) (B : Side X F H) : Prop where
  all : uses Y s H
  inner : ∀ c ∈ B.Γ.C, ¬GM20.Painting.IsBorder c →
    q ≤ H.φ (B.h.cell c) ∨ (tilde c).ncard = 3 ∧ U.on s (H.φ (B.h.cell c))
  rare : ∀ f : Fin N → Set X.S, Function.Injective f →
    (∀ i, f i ∈ B.Γ.C ∧ ¬GM20.Painting.IsBorder (f i) ∧ q ≤ H.φ (B.h.cell (f i))) → False

theorem Scheme.plan (k : Scheme Y U s N q B) (K : ℕ) :
    Plan (labels Y K) (post U K) s N (.inl q) B.Γ (B.ψ K) := by
  refine ⟨fun _ m => ψ_on B k.all m,?_,?_⟩
  · intro c m u
    rw [B.ψ_internal _ u]
    exact (k.inner _ m u).imp DisjointUnionLE.inl (fun r => ⟨r.1,_,r.2,trivial,rfl⟩)
  intro f i g
  apply k.rare f i
  intro j
  obtain ⟨m,u,d⟩ := g j
  rw [B.ψ_internal _ u] at d
  refine ⟨m,u,?_⟩
  cases d with | inl d => exact d

theorem paid [WellQuasiOrderedLE Ω] (a : Paint.Bare.Core Y U) (b : Paint.Bare.Action A U q)
    (C : ∀ i, Side X F (G i)) (u : ∀ s i, D.on s i → Scheme Y U s N q (C i))
    {r : ℕ} (h : ∀ Θ ∈ cuffs X.S, X.ρ Θ ≤ r) : Paid highCharge D (A.sim G) := by
  have := wqo_labelOrder (inferInstance : WellQuasiOrderedLE Ω) (2*r+2)
  have y := narrow_sharp (D := D) X.isSurface X.connected
    (core a (2*r+2)) (action b (2*r+2))
    (fun i => (C i).Γ) (fun i => (C i).ψ (2*r+2))
    (fun s i m => (u s i m).plan _) (fun i => (C i).three_connected)
  apply y.rename (f := id) (fun _ _ m => m)
  rintro s i j _ _ ⟨t,v,g,l,e⟩
  exact back (B := C i) (C := C j) (A := A) (t := t) h l e

#print axioms paid

end Siding

end Halls

end
end SCG.GMT
