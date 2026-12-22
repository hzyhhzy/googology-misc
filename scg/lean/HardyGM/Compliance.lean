import HardyGM.Masks

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}
variable {g : B → ℕ} {q r c : ℕ}

variable {N : Q.Pt → ℕ} {h : A → ℕ} {i l' : ℕ}

open GraphMinor GraphMinor.GM04 GraphMinor.GM18 SCG.GMT TreesOf
namespace Costs
variable {α β Ω Φ I : Type} [Preorder Ω] [Preorder Φ]
  {H : I → Patchwork Ω α β} {D : Family P I} {C C₁ C₂ : Family P (PartialPatchwork Ω α β)}
  {w : Lane} {L time z : I → ℕ} {Z : Family P (Stamped Ω)}
  {cost : Stamped Ω → ℕ} {m : ℕ} {cond : Prop} {U : Motion Ω} {V : Motion Φ}


namespace Mask
variable {ι : Ω ↪o Φ} {Ξ : Type}
  (E : Expanded ι α β) (name : E.loc → Ξ)


theorem same_group {A : RootedHypergraph α β} (m : A ∈ E.loc) :
    feasibleGroupings (E.part.restrict A) =
      feasibleGroupings ((toPartialPatchwork E.whole).restrict A) := by
  have b := E.comp.restrict (E.heart.isRootedLocation.isComplemented m).le
  have r : ∀ Y, (E.part.restrict A).IsRealization Y ↔
      ((toPartialPatchwork E.whole).restrict A).IsRealization Y := by
    intro Y
    refine ⟨fun ⟨δ,u,g⟩ => ⟨δ,fun e he => ?_,g⟩,fun ⟨δ,u,g⟩ => ⟨δ,fun e he => ?_,g⟩⟩
    · change δ e ∈ (E.whole.restrict A).Δ e
      rw [b.Δ_eq he]
      exact u e he
    rw [← b.Δ_eq he]
    exact u e he
  refine GM04.Patch.ext rfl ?_
  ext δ
  exact ⟨fun ⟨l,h,Y,u,t⟩ => ⟨l,h,Y,(r _).mp u,t⟩,
    fun ⟨l,h,Y,u,t⟩ => ⟨l,h,Y,(r _).mpr u,t⟩⟩

theorem genuine :
    IsPlaceHeart (toPartialPatchwork E.whole) E.loc E.fresh (Motion.strip (marked E name)) := by
  have h := E.heart
  have c := E.comp
  have u : (toPartialPatchwork E.whole).G = E.part.G := c.G_eq
  have v : (toPartialPatchwork E.whole).dom = E.part.dom := c.dom_eq
  refine {
    isRootedLocation := u.symm ▸ h.isRootedLocation
    injOn_newEdge := h.injOn_newEdge
    newEdge_notMem_core := by rw [u]; exact h.newEdge_notMem_core
    vertexSet_eq := by rw [u]; exact h.vertexSet_eq
    edgeSet_eq := by rw [u]; exact h.edgeSet_eq
    roots_eq := by rw [u]; exact h.roots_eq
    ends_core := by rw [u];exact h.ends_core
    ends_newEdge := h.ends_newEdge
    dom_eq := by rw [u,v]; exact h.dom_eq
    μ_core := ?_
    μ_newEdge := h.μ_newEdge
    Δ_core := ?_
    Δ_newEdge := ?_
    φ_core := ?_
    φ_newEdge := ?_ }
  · intro e he
    rw [u,v] at he
    exact (h.μ_core he).trans (c.μ_eq he.2).symm
  · intro e he
    rw [u] at he
    exact (h.Δ_core he).trans (c.Δ_eq (mem_rootedLocationCore_edgeSet_iff.mp he).1).symm
  · intro A m
    exact (h.Δ_newEdge m).trans (same_group E m)
  · intro e he
    rw [u] at he
    change Motion.original ((marked E name).φ e) = _
    rw [oldLabel E name he]
    rfl
  intro A m
  change Motion.original ((marked E name).φ (E.fresh A)) = _
  rw [newLabel E name m]
  rfl

theorem reflect [Preorder Ξ] (E' : Expanded ι α β) (name' : E'.loc → Ξ)
    (h : ∀ A B, name A ≤ name' B →
      V.flex (E.whole.restrict A.val) (E'.whole.restrict B.val))
    (e : (V.plus Ξ).flex (marked E name) (marked E' name')) : V.flex E.whole E'.whole := by
  refine Motion.replay (genuine E name) (genuine E' name') ?_ e
  intro A a B b x y r t u
  rw [newLabel E name a] at r
  rw [newLabel E' name' b] at t
  obtain rfl := Sum.inr.inj r
  obtain rfl := Sum.inr.inj t
  exact h ⟨A,a⟩ ⟨B,b⟩ u

end Mask
end Costs
#print axioms Costs.Mask.reflect
end
end SCG.Hardy
