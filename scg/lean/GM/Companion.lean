import GM.PaintResidual
import GraphMinor.GM19.Section15n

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

variable {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}
  {hd : χ.IsDisjoint} {F : Family P (ColouredPainting χ)} {Y : Family P α}
  {x y : ColouredPainting χ} {n B : ℕ} {ω : Set S → List α}

variable [T2Space S] [T2Space Shat]

open GM19.TangleDatum
variable {D₀ : TangleDatum cap χ} {m a : ℕ} {q r : α} {c c' : Set S}

/-- Each completely interior ternary cell has a binary companion.
Only the presence of one such edge is needed. -/
def Companions (Γ : GM19.Painting S) : Prop :=
  ∀ c ∈ Γ.E, (tilde c).ncard = 3 → Disjoint (tilde c) (bd S) →
    ∃ e ∈ Γ.E, Painting.IsInternal e ∧ (tilde e).ncard = 2 ∧ tilde e ⊆ tilde c

/-- A ternary edge far from all poles misses the entire boundary. -/
theorem misses_boundary (h : 4 ≤ D₀.rep) (v : c ∈ D₀.P.Γ.E)
    (w : ∀ p ∈ D₀.rad.poles, 4 < D₀.edgeVertDist c p) : Disjoint (tilde c) (bd S) := by
  refine disjoint_left.mpr ?_
  intro z u a
  rw [← sUnion_cuffs] at a
  obtain ⟨Θ,t,i⟩ := mem_sUnion.mp a
  have : ConnectedSpace S := χ.connected
  obtain ⟨p,hp,_,k⟩ := D₀.rad.exists_pole χ.isSurface t
  exact (w p hp).not_ge (edgeVertDist_pole_le χ.isSurface h v u t i hp k)

theorem nearby (h : 4 ≤ D₀.rep) (v : c ∈ D₀.P.Γ.E) (w : c' ∈ D₀.P.Γ.E)
    (f : (tilde c').ncard = 2) (i : tilde c' ⊆ tilde c) : D₀.edgeDist c c' ≤ 6 := by
  obtain ⟨z,u⟩ := nonempty_of_ncard_ne_zero (show (tilde c').ncard ≠ 0 by omega)
  exact edgeDist_le_of_common_end h v w (i u) u

theorem shift_poles (h : 4 ≤ D₀.rep) (w : c' ∈ D₀.P.Γ.E)
    (v : D₀.edgeDist c c' ≤ 6) {p : Shat} (d : n+6 < D₀.edgeVertDist c p) :
    n < D₀.edgeVertDist c' p := by
  have a := D₀.dist_triangle h (a := cap.emb '' c) (b := cap.emb '' c')
    (c := D₀.rad.atomOf p) (Or.inl (Or.inr ⟨_,w,rfl⟩))
  unfold edgeDist at v
  unfold edgeVertDist at d ⊢
  omega

theorem shift_pair {e e' : Set S} (h : 4 ≤ D₀.rep) (u : e ∈ D₀.P.Γ.E)
    (w : e' ∈ D₀.P.Γ.E) (l : D₀.edgeDist c e ≤ 6) (r : D₀.edgeDist c' e' ≤ 6)
    (d : n+12 < D₀.edgeDist c c') : n < D₀.edgeDist e e' := by
  have a := D₀.dist_triangle h (a := cap.emb '' c) (b := cap.emb '' e)
    (c := cap.emb '' c') (Or.inl (Or.inr ⟨_,u,rfl⟩))
  have b := D₀.dist_triangle h (a := cap.emb '' e) (b := cap.emb '' e')
    (c := cap.emb '' c') (Or.inl (Or.inr ⟨_,w,rfl⟩))
  rw [D₀.dist_comm (cap.emb '' e') (cap.emb '' c')] at b
  unfold edgeDist at l r d ⊢
  omega

/-- Twelve extra units of separation suffice to replace a missing
binary entry by a missing ternary entry. -/
theorem missing_three (h : 4 ≤ D₀.rep) (t : Companions D₀.P.Γ)
    (b : ∀ e ∈ D₀.P.Γ.E, Painting.IsInternal e → (tilde e).ncard = 2 → χ.Ω2.le q (D₀.P.φ e))
    (k : D₀.NoInternalMatch m n 2 q) (r : α) :
    D₀.NoInternalMatch m (n+12) 3 r := by
  rintro ⟨g,u,v,w⟩
  choose e f i j l using fun a => t (g a) (u a).1 (u a).2.2.1
    (misses_boundary h (u a).1 (fun p z => lt_trans (by omega) (w a p z)))
  have y a := nearby h (u a).1 (f a) (j a) (l a)
  exact k ⟨e,fun a => ⟨f a,i a,j a,Or.inl ⟨rfl,b _ (f a) (i a) (j a)⟩⟩,
    fun a b d => shift_pair h (f a) (f b) (y a) (y b) (v a b d),
    fun a p z => shift_poles h (f a) (y a) (lt_trans (by omega) (w a p z))⟩

#print axioms missing_three

end Paint

end
end SCG.GMT
