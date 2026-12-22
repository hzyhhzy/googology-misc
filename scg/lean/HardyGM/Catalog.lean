import HardyGM.Threshold
import GraphMinor.GM20.Section10l

namespace SCG.Hardy
open scoped Classical
noncomputable section


namespace Rates
open GraphMinor GraphMinor.Surface GraphMinor.GM20 Set Topology
variable {A B : Type} {H : Hypergraph A B} {p q e : ℕ}

/- Quantitative adaptation of GraphMinor, GM20 §10.3.
   See ../GM/LICENSE-GraphMinor for attribution and licence. -/

def SurfaceBudget (m : ℕ) (K : GradedSurface) :=
  (∀ Θ, K.ρ Θ ≤ m) ∧ ∃ a b c : ℕ, a ≤ m ∧ b ≤ m ∧ c ≤ m ∧
    Nonempty (K.S ≃ₜ SurfaceModel a b c)

theorem SurfaceBudget.more {m n} {K} (u : SurfaceBudget m K) (h : m ≤ n) :
    SurfaceBudget n K := by
  obtain ⟨v,a,b,c,x,y,z,d⟩ := u
  exact ⟨fun Θ => (v Θ).trans h,a,b,c,x.trans h,y.trans h,z.trans h,d⟩

def ContainsGrades (H : Hypergraph A B) (p q : ℕ) (T : Set GradedSurface) :=
  ∀ (S : Type) [TopologicalSpace S], IsSurface S → ConnectedSpace S →
    (cuffs S).encard ≤ q → ¬GraphMinor.GM17.CanBeDrawn S H →
    ∃ Y : GradedSurface, Nonempty (S ≃ₜ Y.S) ∧ Y.gradings p ⊆ T

theorem gradeCodes (X : GradedSurface) (p : ℕ) (h : (cuffs X.S).ncard ≤ q) :
    ∃ f : (Fin q → Fin (p+1)) → GradedSurface, X.gradings p ⊆ range f ∧ range f ⊆ X.gradings p := by
  have : Finite (cuffs X.S) := (cuff_statement X.S X.isSurface).2.1
  let := Fintype.ofFinite (cuffs X.S)
  have l : Fintype.card (cuffs X.S) ≤ Fintype.card (Fin q) := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact h
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le l
  let F (v : Fin q → Fin (p+1)) (Θ : Set X.S) :=
    if t : Θ ∈ cuffs X.S then (v (i ⟨Θ,t⟩)).val else 0
  refine ⟨fun v => X.withGrading (F v),?_,?_⟩
  swap
  · rintro _ ⟨w,rfl⟩
    refine ⟨F w,fun Θ => ?_,rfl⟩
    by_cases hΘ : Θ ∈ cuffs X.S
    · have le := Nat.le_of_lt_succ (w (i ⟨Θ,hΘ⟩)).isLt
      simp only [F,dite_eq_left hΘ]
      exact ⟨le,fun q => (q hΘ).elim⟩
    simp [F,hΘ]
  rintro _ ⟨ρ,r,rfl⟩
  let u : cuffs X.S → Fin (p+1) := fun Θ => ⟨ρ Θ.val,Nat.lt_succ_of_le (r _).1⟩
  refine ⟨Function.extend i u (fun _ => 0),congrArg X.withGrading ?_⟩
  funext Θ
  by_cases hΘ : Θ ∈ cuffs X.S
  · simp only [F,dite_eq_left hΘ,i.injective.extend_apply,u]
  simp only [F,dite_eq_right hΘ,(r Θ).2 hΘ]

theorem card_box {X Y : Type*} [Fintype X] (f : X → Y) :
    (range f).ncard ≤ Fintype.card X := by
  have d : (f '' univ).ncard ≤ (univ : Set X).ncard := ncard_image_le
  rwa [image_univ, ncard_univ, Nat.card_eq_fintype_card] at d

theorem catalog (hH : H.IsGraph) (he : H.edgeSet.ncard ≤ e) (p q : ℕ) :
    ∃ T : Set GradedSurface, T.Finite ∧
      T.ncard ≤ Draw.drawBound e * Draw.drawBound e * (q+1) * (p+1)^q ∧
      ContainsGrades H p q T ∧ ∀ K ∈ T, SurfaceBudget (Draw.drawBound e+q+p) K := by
  let L := Draw.drawBound e
  let I := (Fin L × Fin L) × Fin (q+1)
  let available (t : I) := ∃ X : GradedSurface,
    Nonempty (X.S ≃ₜ SurfaceModel t.1.1 t.1.2 t.2)
  let J := Subtype available
  let Y : J → GradedSurface := fun t => t.property.choose
  have ok (t : J) : Nonempty ((Y t).S ≃ₜ SurfaceModel t.val.1.1 t.val.1.2 t.val.2) :=
    t.property.choose_spec
  have q' (t : J) : (cuffs (Y t).S).ncard ≤ q :=
    (GraphMinor.GM17.ncard_cuffs_of_homeo (ok t).some).le.trans
      (Nat.le_of_lt_succ t.val.2.isLt)
  choose g hg using fun t => gradeCodes (Y t) p (q' t)
  let f : J × (Fin q → Fin (p+1)) → GradedSurface := fun t => g t.1 t.2
  refine ⟨range f,finite_range _,(card_box f).trans ?_,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    apply Nat.mul_le_mul_right
    apply le_trans (Fintype.card_subtype_le available)
    simp only [I,L,Fintype.card_prod,Fintype.card_fin,le_refl]
  swap
  · rintro _ ⟨⟨j,w⟩,rfl⟩
    have v : g j w ∈ (Y j).gradings p := (hg j).2 ⟨w,rfl⟩
    obtain ⟨ρ,hr,eq⟩ := v
    change SurfaceBudget (L+q+p) (g j w)
    rw [← eq]
    have i₁ := j.val.1.1.isLt
    have i₂ := j.val.1.2.isLt
    have i₃ := j.val.2.isLt
    refine ⟨fun Θ => (hr Θ).1.trans (by omega),j.val.1.1,j.val.1.2,j.val.2,
      ?_,?_,?_,ok j⟩ <;> omega
  intro S _ hS hc hq hd
  obtain ⟨a,b,c,⟨u⟩⟩ := GraphMinor.Surface.classification S hS hc
  have : T2Space S := hS.2.1
  have : T2Space (SurfaceModel a b c) := u.t2Space
  have low : a < L ∧ b < L := by
    by_contra e'
    exact hd (Draw.CanBeDrawn.map u.symm (Draw.canBeDrawn_of_drawBound H hH he a b c
      (show L ≤ a ∨ L ≤ b by omega)))
  have small : c ≤ q := by
    have z : (c : ℕ∞) ≤ (cuffs (SurfaceModel a b c)).encard := Draw.le_encard_cuffs
    rw [image_cuffs u] at z
    exact_mod_cast z.trans ((encard_image_le _ _).trans hq)
  let t : I := ((⟨a,low.1⟩,⟨b,low.2⟩),⟨c,Nat.lt_succ_of_le small⟩)
  let j : J := ⟨t,⟨{S := S, isSurface := hS, connected := hc, ρ := fun _ => 0},⟨u⟩⟩⟩
  refine ⟨Y j,⟨u.trans (ok j).some.symm⟩,fun X v => ?_⟩
  obtain ⟨w,rfl⟩ := (hg j).1 v
  exact ⟨(j,w),rfl⟩

theorem complete_vertices (n : ℕ) : (completeHypergraph n).vertexSet.ncard ≤ n := by
  change (univ : Set (Fin n)).ncard ≤ n
  simp

theorem complete_edges (n : ℕ) : (completeHypergraph n).edgeSet.ncard ≤ n*n := by
  let m : Fin n × Fin n → Sym2 (Fin n) := fun t => s(t.1,t.2)
  have z : (completeHypergraph n).edgeSet ⊆ range m := by
    intro a _
    induction a using Sym2.ind with
    | _ x y => exact ⟨(x,y),rfl⟩
  have u := (ncard_le_ncard z (finite_range m)).trans (card_box m)
  simpa only [Fintype.card_prod,Fintype.card_fin] using u

#print axioms complete_edges
#print axioms gradeCodes
#print axioms catalog
end Rates

end
end SCG.Hardy
