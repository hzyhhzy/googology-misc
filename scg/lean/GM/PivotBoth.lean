import GM.Pivot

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

namespace Pivot
variable {M : Pivot χ.Ω3} {t u : Set S → Spin} {e : Set S}

variable {v : S → Set S} {g : Set S → Set S}

@[simp] theorem cancel (M : Pivot χ.Ω3) (x : ColouredPainting χ) (t : Set S → Spin) :
    M.rep (fun e => (t e).symm) (M.rep t x) = x := by
  have h : ∀ e, (step (fun a => (t a).symm) e).trans (step t e) = 1 := by
    intro e
    by_cases a : (tilde e).ncard = 3
    · simp [step,a]; rfl
    simp only [step,ite_eq_right a]
    rfl
  simp [rep,reshape,M.comp,Motion.word_comp,h,M.one]

theorem again (M : Pivot χ.Ω3) (x : ColouredPainting χ) (t u : Set S → Spin) :
    M.rep t (M.rep u x) = M.rep (fun e => (t e).trans (u e)) x := by
  have h : ∀ e, (step t e).trans (step u e) = step (fun e => (t e).trans (u e)) e := by
    intro e
    by_cases a : (tilde e).ncard = 3
    · simp [step,a]
    simp only [step,ite_eq_right a]
    rfl
  simp [rep,reshape,M.comp,Motion.word_comp,h]

theorem inner_three (m : e ∈ x.Γ.E) (d : (tilde e).ncard = 3) : Painting.IsInternal e :=
  isInternal_iff_not_border.mpr (fun b => by have := (x.Γ.border_edge _ m b).1; omega)

theorem ends (M : Pivot χ.Ω3) (u : Set S → Spin) (h : IsColouredLinearInflation χ x y v g)
    (m : e ∈ x.Γ.E) (i : ℕ)
    (a : i < ((M.rep (u ∘ g) x).Γ.γ e).length) (b : i < ((M.rep u y).Γ.γ (g e)).length) :
    ((M.rep u y).Γ.γ (g e))[i] ∈ v ((M.rep (u ∘ g) x).Γ.γ e)[i] := by
  have l : (x.Γ.γ e).length = (y.Γ.γ (g e)).length := by
    rw [x.Γ.length_γ m,y.Γ.length_γ (h.isInflation.edge_mem _ m),h.isInflation.edge_size _ m]
  suffices z : MarchCorresponds (x.Γ.γ e) (y.Γ.γ (g e))
      ((M.rep (u ∘ g) x).Γ.γ e)[i] ((M.rep u y).Γ.γ (g e))[i] by
    obtain ⟨j,c,d,r,s⟩ := z
    rw [← r,← s]
    exact h.isInflation.ends _ m j c d
  have z : MarchCorresponds ((M.rep (u ∘ g) x).Γ.γ e) ((M.rep u y).Γ.γ (g e))
      ((M.rep (u ∘ g) x).Γ.γ e)[i] ((M.rep u y).Γ.γ (g e))[i] := ⟨i,a,b,rfl,rfl⟩
  generalize ((M.rep (u ∘ g) x).Γ.γ e)[i] = U at z ⊢
  generalize ((M.rep u y).Γ.γ (g e))[i] = V at z ⊢
  by_cases d : (tilde e).ncard = 3
  · have w := (M.compat _ _ (h.le_internal_3 e m (inner_three (x := x) m d) d)).1
    simp only [γ,step,Function.comp_apply,h.isInflation.edge_size _ m,d,ite_true,Motion.word,w] at z
    split at z
    · exact Spin.forward _ l z
    exact z
  simpa only [γ,step,h.isInflation.edge_size _ m,ite_eq_right d,Motion.word_one] using z

theorem forward (M : Pivot χ.Ω3) (u : Set S → Spin)
    (h : IsColouredLinearInflation χ x y v g) :
    IsColouredLinearInflation χ (M.rep (u ∘ g) x) (M.rep u y) v g := by
  let z := h.isInflation
  have a : IsInflation (M.rep (u ∘ g) x).Γ (M.rep u y).Γ v g :=
    ⟨z.edge_mem,z.edge_size,z.edge_injOn,z.vertex_nonempty,z.vertex_subset,z.vertex_connected,
      z.vertex_disjoint,fun _ m => M.ends u h m⟩
  refine ⟨⟨a,h.respects,?_,?_,?_⟩,a,h.isLinear.borders_iff,h.isLinear.border_edge,?_⟩
  · intro e m r d
    rw [φ,φ,skip _ d,skip _ ((z.edge_size _ m).trans d),M.one,M.one]
    exact h.le_internal_2 e m r d
  · intro e m r d
    rw [φ,φ,use _ d,use _ ((z.edge_size _ m).trans d)]
    exact (M.compat _ _ (h.le_internal_3 _ m r d)).2 _
  · intro e m s q r
    have d := (x.Γ.border_edge _ m r.1).1
    rw [φ,φ,skip _ d,skip _ ((z.edge_size _ m).trans d),M.one,M.one]
    exact h.le_border e m s q r
  intro e m C k b f n n'
  obtain ⟨w,r,q⟩ := b
  have c : C ⊆ bd S := by
    obtain ⟨x,_,rfl⟩ := k
    exact connectedComponentIn_subset _ _
  have d := (x.Γ.border_edge _ m ⟨w,r,c q⟩).1
  rw [γ,γ,skip _ d,skip _ ((z.edge_size _ m).trans d),Motion.word_one,Motion.word_one]
  exact h.isLinear.orientation e m C k ⟨w,r,q⟩ f n n'

theorem both (h : linear (M.rep t x) (M.rep u y)) : M.flex x y := by
  obtain ⟨v,g,a⟩ := h
  have z := M.forward (fun e => (u e).symm) a
  rw [M.cancel,M.again] at z
  exact ⟨_,v,g,z⟩

#print axioms both

end Pivot

end Paint

end
end SCG.GMT
