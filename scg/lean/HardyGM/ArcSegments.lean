import HardyGM.Arbitrary
import GraphMinor.GM19.Conditional2
import GraphMinor.GM19.CutFragment

namespace SCG.Hardy
open scoped Classical
noncomputable section

namespace Rates.Features
open GraphMinor GraphMinor.Surface GraphMinor.GM19 Set Topology Function Metric
local notation "𝕀" => unitInterval
variable {S : Type} [TopologicalSpace S] [T2Space S]

variable {Y Z : Type} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z]
    {φ : Z → S} {ψ : Y → S} {F : Set S}

variable {m : ℕ} {b : Fin m → 𝕀 → S} {inner : Fin m → Prop}
    {Φ : Frame S} {K : GM19.Drawing S} {ξ η : Fin m → ℝ → Z}


variable {Shat : Type} [TopologicalSpace Shat] {cap : IsCappedSurface S Shat}

def Narrow (F : Set S) : Prop :=
  IsOArc F ∧ (F ∩ bd S).Subsingleton ∨
    ∃ s t, s ≠ t ∧ IsLineWithEnds F s t ∧ F ∩ bd S = {s,t}

omit [T2Space S] in
theorem narrow_of_form {H : Set Shat} (h : IsCutFormOf cap K H) : Narrow K.U := by
  rcases h with ⟨-,a,b⟩ | ⟨s,t,Θ,-,v,-,-,e,h,-,-⟩
  · exact .inl ⟨a,b⟩
  exact .inr ⟨s,t,v,h,e⟩

theorem Narrow.segments (a : Narrow F) :
    ∃ (N : Set S) (E : Set (Set S)), IsGraph N E ∧ N ⊆ F ∧ ⋃₀ E = F ∧
      N.ncard ≤ 2 ∧ E.ncard ≤ 2 ∧ F ∩ bd S ⊆ N := by
  rcases a with ⟨h,s⟩ | ⟨x,y,ne,l,e⟩
  · obtain ⟨x,y,z,hx,hy,_,ne,_,_⟩ := h.exists_three
    obtain ⟨p,q,hp,hq,d,t⟩ :
        ∃ p q, p ∈ F ∧ q ∈ F ∧ p ≠ q ∧ F ∩ bd S ⊆ {p,q} := by
      by_cases u : (F ∩ bd S).Nonempty
      · obtain ⟨v,g⟩ := u
        by_cases e : v = x
        · subst v
          exact ⟨x,y,hx,hy,ne,fun _ j => .inl (s j g)⟩
        exact ⟨v,x,g.1,hx,e,fun _ j => .inl (s j g)⟩
      exact ⟨x,y,hx,hy,ne,fun w l => (u ⟨w,l⟩).elim⟩
    obtain ⟨A,B,p₁,q₁,u,v⟩ := h.lines hp hq d
    have k {L : Set S} (l : IsLineWithEnds L p q) : {p,q} ⊆ L :=
      pair_subset l.left_mem l.right_mem
    refine ⟨{p,q},{A,B},⟨by simp,by simp,?_,?_⟩,pair_subset hp hq,?_,(ncard_pair d).le,?_,t⟩
    · rintro _ (rfl|rfl)
      · exact ⟨_,_,d,p₁,inter_eq_self_of_subset_right (k p₁)⟩
      exact ⟨_,_,d,q₁,inter_eq_self_of_subset_right (k q₁)⟩
    · rintro _ (rfl|rfl) _ (rfl|rfl) h₀
      · exact (h₀ rfl).elim
      · exact v.le
      · rw [inter_comm,v]
      exact (h₀ rfl).elim
    · rwa [sUnion_insert,sUnion_singleton]
    by_cases k : A = B
    · simp [k]
    exact (ncard_pair k).le
  have k := pair_subset l.left_mem l.right_mem
  refine ⟨{x,y},{F},⟨by simp,by simp,?_,?_⟩,k,sUnion_singleton F,
    (ncard_pair ne).le,by simp,e.le⟩
  · rintro _ rfl
    exact ⟨_,_,ne,l,inter_eq_self_of_subset_right k⟩
  rintro _ rfl _ rfl v
  exact (v rfl).elim

end Rates.Features
#print axioms Rates.Features.Narrow.segments

end
end SCG.Hardy
