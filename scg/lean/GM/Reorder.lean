import GM.Motion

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
namespace Motion
variable {A : Motion Ω} {B : Motion Φ} {R S T : Patchwork Ω α β} {t u : β → Spin}

def roll (A : Motion Ω) (t : β → Spin) (R : Patchwork Ω α β) : Patchwork Ω α β where
  G := R.G
  dom := R.dom
  μ e := A.word (t e) (R.φ e) (R.μ e)
  Δ := R.Δ
  φ e := A.act (t e) (R.φ e)
  dom_subset := R.dom_subset
  μ_nodup e h := A.nodup _ _ (R.μ_nodup e h)
  μ_set e h := by
    rw [← R.μ_set e h]
    ext
    exact Motion.mem
  Δ_verts := R.Δ_verts
  Δ_free := R.Δ_free

section
omit [Preorder Ω]

@[simp] theorem roll_one (A : Motion Ω) (R : Patchwork Ω α β) :
    A.roll (fun _ => 1) R = R := by simp [roll,A.one]

theorem roll_roll (A : Motion Ω) (t u : β → Spin) (R : Patchwork Ω α β) :
    A.roll t (A.roll u R) = A.roll (fun e => (t e).trans (u e)) R := by
  simp [roll,A.comp,word_comp]

theorem roll_symm (A : Motion Ω) (t : β → Spin) (R : Patchwork Ω α β) :
    A.roll (fun e => (t e).symm) (A.roll t R) = R := by
  rw [roll_roll]
  simp only [Equiv.symm_trans_self]
  exact roll_one _ _

theorem restrict (A : Motion Ω) (t : β → Spin) (R : Patchwork Ω α β)
    (X : RootedHypergraph α β) :
    A.roll t (R.restrict X) = (A.roll t R).restrict X := rfl

theorem φ (A : Motion Ω) (t : β → Spin) (R : Patchwork Ω α β) (e : β) :
    (A.roll t R).φ e = A.act (t e) (R.φ e) := rfl

theorem μ (A : Motion Ω) (t : β → Spin) (R : Patchwork Ω α β) (e : β) :
    (A.roll t R).μ e = A.word (t e) (R.φ e) (R.μ e) := rfl

theorem fixed_φ (A : Motion Ω) (t : β → Spin) (R : Patchwork Ω α β) {e}
    (h : ¬ A.active (R.φ e)) : (A.roll t R).φ e = R.φ e := A.still _ _ h

theorem fixed_μ (A : Motion Ω) (t : β → Spin) (R : Patchwork Ω α β) {e}
    (h : ¬ A.active (R.φ e)) : (A.roll t R).μ e = R.μ e := ite_eq_right h

end

theorem aligned (a : A.Compatible (· ≤ ·)) {f : α → Set α} {g : β → β}
    (h : IsExpansion R S f g) {e} (d : e ∈ R.dom) (u : β → Spin) {x y}
    (k : MarchCorresponds ((A.roll (u ∘ g) R).μ e) ((A.roll u S).μ (g e)) x y) :
    MarchCorresponds (R.μ e) (S.μ (g e)) x y := by
  have b := (a _ _ (h.φ_le _ (R.dom_subset d))).1
  simp only [μ,word,Function.comp_apply,b] at k
  split at k
  · exact Spin.forward _ (h.μ_length e d) k
  exact k

theorem transport (a : A.Compatible (· ≤ ·)) {f : α → Set α} {g : β → β}
    (h : IsExpansion R S f g) (u : β → Spin) :
    IsExpansion (A.roll (u ∘ g) R) (A.roll u S) f g where
  vertex_nonempty := h.vertex_nonempty
  vertex_subset := h.vertex_subset
  edge_mem := h.edge_mem
  vertex_disjoint := h.vertex_disjoint
  edge_injOn := h.edge_injOn
  mem_dom_iff := h.mem_dom_iff
  ends_nonempty := h.ends_nonempty
  μ_length e d := by simp only [μ,length]; exact h.μ_length e d
  μ_mem e d i k l := by
    obtain ⟨j,b,c,r,s⟩ := aligned a h d u ⟨i,k,l,rfl,rfl⟩
    rw [← r,← s]
    exact h.μ_mem _ d j b c
  roots_length := h.roots_length
  roots_mem := h.roots_mem
  maps_Δ e d := by
    have b := (a _ _ (h.φ_le _ (R.dom_subset d))).1
    simp only [μ,word,Function.comp_apply,b]
    split
    · rw [Spin.grouped _ (h.μ_length e d)]
      exact h.maps_Δ _ d
    exact h.maps_Δ _ d
  φ_le e k := (a _ _ (h.φ_le _ k)).2 _

theorem follow (a : A.Compatible (· ≤ ·)) (h : Simulated R S) (u : β → Spin) :
    ∃ t, Simulated (A.roll t R) (A.roll u S) := by
  obtain ⟨f,g,e,m⟩ := h
  exact ⟨u ∘ g,f,g,transport a e u,m⟩

def flex (A : Motion Ω) (R S : Patchwork Ω α β) :=
  ∃ t : β → Spin, Simulated (A.roll t R) S

theorem of_sim (A : Motion Ω) (h : Simulated R S) : A.flex R S :=
  ⟨fun _ => 1,by rwa [roll_one]⟩

theorem both (a : A.Compatible (· ≤ ·)) (h : Simulated (A.roll t R) (A.roll u S)) :
    A.flex R S := by
  obtain ⟨v,d⟩ := follow a h (fun e => (u e).symm)
  rw [roll_symm,roll_roll] at d
  exact ⟨_,d⟩

theorem trans (a : A.Compatible (· ≤ ·)) (h : A.flex R S) (k : A.flex S T) :
    A.flex R T := by
  obtain ⟨t,h⟩ := h
  obtain ⟨u,k⟩ := k
  obtain ⟨v,d⟩ := follow a h u
  rw [roll_roll] at d
  exact ⟨_,d.trans k⟩

#print axioms trans

end Motion

end
end SCG.GMT
