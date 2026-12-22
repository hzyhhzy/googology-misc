import GM.MarkedRate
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

theorem Rated.iUnion_lt {F : ℕ → Set (Form α β)} (n : ℕ) (h : ∀ i < n, Rated (F i)) :
    Rated (⋃ i, ⋃ _ : i < n, F i) := by
  refine ⟨(GM20.WellBehaved.iUnion_lt (𝓕 := fun i => covers (F i)) n
    (fun i j => (h i j).static)).mono ?_,?_⟩
  · rintro _ ⟨W,k,rfl⟩
    simp only [mem_iUnion,exists_prop] at k ⊢
    obtain ⟨i,e,u⟩ := k
    exact ⟨i,e,W,u,rfl⟩
  intro j P Ω I _ _ A Y U D N a G M u c
  refine Paid.tile a.paid.vis (fun i (p : Fin n) => Fits (F p.val) N (G i) (M i))
    (fun p => (h p.val p.isLt).pay (N := N) a G M (fun _ _ d => u _ _ d.1)
      (fun _ _ d => d.2)) ?_
  intro s i d
  obtain ⟨W,m,b,r⟩ := c s i d
  simp only [mem_iUnion,exists_prop] at m
  obtain ⟨k,g,l⟩ := m
  exact ⟨⟨k,g⟩,W,l,b,r⟩

omit [Preorder Ω] [Preorder Φ] in
theorem aligned {S : Patchwork Φ α β} (h : SameBase R S)
    (z : ∀ e ∈ R.dom, t e = 1 ∨ (A.active (R.φ e) ↔ B.active (S.φ e))) :
    SameBase (A.roll t R) (B.roll t S) := by
  refine ⟨h.hyper,h.dom_eq,?_,h.Δ_eq⟩
  intro e m
  rw [Motion.μ,Motion.μ,h.μ_eq m]
  rcases z _ m with a|a
  · rw [a,Motion.word_one,Motion.word_one]
  simp only [Motion.word,a]

omit [Preorder Ω] [Preorder Φ] in
theorem same_active {X : Patchwork Φ α β} (h : SameBase X R) (u : IsActive X) :
    IsActive R := by
  intro v m
  obtain ⟨e,k,g⟩ := u v (h.vertexSet_eq ▸ m)
  exact ⟨e,h.dom_eq ▸ k,by rw [h.inc_eq]; exact g⟩

def clear (𝓕 : Set (Form α β)) :=
  {W : Form α β | W.base.G.roots = [] ∧ ∃ B ∈ 𝓕, SameBase B.base W.base ∧ W.marks = B.marks}

theorem Rated.clear (h : Rated 𝓕) : Rated (Marked.clear 𝓕) := by
  refine ⟨(theorem_4_4_proof h.static).mono ?_,?_⟩
  · rintro _ ⟨W,⟨l,B,m,b,_⟩,rfl⟩
    exact ⟨l,_,mem_image_of_mem _ m,b⟩
  intro j P Ω I _ _ A Y U D N a G M u c
  apply h.bridge N a (fun i S L => L = M i ∧ (G i).G.roots = [] ∧ SameBase (G i) S ∧
    ∀ e, S.φ e = (G i).φ e)
  · intro s i d
    obtain ⟨W,⟨r,B,m,b,l⟩,k,q⟩ := c s i d
    rw [l] at q
    have f := b.trans k.sameBase
    refine ⟨B.base.relabel (G i).φ,M i,⟨B,m,isCompletionOf_relabel _ _,q⟩,
      ⟨fun e v => (u _ _ d).1 e (f.edgeSet_eq ▸ v),(u _ _ d).2⟩,rfl,?_,
      f.symm.trans (isCompletionOf_relabel _ _).sameBase,fun _ => rfl⟩
    rw [k.G_eq,r]
  rintro i l R T _ _ ⟨rfl,g,b,k⟩ ⟨rfl,g',b',k'⟩ ⟨t,d,v,f,z⟩
  have y : SameBase (A.roll t (G i)) (A.roll t R) :=
    aligned b (fun e _ => Or.inr (by rw [k]))
  refine ⟨t,d,v,f,realizable_transfer z y.symm b'.symm ?_ (by simp [Motion.roll,g,g']) ?_⟩
  · intro e w
    have m := z.1.φ_le e (y.edgeSet_eq ▸ w)
    rwa [Motion.φ,k,k'] at m
  intro i h
  simp [Motion.roll,g] at h

#print axioms Rated.clear

end Marked

end Halls

end
end SCG.GMT
